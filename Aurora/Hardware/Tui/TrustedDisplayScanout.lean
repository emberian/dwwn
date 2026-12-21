module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.BeltAndDigest
public import Aurora.Core.ABTAndCAM.Digest
public import Aurora.Protocol.Custody.Passkey
public import Aurora.Hardware.Silicon.ClockWire

/-!
A dedicated consent band on the display clock. The kernel loads an immutable
quote at frame start. The untrusted pixel port can change on every tick.
As in EpiphanyCompositor, the final mux owns the whole reserved rectangle,
including unused cells and the gutters between glyphs.
-/

@[expose] public section

namespace Aurora.OS

/-- A local book entry. The name uses 0–9, A–Z only, so no control sequences,
bidi overrides, punctuation, or invisible suffixes reach the trusted plane. -/
structure PetnameEntry where
  name : List (Fin 36)
  identity : Digest384
  deriving DecidableEq, Repr

/-- The kernel resolves the target in its local book before latching this snapshot. -/
structure AnchoredQuote where
  targetPetname : PetnameEntry
  capDigest : Digest384
  netAssets : DeltaVec
  expiryEra : UInt64
  deriving DecidableEq, Repr

end Aurora.OS

namespace Aurora.Hardware

open Aurora.OS
open Aurora.Protocol.CustodyAndSettlement

namespace Consent

/-- 0–9, A–Z, plus, minus, colon. Blank padding is outside this alphabet. -/
abbrev Glyph := Fin 39
abbrev Rows := List (List Glyph)

def nameGlyph (x : Fin 36) : Glyph := ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

def readRev (base : Nat) : List Glyph → Nat
  | [] => 0
  | x :: xs => x.val + base * readRev base xs

def decRev (n : Nat) : List Glyph :=
  ⟨n % 10, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 10)) (by decide)⟩ ::
    if n < 10 then [] else decRev (n / 10)
termination_by n
decreasing_by omega

theorem decimal_exact (n : Nat) : readRev 10 (decRev n) = n := by
  rw [decRev, readRev]
  split
  · next hn => simp [readRev, Nat.mod_eq_of_lt hn]
  · rw [decimal_exact, Nat.mod_add_div]
termination_by n
decreasing_by omega

def decimal (n : Nat) : List Glyph := (decRev n).reverse

theorem decimal_inj {a b : Nat} (h : decimal a = decimal b) : a = b := by
  simpa only [decimal, List.reverse_reverse, decimal_exact] using
    congrArg (fun l => readRev 10 l.reverse) h

def signed (n : Int) : List Glyph := (if n < 0 then 37 else 36) :: decimal n.natAbs

theorem signed_inj {a b : Int} (h : signed a = signed b) : a = b := by
  obtain ⟨hs, hn⟩ := List.cons.inj h
  have := decimal_inj hn
  split at hs <;> split at hs <;> first | contradiction | omega

def hexRev : Nat → Nat → List Glyph
  | 0, _ => []
  | k + 1, n =>
    ⟨n % 16, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 16)) (by decide)⟩ ::
    hexRev k (n / 16)

theorem hex_exact (k n : Nat) (h : n < 16 ^ k) : readRev 16 (hexRev k n) = n := by
  induction k generalizing n with
  | zero => simp only [Nat.pow_zero] at h; rw [hexRev, readRev]; omega
  | succ k ih =>
    rw [hexRev, readRev, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [Nat.pow_succ] at h; exact h)), Nat.mod_add_div]

theorem hex_length (k n : Nat) : (hexRev k n).length = k := by
  induction k generalizing n <;> simp_all [hexRev]

def hexWords : List UInt64 → List Glyph
  | [] => []
  | w :: ws => (hexRev 16 w.toNat).reverse ++ hexWords ws

theorem hexWords_inj {a b : List UInt64} (h : hexWords a = hexWords b) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y ys => have := congrArg List.length h; simp [hexWords, hex_length] at this; omega
  | cons x xs ih =>
    cases b with
    | nil => have := congrArg List.length h; simp [hexWords, hex_length] at this
    | cons y ys =>
      rw [hexWords, hexWords] at h
      obtain ⟨hw, ht⟩ := List.append_inj h (by simp [hex_length])
      have he := congrArg (fun l => readRev 16 l.reverse) hw
      simp only [List.reverse_reverse, hex_exact 16 x.toNat x.toNat_lt,
        hex_exact 16 y.toNat y.toNat_lt] at he
      rw [UInt64.toNat_inj.mp he, ih ht]

def lanes (d : Digest384) : List UInt64 := [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5]

theorem digest_inj {a b : Digest384} (h : hexWords (lanes a) = hexWords (lanes b)) :
    a = b := by
  cases a; cases b
  simpa [lanes] using hexWords_inj h

/-- One pair of rows per asset keeps identifiers and signed amounts separate.
All amounts and identifiers retain their arbitrary precision. -/
def assetRows : DeltaVec → Rows
  | [] => []
  | a :: rest =>
    (10 :: 28 :: 28 :: 14 :: 29 :: 38 :: decimal a.assetId) ::
    (13 :: 14 :: 21 :: 29 :: 10 :: 38 :: signed a.delta) :: assetRows rest

theorem assetRows_inj {a b : DeltaVec} (h : assetRows a = assetRows b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      simp only [assetRows, List.cons.injEq, true_and] at h
      obtain ⟨hi, hd, ht⟩ := h
      have hei := decimal_inj hi
      have hed := signed_inj hd
      have et := ih ht
      cases x; cases y
      simp only [AssetDelta.mk.injEq, List.cons.injEq]
      exact ⟨⟨hei, hed⟩, et⟩

/-- TO, ID, CAP and ERA, then ASSET and DELTA pairs. Both 384-bit fields
print all six words in lane order, most significant nibble first per word. -/
def rows (q : AnchoredQuote) : Rows :=
  (29 :: 24 :: 38 :: q.targetPetname.name.map nameGlyph) ::
  (18 :: 13 :: 38 :: hexWords (lanes q.targetPetname.identity)) ::
  (12 :: 10 :: 25 :: 38 :: hexWords (lanes q.capDigest)) ::
  (14 :: 27 :: 10 :: 38 :: decimal q.expiryEra.toNat) :: assetRows q.netAssets

theorem rows_inj {a b : AnchoredQuote} (h : rows a = rows b) : a = b := by
  simp only [rows, List.cons.injEq, true_and] at h
  obtain ⟨hn, hi, hc, he, hv⟩ := h
  have en := (List.map_inj_right (f := nameGlyph)
    (fun _ _ hh => Fin.ext (congrArg (@Fin.val 39) hh))).mp hn
  have ei := digest_inj hi
  have ec := digest_inj hc
  have ee := UInt64.toNat_inj.mp (decimal_inj he)
  have ev := assetRows_inj hv
  rcases a with ⟨⟨_, _⟩, _, _, _⟩
  rcases b with ⟨⟨_, _⟩, _, _, _⟩
  simp_all

/-- 5×7 masks in display order, one 5-bit group per scanline. The
last slot is the only blank. Each cell also has a dark right/bottom gutter. -/
def rom : List (BitVec 35) :=
  [0b01110_10001_10011_10101_11001_10001_01110, -- 0
   0b00100_01100_00100_00100_00100_00100_01110, -- 1
   0b01110_10001_00001_00010_00100_01000_11111, -- 2
   0b11110_00001_00001_01110_00001_00001_11110, -- 3
   0b00010_00110_01010_10010_11111_00010_00010, -- 4
   0b11111_10000_10000_11110_00001_00001_11110, -- 5
   0b01110_10000_10000_11110_10001_10001_01110, -- 6
   0b11111_00001_00010_00100_01000_01000_01000, -- 7
   0b01110_10001_10001_01110_10001_10001_01110, -- 8
   0b01110_10001_10001_01111_00001_00001_01110, -- 9
   0b01110_10001_10001_11111_10001_10001_10001, -- A
   0b11110_10001_10001_11110_10001_10001_11110, -- B
   0b01111_10000_10000_10000_10000_10000_01111, -- C
   0b11110_10001_10001_10001_10001_10001_11110, -- D
   0b11111_10000_10000_11110_10000_10000_11111, -- E
   0b11111_10000_10000_11110_10000_10000_10000, -- F
   0b01111_10000_10000_10111_10001_10001_01111, -- G
   0b10001_10001_10001_11111_10001_10001_10001, -- H
   0b01110_00100_00100_00100_00100_00100_01110, -- I
   0b00111_00010_00010_00010_00010_10010_01100, -- J
   0b10001_10010_10100_11000_10100_10010_10001, -- K
   0b10000_10000_10000_10000_10000_10000_11111, -- L
   0b10001_11011_10101_10101_10001_10001_10001, -- M
   0b10001_11001_10101_10011_10001_10001_10001, -- N
   0b01110_10001_10001_10001_10001_10001_01110, -- O
   0b11110_10001_10001_11110_10000_10000_10000, -- P
   0b01110_10001_10001_10001_10101_10010_01101, -- Q
   0b11110_10001_10001_11110_10100_10010_10001, -- R
   0b01111_10000_10000_01110_00001_00001_11110, -- S
   0b11111_00100_00100_00100_00100_00100_00100, -- T
   0b10001_10001_10001_10001_10001_10001_01110, -- U
   0b10001_10001_10001_10001_10001_01010_00100, -- V
   0b10001_10001_10001_10101_10101_10101_01010, -- W
   0b10001_10001_01010_00100_01010_10001_10001, -- X
   0b10001_10001_01010_00100_00100_00100_00100, -- Y
   0b11111_00001_00010_00100_01000_10000_11111, -- Z
   0b00000_00100_00100_11111_00100_00100_00000, -- +
   0b00000_00000_00000_11111_00000_00000_00000, -- -
   0b00000_00100_00100_00000_00100_00100_00000, -- :
   0]

theorem rom_distinct : rom.Nodup := by decide +kernel

def index : Option Glyph → Nat
  | some g => g.val
  | none => 39

theorem index_lt (g : Option Glyph) : index g < rom.length := by
  change index g < 40
  cases g with
  | none => decide
  | some g => exact Nat.lt_trans g.isLt (by decide)

def bitmap (g : Option Glyph) : BitVec 35 := rom[index g]'(index_lt g)

theorem bitmap_inj {a b : Option Glyph} (h : bitmap a = bitmap b) : a = b := by
  have e := rom_distinct.eq_of_getElem_eq (index_lt a) (index_lt b) h
  cases a <;> cases b <;> simp only [index] at e
  · rfl
  · omega
  · omega
  · exact congrArg some (Fin.ext e)

/-- The leading colon marks occupied rows, even when the body is empty. -/
def cell (rs : Rows) (i j : Nat) : Option Glyph :=
  rs[j]?.bind fun line => (38 :: line)[i]?

def fits (rs : Rows) : Bool :=
  decide (rs.length ≤ 24) && rs.all fun line => decide (line.length < 106)

theorem cell_outside {rs : Rows} (ok : fits rs = true) {i j : Nat}
    (out : ¬ (i < 106 ∧ j < 24)) : cell rs i j = none := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  unfold cell
  cases h : rs[j]? with
  | none => rfl
  | some line =>
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp h
    have hl := ok.2 line (List.mem_of_getElem? h)
    apply List.getElem?_eq_none
    simp only [List.length_cons]
    omega

theorem cell_inj {a b : Rows} (h : ∀ i j, cell a i j = cell b i j) : a = b := by
  apply List.ext_getElem?
  intro j
  have hj := fun i => h i j
  unfold cell at hj
  cases ha : a[j]? <;> cases hb : b[j]? <;> rw [ha, hb] at hj
  · exact absurd (hj 0) (by simp)
  · exact absurd (hj 0) (by simp)
  · exact congrArg some (List.ext_getElem? (fun i => hj (i + 1)))

def dot (g : Option Glyph) (u v : Nat) : Bool :=
  if u < 5 ∧ v < 7 then (bitmap g).getLsbD (34 - (v * 5 + u)) else false

theorem dot_inj {a b : Option Glyph}
    (h : ∀ u v, u < 5 → v < 7 → dot a u v = dot b u v) : a = b := by
  apply bitmap_inj
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hu : (34 - k) % 5 < 5 := by omega
  have hv : (34 - k) / 5 < 7 := by omega
  have he := h _ _ hu hv
  simpa only [dot, ite_eq_left (And.intro hu hv),
    show 34 - ((34 - k) / 5 * 5 + (34 - k) % 5) = k by omega] using he

end Consent

open Consent

abbrev Framebuffer (clk : ClockDom) := Nat → Nat → Wire clk 24

/-- Reserved 636×192 physical pixels at the origin. Coordinates beyond
this rectangle are never consulted by the confirmation logic. -/
def consentRoi (x y : Nat) : Bool := decide (x < 636 ∧ y < 192)

def consentPlane {clk : ClockDom} (q : AnchoredQuote) : Framebuffer clk :=
  let rs := if fits (rows q) then rows q else [[29, 24, 24, 38, 21, 10, 27, 16, 14]] -- TOO:LARGE
  fun x y => ⟨if dot (cell rs (x / 6) (y / 8)) (x % 6) (y % 8) then 0xffffff else 0⟩

def scanout {clk : ClockDom} (q : AnchoredQuote) (untrustedFb : Framebuffer clk) :
    Framebuffer clk :=
  let trusted := consentPlane (clk := clk) q
  fun x y => if consentRoi x y then trusted x y else untrustedFb x y

theorem tui_consent_roi_unoccludable {clk : ClockDom} (q : AnchoredQuote)
    (untrustedFb₁ untrustedFb₂ : Framebuffer clk) (x y : Nat)
    (inside : consentRoi x y = true) :
    scanout q untrustedFb₁ x y = consentPlane q x y ∧
    scanout q untrustedFb₂ x y = consentPlane q x y := by
  simp only [scanout, inside, ↓reduceIte, and_self]

theorem tui_workspace_outside {clk : ClockDom} (q : AnchoredQuote)
    (fb : Framebuffer clk) (x y : Nat) (outside : consentRoi x y = false) :
    scanout q fb x y = fb x y := by
  simp [scanout, outside]

/-- Equality at the actual mux output determines every typed quote field.
Clipped lines and truncated asset lists are excluded by the same bounds
that the hardware gate checks before accepting a confirmation. -/
theorem tui_scanout_injective {clk : ClockDom} (a b : AnchoredQuote)
    (fa fb : Framebuffer clk) (ha : fits (rows a) = true) (hb : fits (rows b) = true)
    (same : ∀ x y, consentRoi x y = true → scanout a fa x y = scanout b fb x y) :
    a = b := by
  apply rows_inj
  apply cell_inj
  intro i j
  by_cases h : i < 106 ∧ j < 24
  · apply dot_inj
    intro u v hu hv
    let x := i * 6 + u
    let y := j * 8 + v
    have hr : consentRoi x y = true := decide_eq_true (by dsimp [x, y]; omega)
    have he := congrArg Wire.bits (same x y hr)
    simp only [scanout, hr, ↓reduceIte, consentPlane, ha, hb,
      show x / 6 = i by dsimp [x]; omega, show y / 8 = j by dsimp [y]; omega,
      show x % 6 = u by dsimp [x]; omega, show y % 8 = v by dsimp [y]; omega] at he
    split at he <;> split at he <;> simp_all
  · rw [cell_outside ha h, cell_outside hb h]

/-! ## Physical presentation and one-shot confirmation

The controller latches one kernel quote per grant. Its serial never wraps.
The caller supplies the registered relying-party configuration and a button
pin sampled on the display clock. Neither input comes from the framebuffer.
The raster counter counts active pixels of the dedicated band only.
-/

def tuiDigest (serial : Nat) (q : AnchoredQuote) : Digest384 :=
  let payload := (rows q).flatMap fun line =>
    framedNat line.length ++ line.map (fun g => UInt64.ofNat g.val)
  Aurora.Core.ABT.foldWordsDigest384 0x54554901 (framedNat serial ++ payload)

structure DisplayFrame (clk : ClockDom) where
  quote : AnchoredQuote
  serial : Nat
  scanned : Nat
  previous : Wire clk 1

variable {clk : ClockDom}

def startFrame (q : AnchoredQuote) (serial : Nat) (pin : Wire clk 1) : DisplayFrame clk :=
  ⟨q, serial, 0, pin⟩

def bandPixels := 636 * 192

/-- One display-clock edge, with a 24-bit output register and a sampled
button pin. Client pixels can vary arbitrarily, including mid-frame. -/
def scanEdge (s : DisplayFrame clk) (fb : Framebuffer clk) (pin : Wire clk 1) :
    Wire clk 24 × DisplayFrame clk :=
  (scanout s.quote fb (s.scanned % 636) (s.scanned / 636 % 192),
    { s with scanned := s.scanned + 1, previous := pin })

/-- The framebuffer and pin trace need not be constant for a single scanline. -/
def beforeEdge (init : DisplayFrame clk) (fb : Nat → Framebuffer clk)
    (pin : Nat → Wire clk 1) : Nat → DisplayFrame clk
  | 0 => init
  | t + 1 => (scanEdge (beforeEdge init fb pin t) (fb t) (pin t)).2

theorem beforeEdge_spec (q : AnchoredQuote) (n : Nat) (p : Wire clk 1)
    (fb : Nat → Framebuffer clk) (pin : Nat → Wire clk 1) (t : Nat) :
    let s := beforeEdge (startFrame q n p) fb pin t
    s.scanned = t ∧ s.quote = q ∧ s.serial = n := by
  induction t <;> simp_all [beforeEdge, scanEdge, startFrame]

theorem tui_first_frame_exact (q : AnchoredQuote) (n : Nat) (p : Wire clk 1)
    (fb : Nat → Framebuffer clk) (pin : Nat → Wire clk 1)
    (x y : Nat) (inside : consentRoi x y = true) :
    let t := y * 636 + x
    let s := beforeEdge (startFrame q n p) fb pin t
    t < bandPixels ∧ (scanEdge s (fb t) (pin t)).1 = consentPlane q x y := by
  have bounds := of_decide_eq_true inside
  obtain ⟨ht, hq, _⟩ := beforeEdge_spec q n p fb pin (y * 636 + x)
  refine ⟨by unfold bandPixels; omega, ?_⟩
  simp only [scanEdge, ht, hq, show (y * 636 + x) % 636 = x by omega,
    show (y * 636 + x) / 636 % 192 = y by omega]
  exact (tui_consent_roi_unoccludable _ _ (fb 0) _ _ inside).1

/-- A trusted button edge or a user-verified WebAuthn assertion. The
relying party chooses the credential, origin, RP ID and counter floor. -/
inductive ConfirmInput (clk : ClockDom)
  | button (pin : Wire clk 1)
  | webAuthn (assertion : Passkey.Assertion)

def tuiStatement (rp : Passkey.Statement) (d : Digest384) : Passkey.Statement :=
  { rp with requireUV := true, challenge := (lanes d).flatMap fun w => Passkey.beBytes 8 w.toNat }

def confirmed (s : DisplayFrame clk) (rp : Passkey.Statement) : ConfirmInput clk → Bool
  | .button pin => decide (s.previous.bits = 0 ∧ pin.bits = 1)
  | .webAuthn a =>
    decide (rp.storedSignCount.toNat < Passkey.signCount a.authData) &&
    Passkey.verifies (tuiStatement rp (tuiDigest s.serial s.quote)) a

/-- A trusted latch stores both the typed preimage and its digest. Exact
comparison keeps the mutation theorem independent of hash assumptions. -/
structure ConsentToken where
  displayed : AnchoredQuote
  digest : Digest384

def confirmationToken (s : DisplayFrame clk) (rp : Passkey.Statement)
    (input : ConfirmInput clk) : Option ConsentToken :=
  if bandPixels ≤ s.scanned ∧ fits (rows s.quote) = true ∧
      confirmed s rp input = true then
    some ⟨s.quote, tuiDigest s.serial s.quote⟩
  else none

def highAuthorityCommit (s : DisplayFrame clk) (rp : Passkey.Statement)
    (input : ConfirmInput clk) (now : UInt64) (request : AnchoredQuote) : Bool :=
  match confirmationToken s rp input with
  | none => false
  | some t =>
    decide (t.displayed = request) && decide (now < request.expiryEra) &&
    !request.targetPetname.name.isEmpty && deltaVecSorted request.netAssets &&
    digest384Eq t.digest (tuiDigest s.serial request)

theorem high_authority_commit_requires_matched_tui_digest (s : DisplayFrame clk)
    (rp : Passkey.Statement) (input : ConfirmInput clk) (now : UInt64)
    (request : AnchoredQuote) (ok : highAuthorityCommit s rp input now request = true) :
    s.quote = request ∧
    confirmationToken s rp input = some ⟨request, tuiDigest s.serial request⟩ ∧
    bandPixels ≤ s.scanned ∧ fits (rows request) = true ∧
    confirmed s rp input = true ∧ now < request.expiryEra ∧
    request.targetPetname.name ≠ [] ∧ deltaVecSorted request.netAssets = true := by
  by_cases ready : bandPixels ≤ s.scanned ∧ fits (rows s.quote) = true ∧
      confirmed s rp input = true
  · rw [highAuthorityCommit, confirmationToken, ite_eq_left ready] at ok
    simp [digest384Eq_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨rfl, expiry⟩, name⟩, sorted⟩, _⟩ := ok
    exact ⟨rfl, by simp [confirmationToken, ready], ready.1, ready.2.1,
      ready.2.2, expiry, name, sorted⟩
  · simp [highAuthorityCommit, confirmationToken, ready] at ok

theorem tui_mutation_rejected (s : DisplayFrame clk) (rp : Passkey.Statement)
    (input : ConfirmInput clk) (now : UInt64) (request : AnchoredQuote)
    (changed : s.quote ≠ request) :
    highAuthorityCommit s rp input now request = false :=
  Bool.eq_false_iff.mpr fun ok => changed
    (high_authority_commit_requires_matched_tui_digest s rp input now request ok).1

/-- The successful path is reachable for every live, canonical, fitting quote. -/
theorem tui_button_accepts (q : AnchoredQuote) (serial ticks : Nat) (rp : Passkey.Statement)
    (now : UInt64) (done : bandPixels ≤ ticks) (fitsBand : fits (rows q) = true)
    (named : q.targetPetname.name ≠ []) (sorted : deltaVecSorted q.netAssets = true)
    (live : now < q.expiryEra) :
    highAuthorityCommit (clk := clk) ⟨q, serial, ticks, ⟨0⟩⟩ rp (.button ⟨1⟩) now q = true := by
  simp [highAuthorityCommit, confirmationToken, confirmed, done, fitsBand, live,
    named, sorted, digest384Eq_eq_true_iff]

/-- Committing consumes the scanned frame and advances the challenge.
No second press or assertion can reuse the just-consumed display state. -/
def consumeGrant (s : DisplayFrame clk) (rp : Passkey.Statement)
    (input : ConfirmInput clk) (now : UInt64) (request : AnchoredQuote) :
    Option (DisplayFrame clk) :=
  if highAuthorityCommit s rp input now request then
    some (startFrame request (s.serial + 1) ⟨1⟩)
  else none

/-- Exactly one next frame for any accepted grant, including the refreshed
serial and button debounce state. -/
theorem consumeGrant_iff (s next : DisplayFrame clk) (rp : Passkey.Statement)
    (input : ConfirmInput clk) (now : UInt64) (request : AnchoredQuote) :
    consumeGrant s rp input now request = some next ↔
      highAuthorityCommit s rp input now request = true ∧
      startFrame request (s.serial + 1) ⟨1⟩ = next := by
  cases h : highAuthorityCommit s rp input now request <;> simp [consumeGrant, h]

theorem tui_no_immediate_replay (s next : DisplayFrame clk) (rp : Passkey.Statement)
    (input other : ConfirmInput clk) (now : UInt64) (request q : AnchoredQuote)
    (ok : consumeGrant s rp input now request = some next) :
    next.serial = s.serial + 1 ∧ consumeGrant next rp other now q = none := by
  unfold consumeGrant at ok
  split at ok
  · cases ok
    simp [consumeGrant, highAuthorityCommit, confirmationToken, startFrame, bandPixels]
  · contradiction

/-- Every accepted grant has already put every pixel of this exact request
on the physical port, even when the client changed its scene on every tick. -/
theorem tui_commit_after_exact_frame (q request : AnchoredQuote) (serial ticks : Nat)
    (p : Wire clk 1) (fb : Nat → Framebuffer clk) (pin : Nat → Wire clk 1)
    (rp : Passkey.Statement) (input : ConfirmInput clk) (now : UInt64)
    (ok : highAuthorityCommit (beforeEdge (startFrame q serial p) fb pin ticks)
      rp input now request = true) (x y : Nat) (inside : consentRoi x y = true) :
    let t := y * 636 + x
    t < ticks ∧ (scanEdge (beforeEdge (startFrame q serial p) fb pin t)
      (fb t) (pin t)).1 = consentPlane request x y := by
  obtain ⟨matchQ, _, done', _⟩ :=
    high_authority_commit_requires_matched_tui_digest _ _ _ _ _ ok
  obtain ⟨ht, hq, _⟩ := beforeEdge_spec q serial p fb pin ticks
  rw [ht] at done'
  rw [hq] at matchQ
  obtain ⟨before, displayed⟩ := tui_first_frame_exact q serial p fb pin x y inside
  rw [← matchQ]
  exact ⟨Nat.lt_of_lt_of_le before done', displayed⟩

/-- Real grant and two single-bit mutations, keeping the capability digest
itself unchanged. The counterparty change is in identity lane five. -/
def plantedConsent (identityTail : UInt64) (amount : Int) : AnchoredQuote :=
  ⟨⟨[10, 21, 18, 12, 14], ⟨0, 1, 2, 3, 4, identityTail⟩⟩,
   ⟨6, 7, 8, 9, 10, 11⟩, [⟨17, amount⟩], 99⟩

theorem tui_one_bit_refusals (rp : Passkey.Statement) :
    let press := fun q => highAuthorityCommit (clk := 3)
      ⟨plantedConsent 4 8, 0, bandPixels, ⟨0⟩⟩ rp (.button ⟨1⟩) 98 q
    press (plantedConsent 4 8) = true ∧
    press (plantedConsent 5 8) = false ∧ press (plantedConsent 4 9) = false := by
  refine ⟨tui_button_accepts _ _ _ _ _ (Nat.le_refl _) ?_ ?_ ?_ ?_,
    tui_mutation_rejected _ _ _ _ _ ?_, tui_mutation_rejected _ _ _ _ _ ?_⟩ <;>
    first | decide +kernel | simp [plantedConsent]

/-- Entry point from the kernel's petname book. Reject missing and ambiguous
names as well as a stale mapping to a different principal. -/
abbrev PetnameBook := List PetnameEntry

def armFromBook (book : PetnameBook) (q : AnchoredQuote) (serial : Nat)
    (pin : Wire clk 1) : Option (DisplayFrame clk) :=
  if (book.filter fun entry => decide (entry.name = q.targetPetname.name)) =
      [q.targetPetname] then some (startFrame q serial pin) else none

/-- A valid entry arms the display. A second entry for the same name
blocks arming even if it happens to name the same principal. -/
theorem armFromBook_available (book : PetnameBook) (q : AnchoredQuote)
    (serial : Nat) (pin : Wire clk 1) :
    armFromBook book q serial pin = some (startFrame q serial pin) ↔
      (book.filter fun e => decide (e.name = q.targetPetname.name)) = [q.targetPetname] := by
  unfold armFromBook
  split <;> simp [*]

/-- A complete successful interaction from a one-entry book through a
synchronized button edge. Both transitions must produce a frame. -/
theorem tui_button_progress (q : AnchoredQuote) (serial ticks : Nat)
    (rp : Passkey.Statement) (now : UInt64) (done : bandPixels ≤ ticks)
    (fitsBand : fits (rows q) = true) (named : q.targetPetname.name ≠ [])
    (sorted : deltaVecSorted q.netAssets = true) (live : now < q.expiryEra) :
    armFromBook [q.targetPetname] q serial (⟨0⟩ : Wire clk 1) =
      some (startFrame q serial ⟨0⟩) ∧
    consumeGrant (clk := clk) ⟨q, serial, ticks, ⟨0⟩⟩ rp (.button ⟨1⟩) now q =
      some (startFrame q (serial + 1) ⟨1⟩) := by
  constructor
  · simp [armFromBook]
  · exact (consumeGrant_iff _ _ _ _ _ _).mpr
      ⟨tui_button_accepts _ _ _ _ _ done fitsBand named sorted live, rfl⟩

theorem armFromBook_resolves_unique (book : PetnameBook) (q : AnchoredQuote) (serial : Nat)
    (pin : Wire clk 1) (s : DisplayFrame clk) (h : armFromBook book q serial pin = some s) :
    s.quote = q ∧ q.targetPetname ∈ book ∧
    ∀ e ∈ book, e.name = q.targetPetname.name → e = q.targetPetname := by
  unfold armFromBook at h
  split at h
  · next unique =>
    cases h
    have spec : ∀ e : PetnameEntry,
        e ∈ book ∧ e.name = q.targetPetname.name ↔ e = q.targetPetname := by
      intro e
      have := congrArg (fun xs => e ∈ xs) unique
      simpa using this
    exact ⟨rfl, ((spec _).mpr rfl).1, fun e he hn => (spec e).mp ⟨he, hn⟩⟩
  · contradiction

/-- The assertion path binds the actual JSON challenge to this frame's
digest under the registered origin and requires a fresh counter value. -/
theorem tui_webauthn_client_binding (s : DisplayFrame clk) (rp : Passkey.Statement)
    (a : Passkey.Assertion) (now : UInt64) (request : AnchoredQuote)
    (ok : highAuthorityCommit s rp (.webAuthn a) now request = true) :
    rp.storedSignCount.toNat < Passkey.signCount a.authData ∧
    ∃ ms, Passkey.Json.parse a.clientDataJSON = some (.obj ms) ∧
      Passkey.Json.named ms (Passkey.Json.key "origin") =
        [.str ((rp.origin.toList.map Char.toNat).flatMap Passkey.Json.utf16)] ∧
      Passkey.Json.named ms (Passkey.Json.key "challenge") =
        [.str (Passkey.codePoints (Passkey.base64url
          (tuiStatement rp (tuiDigest s.serial request)).challenge))] := by
  obtain ⟨hq, _, _, _, confirmed', _⟩ :=
    high_authority_commit_requires_matched_tui_digest _ _ _ _ _ ok
  simp only [confirmed, Bool.and_eq_true, decide_eq_true_eq, hq] at confirmed'
  exact ⟨confirmed'.1, Passkey.verifies_client_binding _ _ confirmed'.2⟩

end Aurora.Hardware
