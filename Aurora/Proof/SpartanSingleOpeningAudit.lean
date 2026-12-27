module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.SpartanSingleOpening

set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic.SingleAudit
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.MosaicHolography Spartan

/-- Hold the commitment, two multiplication rows, and ambient width
fixed while varying how much of the upper subcube is public. -/
private def layout : MosaicSubcubeLayout :=
  ⟨5,#[⟨1,#[false,false,false,false]⟩,⟨1,#[true,false,false,false]⟩,
    ⟨1,#[false,true,false,false]⟩,⟨4,#[true]⟩]⟩

private def statement : LeafStatement layout 1 :=
  ⟨⟨3,1,4,1⟩,by decide,[⟨⟨0,by decide⟩,rfl,gf192One⟩],
    [⟨⟨1,by decide⟩,rfl,gf192One⟩],[⟨⟨2,by decide⟩,rfl,gf192One⟩],16⟩

private def matrix : Matrix W 1 := fun x y => if x 0 = y 0 then gf192One else gf192Zero

private def value (i : Nat) : W :=
  ⟨UInt64.ofNat (i+5), UInt64.ofNat (i+17), UInt64.ofNat (i+33)⟩

private def tables : Tables W := fun j _ x =>
  let i := toNatBits x
  match j with
  | 0 => value i
  | 1 => value (i+2)
  | 2 => gf192RingModel.mul (value i) (value (i+2))
  | _ => value i

private def salts : Scaled384.SaltSource := fun s i => ⟨s.toUInt64,i.toUInt64,2,3,4,5⟩

private def flip (v : W) : W := {v with w0 := v.w0 ^^^ 1}

def measure (m : Nat) : Nat × Nat × Bool :=
  let s := statement
  let p : LeafPorts := ⟨⟨9,2,6,5⟩,(List.range m).flatMap fun i => Scaled.limbs (value i),[]⟩
  let root := commitMosaic384 (packMosaicTable gf192RingModel layout tables) (salts 0)
  let old := proveLeafMosaic384 s p matrix tables salts
  let raw := proveLeafSingleOpening384 s p matrix tables salts
  let changed := {p with inputs := p.inputs.modify (p.inputs.length - 1) (· ^^^ 1)}
  -- Recompute the entire Fiat–Shamir prefix for the changed port. Merely
  -- committing to the new public statement must not authenticate its slice.
  let reissued := proveLeafSingleOpening384 s changed matrix tables salts
  let badFold := {raw with portFold := raw.portFold.modify 0 fun msg => (flip msg.1,msg.2)}
  let badHats := {raw with hats := (flip raw.hats.1,raw.hats.2)}
  let accept := verifyLeafSingleOpening384 s p root
  let ok := (portWords p).length == m && old.ports.length == m &&
    raw.portFold.length == layout.ambientVars &&
    decide (PortsBound layout s.start p tables) &&
    decide (rows (derived gf192RingModel s.segA tables matrix)
      (derived gf192RingModel s.segB tables matrix) (derived gf192RingModel s.segC tables matrix)) &&
    (match verifyLeafMosaic384 s p root (s.fsTrace p root old), accept raw with
      | some a, some b => decide (mle2 gf192RingModel matrix a.alpha a.beta = a.gamma) &&
        decide (mle2 gf192RingModel matrix b.alpha b.beta = b.gamma) &&
        decide (a.gamma = b.gamma) && hash256EqB b.vk s.implVk
      | _,_ => false) &&
    (verifyLeafSingleOpening384 s changed root raw).isNone &&
    (verifyLeafSingleOpening384 s changed root reissued).isNone &&
    (accept {raw with opening := raw.opening.set! 0 (raw.opening[0]! ^^^ 1)}).isNone &&
    (accept badFold).isNone && (accept badHats).isNone &&
    (accept {raw with portFold := raw.portFold.drop 1}).isNone &&
    (accept {raw with opening := raw.opening.extract 0 23}).isNone &&
    (accept {raw with opening := raw.opening ++ raw.opening}).isNone
  (old.wire.size,raw.wire.size,ok)

end Aurora.Proof.VirtualSpartanMosaic.SingleAudit
end
