module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundPortal
public import Aurora.Target.BoundPortalRuns
public import Aurora.Target.CancunMerkleProof

/-! The two Merkle equations and tags of the current and proposed leaf
consume transaction data. All predicates below refer to the actual byte
buffer, including short or extra data. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Prelude Aurora.Mounts.JauneEvmMount
open Aurora.Lift CancunShell

namespace BoundPortal

variable {w : CancunWorld} {xs : Stack}

theorem runCD (i : Nat) (hi : i < 8) (hs : xs.length ≤ 24) :
    Runs w xs (cdValue w.calldata i :: xs) (cLoad i) 2 6 := by
  intro pc gas tail m u h hg
  exact ⟨m,u,gas-6,run_cLoad (atStack w xs m u) pc gas i hi ⟨tail,h⟩ hs hg,Nat.le_refl _⟩

theorem runPair (x : EvmWord) (right : Bool) (i : Nat) (hi : i < 8)
    (hs : xs.length ≤ 16) :
    Runs w (x::xs) (pairValue right x (cdValue w.calldata i)::xs)
      (hashPair right i) (hashPairSteps right i) 500 := by
  intro pc gas tail m u h hg
  obtain ⟨m',rem,hr,hg'⟩ := run_hashPair (atStack w (x::xs) m u) pc gas right i x xs
    hi ⟨tail,h⟩ rfl hs hg
  exact ⟨m',u,rem,hr,hg'⟩

theorem runInput (j : Fin 4) (hs : xs.length ≤ 16) :
    Runs w xs (limbValue (cdValue w.calldata 3) j :: xs) (limb 3 j) 53 500 := by
  intro pc gas tail m u h hg
  obtain ⟨rem,hr,hg'⟩ := run_limb (atStack w xs m u) pc gas 3 j (by decide) ⟨tail,h⟩ hs hg
  exact ⟨m,u,rem,hr,hg'⟩

theorem runChallenge (hs : xs.length ≤ 16) :
    Runs w xs (squeezeValue (cdValue w.calldata 0) :: xs) (squeezeLeaf 0) 66 500 := by
  intro pc gas tail m u h hg
  obtain ⟨m',rem,hr,hg'⟩ := run_squeezeLeaf (atStack w xs m u) pc gas 0 (by decide)
    ⟨tail,h⟩ hs hg
  exact ⟨m',u,rem,hr,hg'⟩

@[expose] def q : EvmWord := BitVec.ofNat 256 p251

theorem flagAnd (a b : Bool) :
    (boolToWord a &&& boolToWord b) = boolToWord (b && a) := by
  cases a <;> cases b <;> rfl

theorem flagNot (a : Bool) : evmIsZero (boolToWord a) = boolToWord (!a) := by
  cases a <;> rfl

@[expose] def guardOk (w : CancunWorld) : Bool :=
  (192#256 == BitVec.ofNat 256 w.calldata.length) &&
  (w.storage 1 == BitVec.ofNat 256 w.caller.toNat) &&
  (w.storage 2 == cdValue w.calldata 4) &&
  !(1 + cdValue w.calldata 4 == 0#256) &&
  !(cdValue w.calldata 3 == cdValue w.calldata 0)

theorem flagDouble (a : EvmWord) : evmIsZero (evmIsZero a) = boolToWord (!(a == 0#256)) :=
  flagNot (a == 0#256)

theorem runHeader (w : CancunWorld) :
    Runs w [] [boolToWord (guardOk w),q] header 29 4279 := by
  have s := (runModulus (w := w) (xs := []) q (by simp))
    |>.seq (runLoadSize (by simp))
    |>.seq (runPush 192 (by simp))
    |>.seq (runEq _ _)
    |>.seq (runCaller (by simp))
    |>.seq (runPush 1 (by simp))
    |>.seq (runSload _)
    |>.seq (runEq _ _)
    |>.seq (runAnd _ _)
    |>.seq (runCD 4 (by decide) (by simp))
    |>.seq (runPush 2 (by simp))
    |>.seq (runSload _)
    |>.seq (runEq _ _)
    |>.seq (runAnd _ _)
    |>.seq (runCD 4 (by decide) (by simp))
    |>.seq (runPush 1 (by simp))
    |>.seq (runAdd _ _)
    |>.seq (runIsZero _)
    |>.seq (runIsZero _)
    |>.seq (runAnd _ _)
    |>.seq (runCD 0 (by decide) (by simp))
    |>.seq (runCD 3 (by decide) (by simp))
    |>.seq (runEq _ _)
    |>.seq (runIsZero _)
    |>.seq (runAnd _ _)
  simp only [evmEq, flagAnd, flagDouble, flagNot, List.append_assoc] at s
  exact s

@[expose] def path : List MerkleStep256 := [⟨default,true⟩,⟨default,false⟩]

@[expose] def openingRoot (cd : Bytes) (idx : Nat) : EvmWord :=
  pairValue false (pairValue true (cdValue cd idx) (cdValue cd 1)) (cdValue cd 2)

@[expose] def pathOk (w : CancunWorld) (ok : Bool) : Bool :=
  ok && (w.storage 0 == openingRoot w.calldata 0) &&
    (cdValue w.calldata 5 == openingRoot w.calldata 3)

theorem runOpenings (w : CancunWorld) (ok : Bool) :
    Runs w [boolToWord ok,q] [boolToWord (pathOk w ok),q] (openings path path) 62 4133 := by
  have s := (runCD (w := w) (xs := [boolToWord ok,q]) 0 (by decide) (by simp))
    |>.seq (runPair _ true 1 (by decide) (by simp))
    |>.seq (runPair _ false 2 (by decide) (by simp))
    |>.seq (runPush 0 (by simp))
    |>.seq (runSload _)
    |>.seq (runEq _ _)
    |>.seq (runAnd _ _)
    |>.seq (runCD 3 (by decide) (by simp))
    |>.seq (runPair _ true 1 (by decide) (by simp))
    |>.seq (runPair _ false 2 (by decide) (by simp))
    |>.seq (runCD 5 (by decide) (by simp))
    |>.seq (runEq _ _)
    |>.seq (runAnd _ _)
  simp only [evmEq, flagAnd, List.append_assoc] at s
  exact s

@[expose] def productOk (a b c : EvmWord) : Bool :=
  c == evmMulmod a b q

@[expose] def foldOk (a b r d : EvmWord) : Bool :=
  d == evmAddmod (evmAddmod (evmMulmod 3 a q) (evmMulmod 5 b q) q) r q

@[expose] def equations (cd : Bytes) (ok : Bool) : Bool :=
  let x := limbValue (cdValue cd 3)
  ok && productOk (x 0) (x 1) (x 2) &&
    foldOk (x 0) (x 1) (squeezeValue (cdValue cd 0)) (x 3)

private theorem runSwap2 (x y z : EvmWord) :
    Runs w (x::y::z::xs) (z::y::x::xs) [0x91] 1 3 := by
  refine Runs.one _ _ (by decide) (.swap 2) (fun _ => rfl) ?_
  intro pc gas m warm hd hg
  have swapped : stackSwapAt (x::y::z::xs) 2 = some (z::y::x::xs) := rfl
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, swapped, gasVeryLow,
    decide_eq_true_eq,hg,↓reduceIte]
  rfl

theorem runArithmetic (w : CancunWorld) (ok : Bool) :
    Runs w [boolToWord ok,q] [boolToWord (equations w.calldata ok),q]
      (arithmetic template) 401 3576 := by
  have s := (runDup (w := w) (xs := [boolToWord ok,q]) 1 q (by simp) rfl 0x81 (fun _ => rfl))
    |>.seq (runInput 1 (by simp))
    |>.seq (runInput 0 (by simp))
    |>.seq (runMulmod _ _ _)
    |>.seq (runInput 2 (by simp))
    |>.seq (runEq _ _)
    |>.seq (runAnd _ _)
    |>.seq (runDup 1 q (by simp) rfl 0x81 (fun _ => rfl))
    |>.seq (runDup 2 q (by simp) rfl 0x82 (fun _ => rfl))
    |>.seq (runInput 1 (by simp))
    |>.seq (runPush 5 (by simp))
    |>.seq (runMulmod _ _ _)
    |>.seq (runDup 3 q (by simp) rfl 0x83 (fun _ => rfl))
    |>.seq (runInput 0 (by simp))
    |>.seq (runPush 3 (by simp))
    |>.seq (runMulmod _ _ _)
    |>.seq (runAddmod _ _ _)
    |>.seq (runChallenge (by simp))
    |>.seq (runDup 3 q (by simp) rfl 0x83 (fun _ => rfl))
    |>.seq (runSwap2 _ _ _)
    |>.seq (runAddmod _ _ _)
    |>.seq (runInput 3 (by simp))
    |>.seq (runEq _ _)
    |>.seq (runAnd _ _)
  simp only [evmEq, flagAnd, List.append_assoc] at s
  exact s

@[expose] def checks : Bytes := header ++ openings path path ++ arithmetic template

@[expose] def checksOk (w : CancunWorld) : Bool :=
  equations w.calldata (pathOk w (guardOk w))

theorem runChecks (w : CancunWorld) :
    Runs w [] [boolToWord (checksOk w),q] checks 492 11988 :=
  ((runHeader w).seq (runOpenings w _)).seq (runArithmetic w _)

theorem checks_length : checks.length = 731 := by decide +kernel

/-- A PC-independent split of the artifact at the last conditional branch. -/
theorem compile_receiver :
    compile template = some (nonpayableGuard ++ header ++ openings path path ++ arithmetic template ++ finish) := by
  have safe : checkDynShell template = true := by decide +kernel
  have bound : JauneEvm.checkEip170ByteLength
      (nonpayableGuard ++ header ++ openings path path ++ arithmetic template ++ finish).length = true := by
    have hl : (nonpayableGuard ++ header ++ openings path path ++ arithmetic template ++ finish).length = 765 := by
      have ht : (nonpayableGuard ++ checks ++ finish).length = 765 := by
        rw [List.length_append, List.length_append, nonpayableGuard_length, checks_length]
        rfl
      simpa only [checks, List.append_assoc] using ht
    rw [hl]; decide
  have hp :
      ([true,false] : List Bool).map (fun side => MerkleStep256.mk default side) = path := rfl
  simp only [template,rotateReceiver,compile,beq_self_eq_true] at safe bound ⊢
  simp only [safe,hp,bound]
  rfl

theorem runtime_eq :
    boundPortalRuntime = nonpayableGuard ++ (checks ++ finish) := by
  rw [boundPortalRuntime, compile_receiver, Option.getD_some, checks]
  simp only [List.append_assoc]

theorem runtime_length : boundPortalRuntime.length = 765 := by
  have len := congrArg List.length runtime_eq
  rw [List.length_append,List.length_append,nonpayableGuard_length,checks_length] at len
  exact len

end BoundPortal
end Aurora.Target.ChainPackage
end
