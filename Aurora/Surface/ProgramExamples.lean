module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.ProgramSyntax
public import Aurora.Surface.WitnessVerifier
import Aurora.Surface.WordIntern

/-!
# Executable polarized surface programs

These programs use the same constructors and evaluator as clients. The
challenge example fixes the sponge to isolate transcript framing and phase
indices from the choice of permutation.
-/

@[expose] public section
namespace Aurora.Surface.Examples
open Aurora.Core Aurora.Core.Syntax Aurora.Surface.Core

/-- Sharing the sum twice infers an unrestricted slot without a commitment. -/
def inferredSquare :
    Term stdAlgSig [(.alg .gf2_64, .pub), (.alg .gf2_64, .pub)] [] 0 0 (.alg .gf2_64) .pub :=
  aurora% (x : pub gf64, y : pub gf64) { let s := x +r y; ret (s *r s) }

set_option maxHeartbeats 30000 in
/-- The auxiliary input is supplied independently of the public statement.
The relation is w² = x in the wrapping 64-bit ring. -/
def squareWitness :
    Term stdAlgSig [(.word 64, .pub), (.word 64, .hid)] [] 0 0 (.word 64) .hid :=
  aurora% (x : pub word64, w : hid word64) {
    commit[blinded] c : omega hid word64 := w;
    ret (((read_cell c) *64 (read_cell c)) -64 x)
  }

theorem squareWitness_compiles :
    compileWitnessVerifier 0 squareWitness 0 = some
      [.loadInput 1, .mulWires 0 0, .loadInput 0, .subWires 1 2,
       .loadConst 0, .subWires 3 4, .assertZero 5] := by
  unfold compileWitnessVerifier
  rw [emitWordVerifier_eq_nodes]
  rfl

def squareWitnessNative := witnessNativeVerifier squareWitness_compiles

def checkSquare (x : UInt64) (aux : List UInt64) :=
  evalWitnessVerifier [(.word 64,.pub),(.word 64,.hid)] [x] aux squareWitnessNative.vops

set_option maxHeartbeats 30000

def challengeProtocol : Term stdAlgSig [] [] 3 5 (.alg .gf2_64) .pub :=
  aurora%[3] {
    squeeze_challenge[gf64, 10] c : lin =>
    commit[local, 11] first : lin pub gf64 := c;
    squeeze_challenge[gf64, 12] d : lin =>
    ret ((read_cell first) +r d)
  }

theorem challengeProtocol_run (st : MachineState) :
    let s := { st with transcript := [], phaseOffset := 0, squeezeCursor := 0,
                        sponge := fun _ i => UInt64.ofNat (i + 5) }
    match (evalSem .nil .nil s challengeProtocol).1 with
    | .ok v last => v = GF2_64.mk 3#64 ∧ last.squeezeCursor = 2 ∧
        last.transcript = [10,3,0,squeezeDomainMarker 0,5,11,4,5,12,4,0,squeezeDomainMarker 1,6]
    | .trapped .. => False :=
  ⟨by cbv, rfl, rfl⟩

def bridgePair : Term stdAlgSig [(.word 64,.pub)] [] 0 0
    (.prod (.alg .gf2_64) (.alg .fp61)) .pub :=
  aurora% (bits : pub word64) {
    bridge_cut[gf64, fp61](bits) => (binary : lin, prime : lin);
    let_pair (l : lin, r : lin) := pair(binary, prime);
    ret pair(l, r)
  }

theorem bridgePair_run (v : BitVec 64) (st : MachineState) :
    (evalSem (.cons (ty := (.word 64)) (sec := .pub) v .nil) .nil st bridgePair).1 =
      .ok (embedBitVec stdAlgSig .gf2_64 v, embedBitVec stdAlgSig .fp61 v) st := by
  simp only [bridgePair, evalSem, evalExpr]
  rfl

theorem projections_run (st : MachineState) :
    (evalSem .nil .nil st (aurora% {
      ret (fst(pair(20#64, 1#64)) +64 snd(pair(2#64, 22#64)))
    })).1 = .ok 42#64 st := rfl

def chooseWord : Term stdAlgSig [(.sum (.word 64) (.word 64),.pub)] [] 0 0 (.word 64) .pub :=
  aurora% (input : pub sum(word64, word64)) {
    case_sum input of inl x : lin => { ret (x +64 1#64) }
      | inr y : lin => { ret (y -64 1#64) }
  }

theorem chooseWord_run (v : BitVec 64) (st : MachineState) :
    (evalSem (.cons (ty := (.sum (.word 64) (.word 64))) (sec := .pub) (Sum.inl v) .nil) .nil st chooseWord).1 = .ok (v + 1) st ∧
    (evalSem (.cons (ty := (.sum (.word 64) (.word 64))) (sec := .pub) (Sum.inr v) .nil) .nil st chooseWord).1 = .ok (v - 1) st :=
  ⟨rfl,rfl⟩

def boundedStep : Term stdAlgSig [] [] 0 6 (.word 64) .pub :=
  aurora% {
    theta_loop[3, 2](40#64) step (s : lin) => {
      need n : omega pub word64 := s;
      if_mux (n <64 42#64) then { ret inl(n +64 1#64, word64) }
        else { ret inr(word64, n) }
    } exit (out : lin) => { ret out }
  }

theorem boundedStep_run (st : MachineState) :
    (evalSem .nil .nil st boundedStep).1 = .ok 42#64 st := rfl

-- Even a hidden result would expose the difference between exiting and trapping.
#check_failure aurora% (flag : hid bool) {
  theta_loop[1, 0](flag) step (s : lin) => {
    if_mux s then { ret inl(true, bool) } else { ret inr(bool, false) }
  } exit (out : lin) => { ret out }
}

theorem exhaustedLoop (st : MachineState) :
    (evalSem .nil .nil st (aurora% {
      theta_loop[1, 0](7#64) step (s : lin) => { ret inl(s, word64) }
        exit (out : lin) => { ret out }
    })).1 = .trapped .outOfFuel st := rfl

def coterm : Term stdAlgSig [] [] 0 0 (.alg .fp61) .pub :=
  aurora% {
    need c : lin pub up_neg(fp61) := virt_add(virt_lift(fp61(3)), virt_lift(fp61(4)));
    ret force_virt(virt_mul(c, virt_lift(fp61(6))))
  }

theorem coterm_run (st : MachineState) :
    (evalSem .nil .nil st coterm).1 = .ok (Fp61.ofNat 42) st := rfl

theorem basis_and_integer_scaling (st : MachineState) :
    (evalSem .nil .nil st (aurora% {
      ret pair(scale(2, gf64(1)), gf64_scale(2#64, gf64(1)))
    })).1 = .ok (GF2_64.zero, GF2_64.mk 2#64) st := by
  change Aurora.Prelude.StepOutcome.ok
    (GF2_64.mul GF2_64.zero GF2_64.one, GF2_64.mul (GF2_64.mk 2#64) GF2_64.one) st = _
  rw [GF2_64.mul_one, GF2_64.mul_one]
  rfl

theorem signed_scaling (st : MachineState) :
    (evalSem .nil .nil st (aurora% {
      ret scale(-3, fp61(2)) +r fp61(7)
    })).1 = .ok (Fp61.ofNat 1) st := rfl

def dynamicAddress : Term stdAlgSig [(.word 64,.pub)] [] 0 0 (.word 64) .pub :=
  aurora% (base : pub word64) {
    need a : omega pub addr := addr_offset(word_to_addr(base), 8);
    cap_store[7,7](cap(1,7,3), a, 42#64, 8);
    cap_load[7,7](cap(1,7,1), a, 8) => x : lin;
    ret x
  }

theorem dynamicAddress_accesses (base : BitVec 64) (st : MachineState) :
    (evalSem (.cons (ty := (.word 64)) (sec := .pub) base .nil) .nil { st with meter := 2 } dynamicAddress).2.memAccesses =
      [{ space := 7, addr := base + 8, byteCount := 8, isWrite := true },
       { space := 7, addr := base + 8, byteCount := 8, isWrite := false }] := by cbv

theorem dynamicAddress_result (base : BitVec 64) (st : MachineState) :
    match (evalSem (.cons (ty := .word 64) (sec := .pub) base .nil) .nil
        { st with meter := 2 } dynamicAddress).1 with
    | .ok v last => v = 42#64 ∧ last.meter = 0
    | .trapped .. => False := by
  cbv

theorem permission_only (st : MachineState) :
    evalSem .nil .nil st (aurora% {
      cap_check[7,7](cap(1,7,3), addr(4096), 8, write);
      cap_check[7,7](cap(1,7,1), addr(4096), 8, read);
      ret 42#64
    }) = (.ok 42#64 st, StepObs.empty) := rfl

def parkedDemand : Term stdAlgSig [] [] 0 0 (.coCut (.word 64) (.word 64)) .pub :=
  aurora% { park_cut[9,1,17](word64, 34#64, expect := fst(pair(5#64, 2#64)) +64 3#64) }

theorem parkedDemand_contract (st : MachineState) :
    match (evalSem .nil .nil st parkedDemand).1 with
    | .ok half _ => half.expectedPlug = some 8#64 ∧ half.demandWords = some [8] ∧
        half.satisfiesDemand (posA := .word 64) (negB := .word 64) (Sig := stdAlgSig) 8#64 = true ∧
        half.satisfiesDemand (posA := .word 64) (negB := .word 64) (Sig := stdAlgSig) 9#64 = false
    | .trapped .. => False := ⟨rfl,rfl,rfl,rfl⟩

#check_failure aurora% { cap_store[7,2](cap(1,7,3), addr(1), 0#64, 8); ret () }
#check_failure aurora% { cap_load[7,2](cap(1,7,1), addr(1), 8) => x : lin; ret x }
#check_failure aurora% { cap_check[7,2](cap(1,7,3), addr(1), 8, write); ret () }
#check_failure aurora% { commit[local] c : lin hid word64 := 42#64; ret (read_cell c) }
#check_failure aurora% { commit[blinded] c : omega hid word64 := 42#64; ret 3#64 }
#check_failure aurora% (x : pub word64) { need x : lin pub word64 := 42#64; ret x }
#check_failure aurora% (x : pub word64) { commit[local] x : lin pub word64 := 1#64; ret (read_cell x) }
#check_failure aurora% (x : pub word64) { cap_load[7,7](cap(1,7,1), addr(1), 8) => x : lin; ret x }
#check_failure aurora% { let_pair (x : lin, x : omega) := pair(1#64,2#64); ret x }
#check_failure aurora% { bridge_cut[gf64, fp61](1#64) => (x : lin, x : omega); ret x }
#check_failure aurora% (h : pub co_cut(word64, word64)) {
  fill_cut(h, 8#64) => (x : lin, x : omega); ret x
}
#check_failure aurora% { squeeze_challenge[gf64, 1] c : lin_exact => ret gf64(1) }
#check_failure aurora% { theta_loop[2,0](1#64)
  step (s : lin) => { squeeze_challenge[fp61, 7] c : omega => ret inr(word64, s) }
  exit (out : lin) => { ret out }
}

#check_failure aurora% { ret gf64_scale(18446744073709551616, gf64(5)) }
#check_failure aurora% { ret addr_offset(addr(0), 2#32) }
#check_failure aurora% (x : pub word64, x : hid word64) { ret x }
#check_failure aurora% { park_cut[1,1,1](word64, 42#64, expect := snd(pair(missing, 1#64))) }
#check_failure aurora% (h : pub co_cut(word64, word64)) { ret fst(pair(2#64, h)) }
#check_failure aurora% (u : pub sum(word64, word64)) {
  case_sum u of inl x : lin => { ret x } | inr y : lin => { ret word_to_addr(y) }
}

end Aurora.Surface.Examples
end
