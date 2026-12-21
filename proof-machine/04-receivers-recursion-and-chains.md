# 04 — Receivers as Terms, Open `FoldAcc` Streaming & Tree Recursion, and Chain Verifiers

**Scope.** Four software families and a CIRCT hardware target consume supported verifier programs. A common derivation-to-receiver compiler and recursive `CycleSound` book emitter remain open.
**Normative references:** [`ARCHITECTURE.md`](../ARCHITECTURE.md) · [Archaeology 18: Proof Cold-Water & External Reuse](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)  
**Connects to:** [Foundations 02: SkewRig](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & NbE](../foundations/03-staging-nbe-and-supercompile.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [03 — Multi-Algebra Backends](03-multi-algebra-backends.md) · [Machines: Lifters & Binary TV](../machines-and-silicon/01-isa-lifting-and-binary-tv.md)

---

## 1. Anatomy of the Four-Verifier Split We Are Retiring

In `dregg-winter-workshop`, every new verification substrate spawned a separate verifier DSL and an expensive (or missing) equivalence bridge:

1. **Scalar C-Export Receivers (`Dsig/Verifier/{FlatC, WordRowsC, IntMulC, ArxC, WiringC, ClaimBatchC, SealC, BinPcsC}.lean`, ~90 files):**
   - Tagless-final over `Ops H T` (`UInt64` handles/tokens) so `lean-c-link` emitted runtime-free C.
   - *Cost paid:* ~300 lines of manual `RHom` / `receive_hom` boilerplate per receiver; unverified Rust statement word packing (`word_rows_lean::words`, `flat_lean::statement`) creating the absorbed-bytes vs. evaluated-words drift documented in `wiring_lean.rs:18-27`; kernel `decide +kernel` byte-list materialization burning `694 s` and `32 GB` RAM on format bounds ([`archaeology/18` Trap 12.1](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)); and `FlatCSound` left with zero inhabited end-to-end instances.
2. **Child-Verifier Monadic DSL (`PanZk/Zkvm/Transparent{Vm, Words, Wiring, Links, Opening}*.lean`, ~45 files):**
   - Re-implemented the identical verifiers in `VM V` (`VOp` lists lowered via `Aff` to `SemBook` regions or `TransparentSheetpan` pieces).
3. **Recursion Piece Templates (`Dsig/Sheetpan/Gen.lean` `Many.iter` + Rust `dsig-sheetpan`):**
   - Maintained a third mini-language for line folds and recursion rows.
4. **Hand-Written On-Chain Verifiers (`Dreggference/Evm/{KeccakSlabVerifier, WhirKeccakVerifier}.lean` & `dsig-solana-sbf`):**
   - Authored from scratch: `KeccakSlabVerifier.lean` proved EVM bytecode refined a hand-written `EvmDsl` AST—*not* that `EvmDsl` refined `Deriv.recv`—while `dsig-solana-sbf` had zero mechanized bridge to Lean.

---

## 2. From a public protocol to a bound receiver

[`epp_runEndpoints_eq_jointRun`](../Aurora/Choreo/EppAndOfflineCut.lean) identifies endpoint and joint execution with the same ring, streams, witness, oracle data and challenges. [`evalVOp_lowerVerifierSteps_eq`](../Aurora/Choreo/VerifierAndVeil.lean) concerns successfully lowered straight-line checks with stream agreement and a select law. For example, `assertWord` is refused. Automatic `Choreo → BoundReceiver` lowering must turn the supported public projection into a shell and an algebraic program while preserving the actual stream reads.

### 2.1 Input binding

[`twoStratum_receive_hom`](../Aurora/Target/TwoStratumReceiver.lean) works with independently supplied algebra inputs. [BoundReceiver](../Aurora/Target/BoundReceiver.lean) resolves actual shell events. `checkDynShell` requires empty static shell and binding lists, scoped operations and in-range slices and sources. A calldata source needs a covering absorb. Proving that this absorption precedes each dependent squeeze is an additional causal condition.

`twoStratumBound_receive_hom` fixes the word and wide conversions, public words, proof and program. A `ReceiverHom` preserves the shell output, maps the wire tape and transports acceptance **forward**. `bound_veil_plain_counts` separately relates opened and plain verdicts, tapes and pad counts. Changing from wrapping UInt64 to a prime field needs a transport argument. For example, adding one to the maximum UInt64 yields zero in word arithmetic.

### 2.2 Serialization and staging

[`encodeEnvelopeWords_length_eq`](../Aurora/Target/Envelope.lean) counts six header words, the encoded backend parameter and layout vectors and eight additional words. Multiply by eight for bytes. [`encodeCalldata_length`](../Aurora/Target/BoundKernels.lean) instead counts 32 bytes per calldata element. A description-derived codec must also prove cursor consumption and show that the absorbed words are the words evaluated.

[`stageToCoreTerm_sound` and `stageHoM_evalSem_sound`](../foundations/03-staging-nbe-and-supercompile.md) apply to affine programs and polynomial generators respectively. Neither supplies a parser for general protocol derivations. The [compiler interface](../docs/COMPILE_STATEMENTS.md) takes explicit statements.

---

## 3. Four software families and a hardware target

| Target | What the theorem covers |
|---|---|
| [C99](../Aurora/Target/ZeroGcC99Wasm.lean) | `compileVProgToC99_sound` relates UInt64 VOp evaluation to modeled C statements and slots. The renderer and external compiler need separate checks. |
| [Wasm](../Aurora/Target/ZeroGcC99Wasm.lean) | `compileVProgToWasm128_sound` gives local-machine verdict and tape under `WasmLocalLayoutValid` and `checkWasm60MiBCeiling`. `emitWasmBinaryModule_length_eq` counts bytes. Browser behavior remains a separate test. |
| [sBPF v3](../Aurora/Target/SbpfV3Emit.lean) | `compileVProgLiveSlots_total` gives compilation and mounted 1/0 verdict for scoped UInt64 programs with ≤ 4096 inputs, slot width < 512 and `8 * ops.length + 5 ≤ 1400000`. |
| [Cancun EVM](../Aurora/Target/EvmStackProof.lean) | `compileEvmStack_sound` gives mounted execution against `accepts` at the chosen modulus on successful compilation, `data.length < evmWordMod` and gas ≥ `8 * code.length + 40`. |
| [CIRCT](../Aurora/Target/CirctTimelineEmit.lean) | `compileVProgToCirct_pipeline_sound` assumes a well-formed BitVec 64 program and stable inputs. After `stageLatency + 1` cycles the model agrees on verdict and in-range tape values at registers `2k + 1`. |

### 3.1 Chain packages

[`compiledBonsaiVault_image`](../Aurora/Target/BonsaiVaultElf.lean) shows that the [eight-account Bonsai vault](../docs/CHAIN_PACKAGES.md) loads under the strict SBPFv3 loader, passes the static text check and consists of the encoded prelude, compiled public checks, staged proof, settlement verifier and suffix. A single whole-transaction equivalence for that vault remains open. [`boundPortal_create_iff`](../Aurora/Target/CancunPortalSound.lean) requires successful init emission and sufficient creation gas. Installation with the stated storage and remaining gas then succeeds iff creation value is zero. Runtime calls, deployment prices and external VM tests are distinct from these results. See [ChainPackage](../Aurora/Target/ChainPackage.lean) for the artifact entry points.

---

## 4. Ground-Zero Open `FoldAcc`, Small-Space Streaming, & Straight-Line Tree Joins

[`foldAccStep`](../Aurora/Proof/FoldCore/RamAndAccumulator.lean) advances an open accumulator on supplied steps with ordered RAM inputs and a successful merge. `sparseRam_chain_telescope` addresses cancellation of internal handoffs. The design aims to stream a single trace and join parallel shards by checking state continuity before deferring openings to a terminal batch.

The proposed `CycleSound` emitter must generate transparent child and join regions from the bound receiver, prove continuity and show zero inner hiding-bank allocation. The CIRCT pipeline and the rooted upgrade book solve different problems. The [historical comparison](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md) motivates a roughly 423k guest-cycle target (422,900 cycles). A measured Aurora join on a named workload remains outstanding.
