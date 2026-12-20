module

public import Aurora.Core.ArenaDecoder.Context
public import Aurora.Hardware.Silicon.Arithmetic

/-! Deterministic SystemVerilog for the PAST byte multiplier and an eight-word
dual-clock queue. The datapath accepts only word returns over public input
ports. Unsupported expressions and missing ports fail emission. The sequential
wrapper implements a joint reset, registered Gray pointers, and two sampling
registers per crossing. No generated source is checked in. -/

public section
namespace Aurora.Hardware.Sv

open Aurora.Core Aurora.Core.Syntax

variable {w : Nat}

abbrev Ports (w : Nat) : List (Ty stdAlgSig × SecrecyLabel) :=
  [(.word w,.pub), (.word w,.pub), (.word w,.pub), (.word w,.pub)]

abbrev Word (w : Nat) := Expr stdAlgSig (Ports w) [] (.word w) .pub
abbrev Cone (w : Nat) := Term stdAlgSig (Ports w) [] 0 0 (.word w) .pub

@[expose] def a : Word w := .phiVar (.here rfl) .nil
@[expose] def b : Word w := .phiVar (.there (.here rfl)) .nil
@[expose] def c : Word w := .phiVar (.there (.there (.here rfl))) .nil
@[expose] def mask : Word w := .phiVar (.there (.there (.there (.here rfl)))) .nil

@[expose] def parity : Word w := .bvBin .bitXor .nil (.bvBin .bitXor .nil a b) c

@[expose] def carry : Word w :=
  .bvBin .bitAnd .nil mask
    (.bvBin .bitXor .nil (.bvBin .bitAnd .nil a b)
      (.bvBin .bitAnd .nil c (.bvBin .bitXor .nil a b)))

theorem compressor_eq (x y z : BitVec w) (gf : Bool) :
    let env : PhiEnv (Ports w) :=
      .cons x (.cons y (.cons z (.cons (if gf then 0#w else (~~~(0#w) : BitVec w)) .nil)))
    (evalExpr env .nil parity, evalExpr env .nil carry) = csa3to2 x y z gf := by
  let p := evalBvBin .bitXor x y
  change (evalBvBin .bitXor p z, evalBvBin .bitAnd
    (if gf then 0#w else ~~~(0#w))
    (evalBvBin .bitXor (evalBvBin .bitAnd x y) (evalBvBin .bitAnd z p))) = _
  simp only [p, evalBvBin_bitXor, evalBvBin_bitAnd, bvXor, bvAnd, csa3to2,
    Aurora.Prelude.BoundedXor.bvXor_eq_native, Aurora.Prelude.boundedAnd_eq_native,
    Prod.mk.injEq, true_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases gf <;> simp [hi]

@[expose] def opText : BvBinOp → String
  | .bitXor => "^"
  | .bitAnd => "&"
  | .add => "+"
  | .mul => "*"
  | .sub => "-"

@[expose] def renderExpr (pins : List String) {Φ Δ ty sec} :
    Expr stdAlgSig Φ Δ ty sec → Option String
  | .phiVar v _ => pins[ArenaDecoder.phiIdx v]?
  | .bvBin op _ l r => do
    return "(" ++ (← renderExpr pins l) ++ " " ++ opText op ++ " " ++ (← renderExpr pins r) ++ ")"
  | _ => none

@[expose] def render (pins : List String) : Cone w → Option String
  | .ret _ e => renderExpr pins e
  | _ => none

@[expose] def comb (width : Nat) (op : BvBinOp) (left right : String) : Option String :=
  render (w := width) [left,right] (.ret (Nat.le_refl _) (.bvBin op .nil a b))

/-- Seven shared partial-product compressors. Each carry is shifted once,
after mode gating. The final carry-propagate adder sees zero carry in GF mode. -/
@[expose] def emitBrick : Option String := do
  let mut lines := ["module aurora_past_brick(input wire [7:0] x,y, input wire mode_gf2, output wire [15:0] product);",
    "  wire [15:0] s0 = y[0] ? {8'b0,x} : 16'b0;", "  wire [15:0] k0 = 16'b0;"]
  for i in [1:8] do
    let pins := [s!"s{i-1}", s!"k{i-1}", s!"pp{i}", "{16{~mode_gf2}}"]
    let s ← render (w := 16) pins (.ret (Nat.le_refl _) parity)
    let k ← render (w := 16) pins (.ret (Nat.le_refl _) carry)
    lines := lines ++ [
      s!"  wire [15:0] pp{i} = y[{i}] ? (" ++ "{8'b0,x}" ++ s!" << {i}) : 16'b0;",
      s!"  wire [15:0] s{i} = {s};",
      s!"  wire [15:0] k{i} = {k} << 1;"]
  let sum ← comb 16 .add "s7" "k7"
  return String.intercalate "\n" (lines ++ [s!"  assign product = {sum};", "endmodule", ""])

/-- Generate the local pointer, sample registers and next-state equations
symmetrically. Never cross a binary pointer between the two clock domains. -/
@[expose] def side (localId remoteId enable : String) : Option String := do
  let i := localId
  let add ← comb 4 .add (i ++ "bin") ("{3'b0," ++ enable ++ "}")
  let gray ← comb 4 .bitXor (i ++ "next") ("(" ++ i ++ "next >> 1)")
  return String.intercalate "\n" [
    s!"  (* async_reg = \"true\" *) reg [3:0] {i}sync1, {i}sync2;",
    s!"  wire [3:0] {i}next = {add};",
    s!"  always @(posedge {i}clk or negedge rst_n) begin",
    "    if (!rst_n) begin",
    s!"      {i}bin <= 0; {i}gray <= 0; {i}sync1 <= 0; {i}sync2 <= 0;",
    "    end else begin",
    s!"      {i}bin <= {i}next; {i}gray <= {gray};",
    s!"      {i}sync1 <= {remoteId}gray; {i}sync2 <= {i}sync1;",
    "    end", "  end"]

@[expose] def emitFifo : Option String := do
  let w ← side "w" "r" "push"
  let r ← side "r" "w" "pop"
  return String.intercalate "\n" [
    "module qsag_async_fifo_gray(input wire wclk,rclk,rst_n,winc,rinc,",
    "  input wire [15:0] wdata, output wire [15:0] rdata, output wire wfull,rempty);",
    "  reg [15:0] mem [0:7];", "  reg [3:0] wbin, rbin, wgray, rgray;",
    "  wire push = winc && !wfull;", "  wire pop = rinc && !rempty;", w, r,
    "  assign wfull = wgray == (wsync2 ^ 4'b1100);",
    "  assign rempty = rgray == rsync2;",
    "  always @(posedge wclk) if (rst_n && push) mem[wbin[2:0]] <= wdata;",
    "  assign rdata = rempty ? 16'b0 : mem[rbin[2:0]];",
    "endmodule", ""]

theorem missing_port_rejected : render (w := 16) ["x","y","z"] (.ret (Nat.le_refl _) carry) = none := by
  decide

end Aurora.Hardware.Sv
