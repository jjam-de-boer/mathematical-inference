import Thesis.Probability.Distros.SharedSeedFixedRateCodeRows
import Thesis.Probability.Distros.SharedSeedFixedRateCutFields
import Thesis.Probability.Distros.SharedSeedFixedRateLayout
import Thesis.Probability.Distros.SharedSeedFastFixedCut

/-!
# Preparing the actual single oracle query

An input is a graph matrix and a little-endian natural threshold. The
existing upper-triangle semantics specify the graph for any parsed matrix.
The threshold stays in binary while the two trivial cases are handled.
On every other input the reduction scans the graph once, computes the
small layout, enumerates the literal codebook and writes the query
under the constant budget. The rounded cut is retained at the caller.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open MotzkinStraus BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

/-- The CLIQUE input uses the declared graph codec and a terminated
little-endian threshold. High zero digits have their usual value. -/
def cliqueInput : Codec (Matrix × Bits) :=
  matrixCodec.product (Codec.sequence Codec.bit)

/-- The two paths either write a direct Boolean answer or emit one
literal oracle query together with the caller's trusted comparison cut. -/
inductive Prepared where
  | immediate (decision : Bits)
  | ask (payload : Bits) (cut : ReplyWords)

/-- Read the required precision from the significant width of the
already computed scale. Build the threshold directly as three binary
words, allowing redundant positive and negative numerators. -/
def storedCut (fields : CutFields) : Counted ReplyWords :=
  let precision := activeWidth fields.stepScale
  let result := roundCutWords fields.argumentNum ⟨fields.coefficientNum,fields.coefficientDen⟩ precision.value
  ⟨result.value,precision.visits+result.visits+2⟩

/-- Only binary comparisons precede the logarithm evaluator. The
nontrivial CLIQUE path supplies a log argument of at least one and
a positive weight denominator. -/
def readCut (fields : CutFields) : Counted (Option ReplyWords) :=
  let a := order fields.argumentNum [false,true]
  let d := order fields.coefficientDen []
  let before := a.visits+d.visits+4
  if (a.value == .lt) || (d.value != .gt) then
    ⟨none,before+2⟩
  else
    let cut := storedCut fields
    ⟨some cut.value,before+cut.visits+3⟩

private theorem argument_at_least_two {n : Nat} (graph : Graph (Fin n)) :
    2 ≤ (thresholdArgument graph).num := by
  change 2 ≤ 2*(2*anchorCount graph+1)-1
  have live : 0 < anchorCount graph := Nat.pow_pos (by decide)
  omega

private theorem readCut_value {n : Nat} (graph : Graph (Fin n)) (k : Nat) (many : 2 ≤ k) (kn : k ≤ n)
    (kBits : Bits) (decodes : BinaryNatural.decode kBits = k) :
    let data := (cutFields (BinaryNatural.encode n) (BinaryNatural.encode (anchorCount graph)) kBits).value
    (readCut data).value = some (storedCut data).value := by
  intro data
  obtain ⟨_,arg,_,den,_⟩ := cutFields_value graph k many kn kBits decodes
  change BinaryNatural.decode data.argumentNum = _ at arg
  change BinaryNatural.decode data.coefficientDen = _ at den
  have large : 2 ≤ BinaryNatural.decode data.argumentNum := arg ▸ argument_at_least_two graph
  have avail : 0 < BinaryNatural.decode data.coefficientDen := den ▸ (thresholdWeight graph k many).den_pos
  have first : ((order data.argumentNum [false,true]).value == .lt) = false := by
    cases seen : (order data.argumentNum [false,true]).value with
    | lt =>
      rw [order_value] at seen
      have fail : BinaryNatural.decode data.argumentNum < 2 := Nat.compare_eq_lt.mp seen
      omega
    | eq => rfl
    | gt => rfl
  have second : (order data.coefficientDen []).value = .gt := by
    rw [order_value]
    exact Nat.compare_eq_gt.mpr avail
  simp only [readCut,first,second,Bool.false_or,bne,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,if_false]

/-- Every stored nontrivial cut has a positive denominator and the
numeric midpoint certificate needed by the encoded decision. -/
theorem storedCut_certificate {n : Nat} (graph : Graph (Fin n)) (k : Nat) (many : 2 ≤ k)
    (kn : k ≤ n) (kBits : Bits) (decodes : BinaryNatural.decode kBits = k) :
    let data := (cutFields (BinaryNatural.encode n) (BinaryNatural.encode (anchorCount graph)) kBits).value
    let cut := (storedCut data).value
    ∃ cp : 0 < BinaryNatural.decode cut.den, MidpointRounded graph k many kn (cut.ratio cp) := by
  intro data cut
  obtain ⟨_,arg,num,den,scale⟩ := cutFields_value graph k many kn kBits decodes
  change BinaryNatural.decode data.argumentNum = _ at arg
  change BinaryNatural.decode data.coefficientNum = _ at num
  change BinaryNatural.decode data.coefficientDen = _ at den
  change BinaryNatural.decode data.stepScale = _ at scale
  let weight : LogFraction := ⟨data.coefficientNum,data.coefficientDen⟩
  let w := thresholdWeight graph k many
  have wp : weight.Valid := by
    change 0 < BinaryNatural.decode data.coefficientDen
    rw [den]
    exact w.den_pos
  have ratioEq (u v : QProb) (sameNum : u.num = v.num) (sameDen : u.den = v.den) : u = v := by
    cases u
    cases v
    cases sameNum
    cases sameDen
    rfl
  have wEq : weight.mass wp = w := ratioEq _ _ num den
  have ap : 0 < BinaryNatural.decode data.argumentNum := by
    rw [arg]
    exact (thresholdArgument graph).num_pos
  let p := (activeWidth data.stepScale).value
  have beyond := activeWidth_value_bound data.stepScale
  change BinaryNatural.decode data.stepScale < 2^p at beyond
  have errorCap : 4*(fixedTolerance graph (by omega)).den ≤ 2^p := by
    rw [scale] at beyond
    have nonzero : 1 ≤ errorNumerator graph := Nat.le_trans (by decide : 1 ≤ 7) (Nat.le_max_left ..)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ nonzero) (Nat.le_of_lt beyond)
  exact ⟨roundCutWords_valid data.argumentNum weight p ap wp,
    roundCutWords_certified graph k many kn data.argumentNum weight p arg wp wEq errorCap⟩

/-- The writer uses the existing query codec. Its other two fields are
exactly three and one, for rejection (1/3) and a unit tolerance
numerator. Neither field depends on the CLIQUE threshold. -/
def writeFixedQuery (words : List Bits) (errorDen : Bits) : Writer.Write :=
  queryWriter ⟨words,[],[]⟩ ⟨[true,true],[true],errorDen⟩

theorem writeFixedQuery_value (words : List Bits) (errorDen : Bits) :
    (writeFixedQuery words errorDen).value = queryCodec.encode (words,[[true,true],[true],errorDen]) :=
  queryWriter_value ..

/-- The branch for (2 le k le n). Its inputs are already parsed.
The original dimension is provided in binary by the caller. -/
def prepareQuery (rows : Matrix) (nBits kBits : Bits) : Counted (Option Prepared) :=
  let indices := Counted.finRange rows.length
  let edges := scanEdges rows indices.value
  let m := Counted.length edges.value
  let layout := measuredLayout rows.length m.value
  let data := layout.value
  let anchor := BinaryNatural.encodeCounted data.anchor
  let fields := cutFields nBits anchor.value kBits
  let cut := readCut fields.value
  -- The structural dimension is accessed for indices, layout and row generation.
  let charge := 3*(Counted.length rows).visits+indices.visits+edges.visits+m.visits+layout.visits+anchor.visits+fields.visits+cut.visits+7
  match cut.value with
  | none => ⟨none,charge+2⟩
  | some comparison =>
    let rows := buildRows rows.length data.free data.fillers data.half data.span edges.value
    let query := writeFixedQuery rows.value fields.value.toleranceDen
    ⟨some (.ask query.value comparison),charge+rows.visits+query.visits+4⟩

set_option maxHeartbeats 900000 in
/-- The emitted query and stored cut have the promised semantics. The
same codebook is used by the executable writer and the sharp bounds. -/
theorem prepareQuery_value (rows : Matrix) (k : Nat) (many : 2 ≤ k) (kn : k ≤ rows.length)
    (kBits : Bits) (decodes : BinaryNatural.decode kBits = k) :
    let graph := rows.graph
    let fields := (cutFields (BinaryNatural.encode rows.length) (BinaryNatural.encode (anchorCount graph))
      kBits).value
    let cut := (storedCut fields).value
    (prepareQuery rows (BinaryNatural.encode rows.length) kBits).value =
      some (.ask (queryCodec.encode ((code graph).grid.cells.map rowOf,
        [[true,true],[true],fields.toleranceDen])) cut) := by
  intro graph fields cut
  have measured : (measuredLayout rows.length (GraphCode.edges rows.graph).length).value =
    ⟨parityFree rows.graph,anchorCount rows.graph,codeSize rows.graph,fillerCount rows.graph,
      fillerHalf rows.graph,fillerWidth rows.graph+fillerWidth rows.graph⟩ :=
    measuredLayout_value rows.graph
  simp only [prepareQuery,Counted.finRange_value,scanEdges_value,Counted.length_value]
  rw [measured]
  simp only [BinaryNatural.encodeCounted_value,readCut_value rows.graph k many kn kBits decodes,
    buildRows_value rows.graph,writeFixedQuery_value]
  rfl

/-- Parse the complete input, then compare the encoded threshold with
the dimension and with one. Huge threshold values are never expanded
into loops. A malformed bit string has no decision or oracle query. -/
def prepareFixed (stream : Bits) : Counted (Option Prepared) :=
  let read := cliqueInput.read stream
  match read.complete with
  | none => ⟨none,read.visits+2⟩
  | some (rows,k) =>
    let length := Counted.length rows
    let nBits := BinaryNatural.encodeCounted length.value
    let span := order k nBits.value
    let small := order k [true]
    let charge := read.visits+length.visits+nBits.visits+span.visits+small.visits+6
    if span.value == .gt then ⟨some (.immediate [false]),charge+2⟩
    else if small.value != .gt then ⟨some (.immediate [true]),charge+2⟩
    else
      let query := prepareQuery rows nBits.value k
      ⟨query.value,charge+query.visits+2⟩

/-- Truncation and trailing input are rejected before any oracle request. -/
theorem prepareFixed_malformed (stream : Bits) (bad : cliqueInput.decode stream = none) :
    (prepareFixed stream).value = none := by
  change (cliqueInput.read stream).complete = none at bad
  simp only [prepareFixed,bad]

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
