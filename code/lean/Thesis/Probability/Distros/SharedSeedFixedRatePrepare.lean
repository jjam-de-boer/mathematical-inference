import Thesis.Probability.Distros.SharedSeedFixedRateCodeRows
import Thesis.Probability.Distros.SharedSeedFixedRateCutFields
import Thesis.Probability.Distros.SharedSeedFixedRateLayout
import Thesis.Probability.Distros.SharedSeedFixedRateSmallDecode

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

/-- Evaluate the fixed formulas' small fields and write the rounded cut.
The internal positivity checks are established for every valid nontrivial
input by the formula certificate. -/
def readCut (fields : CutFields) : Counted (Option ReplyWords) :=
  let a := decodeSmall fields.argumentNum
  let p := decodeSmall fields.coefficientNum
  let q := decodeSmall fields.coefficientDen
  let scale := decodeSmall fields.stepScale
  let digits := binaryLog2 scale.value
  let depth := Scalar.natAdd digits.value 1
  let D := powerTwo depth.value
  let before := a.visits+p.visits+q.visits+scale.visits+digits.visits+depth.visits+D.visits+
    tariff (a.value+q.value+D.value+1)+7
  if valid : 0 < a.value ∧ 0 < q.value ∧ 0 < D.value then
    let arg : PositiveRatio := ⟨a.value,2,valid.1,by decide⟩
    let w : QProb := ⟨p.value,q.value,valid.2.1⟩
    let rounded := roundAt arg w D.value valid.2.2
    let stored := encodeCut rounded.value
    ⟨some stored.value,before+rounded.visits+stored.visits+3⟩
  else ⟨none,before+2⟩

set_option maxHeartbeats 650000 in
private theorem readCut_value {n : Nat} (graph : Graph (Fin n)) (k : Nat) (many : 2 ≤ k) (kn : k ≤ n)
    (kBits : Bits) (decodes : BinaryNatural.decode kBits = k) :
    let data := (cutFields (BinaryNatural.encode n) (BinaryNatural.encode (anchorCount graph))
      kBits).value
    let D := 2^cutDepth graph (by omega)
    let cut := (roundAt (thresholdArgument graph) (thresholdWeight graph k many) D
      (Nat.pow_pos (by decide))).value
    (readCut data).value = some (encodeCut cut).value := by
  intro data D cut
  obtain ⟨_,arg,num,den,scale⟩ := cutFields_value graph k many kn kBits decodes
  change BinaryNatural.decode data.argumentNum = _ at arg
  change BinaryNatural.decode data.coefficientNum = _ at num
  change BinaryNatural.decode data.coefficientDen = _ at den
  change BinaryNatural.decode data.stepScale = _ at scale
  have sj : (cutPrecision graph (by omega)*errorNumerator graph).log2+1 =
      cutDepth graph (by omega) := rfl
  have valid : 0 < (thresholdArgument graph).num ∧ 0 < (thresholdWeight graph k many).den ∧
      0 < 2^cutDepth graph (by omega) :=
    ⟨anchorWeight_pos graph,(thresholdWeight graph k many).den_pos,Nat.pow_pos (by decide)⟩
  simp only [readCut,decodeSmall_value,binaryLog2_value,Scalar.natAdd,powerTwo_value,arg,num,den,scale,
    sj,dif_pos valid]
  rfl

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
    let j := cutDepth graph (by omega)
    let cut := (roundAt (thresholdArgument graph) (thresholdWeight graph k many) (2^j)
      (Nat.pow_pos (by decide))).value
    (prepareQuery rows (BinaryNatural.encode rows.length) kBits).value =
      some (.ask (queryCodec.encode ((code graph).grid.cells.map rowOf,
        [[true,true],[true],fields.toleranceDen])) (encodeCut cut).value) := by
  intro graph fields j cut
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
