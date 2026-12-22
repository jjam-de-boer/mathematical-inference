import Thesis.Probability.Distros.SharedSeedFixedRateCutCost

/-!
# End-to-end bit clock of the fixed-rejection reduction

The source vertex count and threshold word width are bounded by the
serialized source length. The adjacency scan and the row writer
use explicit lists, so their loop costs are assessed separately from
the small integer arithmetic. After the binary comparison with the
vertex count, the CLIQUE threshold itself also has polynomial
magnitude. This justifies decoding the formula outputs used as
structural counts by the logarithm computation.

The clock of the finishing step includes the entire serialized reply
and the stored threshold width. No time inside the entropy oracle is
included. The final bound is a concrete polynomial with natural
coefficients in those two stream lengths, under the repository's bit
visit model.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open MotzkinStraus BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

/-- All sizes used by the source-side layout are bounded by polynomials
of the original encoded input length. -/
def requestLayoutWidth (L : Nat) : Nat := layoutWidthBound (layoutInputBound L)

def requestFieldWidth (L : Nat) : Nat := L+requestLayoutWidth L+1

def requestMagnitude (L : Nat) : Nat := (16+requestFieldWidth L)^cutFieldsDegree

def requestCutWidth (L : Nat) : Nat := cutStorageBound (cutInputCap (requestMagnitude L))

private def queryWriteBound (n k L : Nat) : Nat :=
  3+k*(9*(1+2*n)+10)+1+3*(7*(1+2*L)+8)+2

private theorem writeFixedQuery_visits (words : List Bits) (errorDen : Bits) (n k L : Nat)
    (rows : ∀ row ∈ words, row.length ≤ n) (count : words.length ≤ k) (fields : errorDen.length ≤ L) :
    (writeFixedQuery words errorDen).visits ≤ queryWriteBound n k (3+L) := by
  exact writer_visits ⟨words,[],[]⟩ ⟨[true,true],[true],errorDen⟩ n k (3+L)
    rows count (by simp only [List.length_cons,List.length_nil]; omega)

private theorem edge_input_caps (L n m : Nat) (hn : n ≤ L) (hm : m ≤ n*n) :
    768 ≤ layoutInputBound L ∧ L ≤ layoutInputBound L ∧ m ≤ layoutInputBound L ∧
    200*(m+5)+2 ≤ layoutInputBound L ∧ 768*n*n+2 ≤ layoutInputBound L := by
  let X := (L+1)^2
  have large : 1 ≤ X := Nat.pow_pos (Nat.succ_pos _)
  have squares : L*L ≤ X := by
    unfold X
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have nSq : n*n ≤ X := Nat.le_trans (Nat.mul_le_mul hn hn) squares
  have mSq : m ≤ X := Nat.le_trans hm nSq
  have src : L ≤ X := by
    unfold X
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have v := Nat.mul_le_mul_left 768 nSq
  rw [← Nat.mul_assoc] at v
  have e := Nat.mul_le_mul_left 200 mSq
  change 768 ≤ 2048*X ∧ L ≤ 2048*X ∧ m ≤ 2048*X ∧
    200*(m+5)+2 ≤ 2048*X ∧ 768*n*n+2 ≤ 2048*X
  refine ⟨by omega,by omega,by omega,?_,by omega⟩
  rw [Nat.mul_add]
  omega

/-- The reciprocal error tolerance is bounded by an explicit polynomial
in the source length. This numerical magnitude estimate is independent
of both the cost of writing the query and the cost of the oracle. -/
def inverseToleranceBound (L : Nat) : Nat :=
  16*L*L*(3*(4*layoutInputBound L+1))^3

theorem fixedTolerance_inverse_polynomial {n : Nat} (graph : Graph (Fin n)) (pos : 0 < n)
    (L : Nat) (fits : n ≤ L) : (fixedTolerance graph pos).den ≤ inverseToleranceBound L := by
  let m := edgeCount graph
  let U := layoutInputBound L
  have edges : m ≤ n*n := GraphCode.edges_length_le graph
  obtain ⟨large,_,cap,me,mv⟩ := edge_input_caps L n m fits edges
  have minimum : minimumSize n m ≤ U := by
    unfold minimumSize
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by change 768 ≤ U at large; omega,cap⟩,
      Nat.max_le.mpr ⟨Nat.le_trans (Nat.div_le_self _ _) me,Nat.le_trans (Nat.div_le_self _ _) mv⟩⟩
  have anchor : anchorCount graph ≤ 2*U := Nat.le_trans (blockSize_le n m) (Nat.mul_le_mul_left 2 minimum)
  have size : codeSize graph ≤ 4*U+1 := by unfold codeSize; omega
  unfold fixedTolerance inverseToleranceBound
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 fits) fits)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 size) 3)

/-- The nontrivial branch includes graph scan, size arithmetic, the
two logarithm searches, and the complete codebook and query writers. -/
def prepareQueryBound (L : Nat) : Nat :=
  let U := layoutInputBound L
  let V := requestLayoutWidth L
  let B := requestFieldWidth L
  let W := cutFieldsWidth B
  3*(L+1)+(4*L+1)+(1+L*(L*(2*L+9)+4))+(L*L+1)+measuredLayoutBound U+(6*V+1)+
    cutFieldsBound B+readCutBound (requestMagnitude L) W+
    buildRowsBound B+queryWriteBound (3*B) V (3+W)+11

set_option maxHeartbeats 1400000 in
theorem prepareQuery_bounds (rows : Matrix) (k : Bits) (L : Nat)
    (vertices : rows.length ≤ L) (kl : k.length ≤ L) (kv : BinaryNatural.decode k ≤ rows.length) :
    (prepareQuery rows (BinaryNatural.encode rows.length) k).visits ≤ prepareQueryBound L ∧
    ∀ payload cut, (prepareQuery rows (BinaryNatural.encode rows.length) k).value = some (.ask payload cut) →
      cut.pos.length ≤ requestCutWidth L ∧ cut.neg.length ≤ requestCutWidth L ∧
      cut.den.length ≤ requestCutWidth L := by
  let n := rows.length
  let graph := rows.graph
  let nBits := BinaryNatural.encode n
  let indices := Counted.finRange n
  let edges := scanEdges rows indices.value
  let m := (Counted.length edges.value).value
  let shape := measuredLayout n m
  let d := shape.value
  let anchor := BinaryNatural.encodeCounted d.anchor
  let fields := cutFields nBits anchor.value k
  let cut := readCut fields.value
  let U := layoutInputBound L
  let V := requestLayoutWidth L
  let B := requestFieldWidth L
  let W := cutFieldsWidth B
  let C := requestMagnitude L
  have edgeEq : edges.value = GraphCode.edges graph := by
    change (scanEdges rows (Counted.finRange n).value).value = _
    rw [Counted.finRange_value,scanEdges_value]
  have mEq : m = edgeCount graph := by
    change (Counted.length edges.value).value = (GraphCode.edges graph).length
    rw [Counted.length_value,edgeEq]
  have mc : m ≤ n*n := mEq.symm ▸ GraphCode.edges_length_le graph
  obtain ⟨u0,u1,um,ue,uv⟩ := edge_input_caps L n m vertices mc
  have nc : n ≤ U := Nat.le_trans vertices u1
  obtain ⟨layoutPay,df,da,dtotal,dg,dh,ds⟩ := measuredLayout_bounds n m U u0 nc um ue uv
  change shape.visits ≤ measuredLayoutBound U at layoutPay
  have shapeEq : d = ⟨parityFree graph,anchorCount graph,codeSize graph,fillerCount graph,fillerHalf graph,
      fillerWidth graph+fillerWidth graph⟩ := by
    change (measuredLayout n m).value = _
    rw [mEq]
    exact measuredLayout_value graph
  have dimFits : nBits.length ≤ B := by
    have length : nBits.length ≤ n := BinaryNatural.encode_length_le n
    unfold B requestFieldWidth
    omega
  have anchorFits : anchor.value.length ≤ B := by
    have length : (BinaryNatural.encode d.anchor).length ≤ d.anchor := BinaryNatural.encode_length_le d.anchor
    change d.anchor ≤ layoutWidthBound U at da
    change d.anchor ≤ V at da
    rw [show anchor.value = BinaryNatural.encode d.anchor from BinaryNatural.encodeCounted_value _]
    unfold B requestFieldWidth
    omega
  have kFits : k.length ≤ B := by unfold B requestFieldWidth; omega
  have formulaPay := cutFields_visits nBits anchor.value k B dimFits anchorFits kFits
  have vf : 16 ≤ 16+B := by omega
  have inputN : BinaryNatural.decode nBits ≤ 16+B := by
    change BinaryNatural.decode (BinaryNatural.encode n) ≤ _
    rw [BinaryNatural.decode_encode]
    unfold B requestFieldWidth
    omega
  have inputA : BinaryNatural.decode anchor.value ≤ 16+B := by
    rw [show anchor.value = BinaryNatural.encode d.anchor from BinaryNatural.encodeCounted_value _,BinaryNatural.decode_encode]
    change d.anchor ≤ V at da
    unfold B requestFieldWidth
    omega
  have inputK : BinaryNatural.decode k ≤ 16+B := by unfold B requestFieldWidth; omega
  obtain ⟨_,an,pn,qn,sn⟩ := cutFields_magnitudes nBits anchor.value k (16+B) vf inputN inputA inputK
  obtain ⟨tw,aw,pw,qw,sw⟩ := cutFields_widths nBits anchor.value k B dimFits anchorFits kFits
  obtain ⟨cutPay,stored⟩ := readCut_bounds fields.value C W aw pw qw sw an pn qn sn
  have indexLength : indices.value.length = n := by simp only [indices,Counted.finRange_value,List.length_finRange]
  have edgePay := scanEdges_visits rows indices.value indexLength
  have edgeFit : edges.value.length ≤ B := by
    have exactLength : m = edges.value.length := Counted.length_value _
    have edgeWidth : edges.value.length ≤ U := exactLength ▸ um
    have wide : U ≤ V := by
      have pad : U+1 ≤ (U+1)*(U+1) := Nat.le_mul_of_pos_right (U+1) (Nat.succ_pos U)
      change U ≤ 512*((U+1)^2)
      rw [Nat.pow_two]
      omega
    unfold B requestFieldWidth
    omega
  change d.free ≤ V at df
  change d.anchor ≤ V at da
  change d.total ≤ V at dtotal
  change d.fillers ≤ V at dg
  change d.half ≤ V at dh
  change d.span ≤ V at ds
  have anchorPow : 2^d.free = d.anchor := by
    rw [shapeEq]
    rfl
  let rowsOut := buildRows n d.free d.fillers d.half d.span edges.value
  have wordsPay : rowsOut.visits ≤ buildRowsBound B := by
    apply buildRows_visits n d.free d.fillers d.half d.span edges.value B
    · unfold B requestFieldWidth; omega
    · unfold B requestFieldWidth; omega
    · unfold B requestFieldWidth; omega
    · unfold B requestFieldWidth; omega
    · unfold B requestFieldWidth; omega
    · exact edgeFit
    · rw [anchorPow]; unfold B requestFieldWidth; omega
  have rowsEq : rowsOut.value = (code graph).grid.cells.map rowOf := by
    change (buildRows n d.free d.fillers d.half d.span edges.value).value = _
    rw [shapeEq,edgeEq]
    exact buildRows_value graph
  have rowLength : ∀ row ∈ rowsOut.value, row.length ≤ 3*B := by
    intro row listed
    rw [rowsEq] at listed
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp listed
    rw [rowOf_length]
    have dimensionEq : dimension graph = d.free+1+n+d.span+1 := by rw [shapeEq]; rfl
    rw [dimensionEq]
    unfold B requestFieldWidth
    omega
  have rowCount : rowsOut.value.length ≤ V := by
    rw [rowsEq,List.length_map,code_size]
    rw [shapeEq] at dtotal
    exact dtotal
  have writePay := writeFixedQuery_visits rowsOut.value fields.value.toleranceDen (3*B) V W
    rowLength rowCount tw
  have anchorPay : anchor.visits ≤ 6*V+1 := by
    have width := BinaryNatural.encode_length_le d.anchor
    change (BinaryNatural.encodeCounted d.anchor).visits ≤ _
    rw [BinaryNatural.encodeCounted_visits]
    omega
  have measuredI : indices.visits ≤ 4*L+1 := by
    change (Counted.finRange n).visits ≤ _
    rw [Counted.finRange_visits]
    omega
  have measuredE : edges.visits ≤ 1+L*(L*(2*L+9)+4) := by
    apply Nat.le_trans edgePay
    exact Nat.add_le_add_left (Nat.mul_le_mul vertices (Nat.add_le_add_right
      (Nat.mul_le_mul vertices (by omega)) 4)) 1
  have measuredM : (Counted.length edges.value).visits ≤ L*L+1 := by
    rw [Counted.length_visits,← show m = edges.value.length from Counted.length_value _]
    exact Nat.add_le_add_right (Nat.le_trans mc (Nat.mul_le_mul vertices vertices)) 1
  have measuredN : (Counted.length rows).visits ≤ L+1 := by rw [Counted.length_visits]; omega
  let before := 3*(Counted.length rows).visits+indices.visits+edges.visits+(Counted.length edges.value).visits+shape.visits+
    anchor.visits+fields.visits+cut.visits+7
  have prior : before ≤ 3*(L+1)+(4*L+1)+(1+L*(L*(2*L+9)+4))+(L*L+1)+measuredLayoutBound U+(6*V+1)+
      cutFieldsBound B+readCutBound C W+7 := by
    unfold before
    change edges.visits ≤ 1+L*(L*(2*L+9)+4) at measuredE
    change fields.visits ≤ cutFieldsBound B at formulaPay
    change cut.visits ≤ readCutBound C W at cutPay
    omega
  change (let result := match cut.value with
    | none => (⟨none,before+2⟩ : Counted (Option Prepared))
    | some c => ⟨some (.ask (writeFixedQuery rowsOut.value fields.value.toleranceDen).value c),
        before+rowsOut.visits+(writeFixedQuery rowsOut.value fields.value.toleranceDen).visits+4⟩
    result.visits ≤ prepareQueryBound L ∧ ∀ payload c, result.value = some (.ask payload c) → _)
  cases eq : cut.value with
  | none =>
    simp only [eq]
    constructor
    · unfold prepareQueryBound
      change before+2 ≤ 3*(L+1)+(4*L+1)+(1+L*(L*(2*L+9)+4))+(L*L+1)+measuredLayoutBound U+(6*V+1)+
        cutFieldsBound B+readCutBound C W+buildRowsBound B+queryWriteBound (3*B) V (3+W)+11
      omega
    · intro payload c no
      cases no
  | some found =>
    simp only [eq]
    constructor
    · unfold prepareQueryBound
      change before+rowsOut.visits+(writeFixedQuery rowsOut.value fields.value.toleranceDen).visits+4 ≤
        3*(L+1)+(4*L+1)+(1+L*(L*(2*L+9)+4))+(L*L+1)+measuredLayoutBound U+(6*V+1)+
        cutFieldsBound B+readCutBound C W+buildRowsBound B+queryWriteBound (3*B) V (3+W)+11
      omega
    · intro payload c yes
      have same : found = c := by cases yes; rfl
      subst c
      exact stored found eq

private theorem sourceRead_visits (input : Bits) : (cliqueInput.read input).visits ≤ 20+9*input.length := by
  let digits := Codec.sequence Codec.bit
  have dp : digits.read.Pays 5 1 := Reader.sequence_pays _ _ _ Reader.bit_pays
  have mp : matrixCodec.read.Pays 9 1 := Reader.sequence_pays _ _ _ dp
  have widened : digits.read.Pays 9 1 := dp.raise (by decide) (Nat.le_refl _)
  have pair := Codec.product_pays matrixCodec digits mp widened
  have result := Reader.Pays.visits_le pair input
  exact Nat.le_trans result (by omega)

private theorem source_fields (input : Bits) (rows : Matrix) (k : Bits)
    (found : cliqueInput.decode input = some (rows,k)) : rows.length ≤ input.length ∧ k.length ≤ input.length := by
  have covered := (cliqueInput.decode_iff _ _).mp found
  rw [covered]
  change rows.length ≤ (matrixCodec.encode rows ++ (Codec.sequence Codec.bit).encode k).length ∧ _
  have dimension := encodedMatrix_vertices rows
  have digits : ((Codec.sequence Codec.bit).encode k).length = 1+2*k.length := by
    change (FiniteBinaryEncoding.sequence List.singleton k).length = _
    rw [← Writer.binaryDigits_value]
    exact binaryDigits_length k
  change _ ∧ k.length ≤ (matrixCodec.encode rows ++ (Codec.sequence Codec.bit).encode k).length
  simp only [List.length_append,digits]
  constructor <;> omega

/-- Source preparation polynomial including the reader, validated binary
threshold comparisons and, on demand, the entire oracle query. -/
def preparationBound (L : Nat) : Nat := 20+9*L+(L+1)+(6*L+1)+5*(2*L)+1+5*(L+1)+1+8+prepareQueryBound L

set_option maxHeartbeats 850000 in
theorem prepareFixed_bounds (input : Bits) :
    (prepareFixed input).visits ≤ preparationBound input.length ∧
    ∀ payload cut, (prepareFixed input).value = some (.ask payload cut) →
      cut.pos.length ≤ requestCutWidth input.length ∧ cut.neg.length ≤ requestCutWidth input.length ∧
      cut.den.length ≤ requestCutWidth input.length := by
  let L := input.length
  have read := sourceRead_visits input
  unfold prepareFixed
  cases h : (cliqueInput.read input).complete with
  | none =>
    simp only [h]
    constructor
    · unfold preparationBound
      omega
    · intro payload cut impossible
      cases impossible
  | some data =>
    obtain ⟨rows,k⟩ := data
    obtain ⟨nFit,kFit⟩ := source_fields input rows k h
    let bits := BinaryNatural.encode rows.length
    have width := BinaryNatural.encode_length_le rows.length
    have spanPay := order_visits k bits
    have lowPay := order_visits k [true]
    simp only [h,Counted.length_value,Counted.length_visits,BinaryNatural.encodeCounted_visits,
      BinaryNatural.encodeCounted_value]
    let base := (cliqueInput.read input).visits+(rows.length+1)+(6*bits.length+1)+
      (order k bits).visits+(order k [true]).visits+6
    change (let made := if (order k bits).value == .gt then
      (⟨some (.immediate [false]),base+2⟩ : Counted (Option Prepared))
      else if (order k [true]).value != .gt then ⟨some (.immediate [true]),base+2⟩
      else ⟨(prepareQuery rows bits k).value,base+(prepareQuery rows bits k).visits+2⟩
      made.visits ≤ preparationBound L ∧ ∀ payload cut, made.value = some (.ask payload cut) → _)
    have basePay : base+2 ≤ 20+9*L+(L+1)+(6*L+1)+5*(2*L)+1+5*(L+1)+1+8 := by
      change bits.length ≤ rows.length at width
      change (order k [true]).visits ≤ 5*(k.length+1)+1 at lowPay
      change (cliqueInput.read input).visits ≤ 20+9*L at read
      unfold base
      omega
    split
    · constructor
      · change base+2 ≤ _
        exact Nat.le_trans basePay (Nat.le_add_right _ _)
      · intro payload cut impossible
        cases impossible
    · rename_i keep
      have interpreted : BinaryNatural.decode k ≤ rows.length := by
        apply Nat.le_of_not_gt
        intro tooBig
        apply keep
        rw [order_value,show BinaryNatural.decode bits = rows.length from BinaryNatural.decode_encode _,
          Nat.compare_eq_gt.mpr tooBig]
        rfl
      split
      · constructor
        · change base+2 ≤ _
          exact Nat.le_trans basePay (Nat.le_add_right _ _)
        · intro payload cut impossible
          cases impossible
      · obtain ⟨work,output⟩ := prepareQuery_bounds rows k L nFit kFit interpreted
        refine ⟨?_,output⟩
        unfold preparationBound
        change base+(prepareQuery rows bits k).visits+2 ≤ _
        change (prepareQuery rows bits k).visits ≤ prepareQueryBound L at work
        omega

/-- Run the reduction around a supplied serialized oracle reply. The
reply is consumed only if preparation issued its single query. -/
def runFixed (source reply : Bits) : Counted (Option Bits) :=
  let first := prepareFixed source
  match first.value with
  | none => ⟨none,first.visits+2⟩
  | some (.immediate decision) => ⟨some decision,first.visits+2⟩
  | some (.ask _ cut) =>
    let finished := finishFixed cut reply
    ⟨finished.value,first.visits+finished.visits+2⟩

/-- End-to-end polynomial in the actual encoded input and reply lengths.
The invocation of the external oracle is the sole excluded operation. -/
def fixedReductionBitBound (source reply : Nat) : Nat :=
  let L := reply+requestCutWidth source
  preparationBound source+30+5*L+tariff L+7*tariff (3*L+1)+14

/-- Kernel-checked bit-time bound for the actual reduction functions. -/
theorem fixedReduction_bit_time (source reply : Bits) :
    (runFixed source reply).visits ≤ fixedReductionBitBound source.length reply.length := by
  obtain ⟨before,output⟩ := prepareFixed_bounds source
  let L := reply.length+requestCutWidth source.length
  unfold runFixed
  cases eq : (prepareFixed source).value with
  | none =>
    simp only [eq]
    change _ ≤ preparationBound source.length+30+5*L+tariff L+7*tariff (3*L+1)+14
    omega
  | some ready =>
    cases ready with
    | immediate decision =>
      simp only [eq]
      change _ ≤ preparationBound source.length+30+5*L+tariff L+7*tariff (3*L+1)+14
      omega
    | ask payload cut =>
      obtain ⟨a,b,c⟩ := output payload cut eq
      have bitsPay := finishFixed_visits cut reply L (by unfold L; omega)
        (by unfold L; omega) (by unfold L; omega) (by unfold L; omega)
      simp only [eq]
      change _ ≤ preparationBound source.length+30+5*L+tariff L+7*tariff (3*L+1)+14
      omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
