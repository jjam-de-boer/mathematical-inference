import Thesis.Probability.Distros.SharedSeedFrontierWordGraph
import Thesis.Probability.Distros.SharedSeedFrontierWordDecode

/-!
# The encoded, single-query approximation reduction

One request is issued on a graph with an edge. An answer is a
length-delimited positive part, negative part and denominator, in
little-endian binary. The same finite words are consumed by the measured
comparison, without reducing fractions. The comparison and answer writer
are charged separately from the reader and graph constructor.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery

open MotzkinStraus BitStream BitStream.BinaryWord

private def digitsCodec := Codec.sequence Codec.bit

/-- The three reply fields have order positive, negative, denominator. -/
def replyCodec : Codec (Bits × Bits × Bits) := digitsCodec.product (digitsCodec.product digitsCodec)

/-- The decoder rejects a malformed reply, trailing bits and a zero
implicit denominator. The width returned is a serialized binary natural.
The structural dimension is trusted only when it comes from `prepare`. -/
def finish (vertices : Nat) (dim size : Bits) (stream : Bits) : Counted (Option Bits) :=
  let parsed := replyCodec.read stream
  match parsed.complete with
  | none => ⟨none,parsed.visits+2⟩
  | some (pos,neg,den) =>
    let nonzero := order den []
    if nonzero.value == .gt then
      let width := scanWidths dim size ⟨pos,neg,den⟩ vertices
      let encoded := BinaryNatural.encodeCounted width.value
      let written := Writer.binaryDigits encoded.value
      ⟨some written.value,parsed.visits+nonzero.visits+width.visits+encoded.visits+written.visits+6⟩
    else ⟨none,parsed.visits+nonzero.visits+6⟩

/-- The measured reply parser pays for every visited input bit. -/
theorem reply_read_visits (stream : Bits) : (replyCodec.read stream).visits ≤ 30+5*stream.length := by
  have dig : digitsCodec.read.Pays 5 1 := Reader.sequence_pays _ _ _ Reader.bit_pays
  have pair := Codec.product_pays digitsCodec digitsCodec dig dig
  have cmp := Codec.product_pays digitsCodec (digitsCodec.product digitsCodec) dig pair
  have bound := Reader.Pays.visits_le cmp stream
  exact Nat.le_trans bound (by omega)

/-- Each decoded field is bounded by the entire serialized reply. -/
theorem reply_fields_le (stream : Bits) (pos neg den : Bits)
    (found : replyCodec.decode stream = some (pos,neg,den)) :
    pos.length ≤ stream.length ∧ neg.length ≤ stream.length ∧ den.length ≤ stream.length := by
  have encoded := (replyCodec.decode_iff stream (pos,neg,den)).mp found
  rw [encoded]
  change pos.length ≤ ((digitsCodec.encode pos) ++ ((digitsCodec.encode neg) ++ (digitsCodec.encode den))).length ∧ _
  have width (bits : Bits) : (digitsCodec.encode bits).length = 1+2*bits.length :=
    by
      change (FiniteBinaryEncoding.sequence List.singleton bits).length = _
      rw [← Writer.binaryDigits_value]
      exact binaryDigits_length bits
  change _ ∧ neg.length ≤ ((digitsCodec.encode pos) ++ ((digitsCodec.encode neg) ++ (digitsCodec.encode den))).length ∧
    den.length ≤ ((digitsCodec.encode pos) ++ ((digitsCodec.encode neg) ++ (digitsCodec.encode den))).length
  simp only [List.length_append,width]
  exact ⟨by omega,by omega,by omega⟩

private theorem order_pos_word (den : Bits) (positive : 0 < BinaryNatural.decode den) : (order den []).value = .gt := by
  rw [order_value]
  exact Nat.compare_eq_gt.mpr positive

/-- The emitted answer is the proved numerical decoder, after exact
bit-stream parsing and exact cross multiplication on each candidate. -/
theorem finish_value (vertices : Nat) (dimension size : Bits) (reply : ReplyWords)
    (aligned : BinaryNatural.decode dimension = vertices) (np : 0 < BinaryNatural.decode dimension)
    (rp : 0 < BinaryNatural.decode reply.den) :
    (finish vertices dimension size (replyCodec.encode (reply.pos,reply.neg,reply.den))).value =
      some (Writer.binaryDigits (BinaryNatural.encode
        (decode (BinaryNatural.decode dimension) (BinaryNatural.decode size) np (reply.ratio rp)))).value := by
  have parsed : (replyCodec.read (replyCodec.encode (reply.pos,reply.neg,reply.den))).complete =
      some (reply.pos,reply.neg,reply.den) := (replyCodec.decode_iff _ _).mpr rfl
  have ran := (congrArg (fun k => (scanWidths dimension size reply k).value) aligned.symm).trans
    (scanWidths_value dimension size reply np rp)
  simp only [finish,parsed,order_pos_word _ rp,BEq.rfl,if_true,BinaryNatural.encodeCounted_value,ran]

/-- Polynomial charge in the largest of the supplied word lengths and
the structural dimension. The answer parser and the writer for the
recovered width are included. -/
def finishBound (L : Nat) : Nat := 30+5*L+tariff L+(1+L*scanIterationBound L)+(6*L+1)+5*(2+2*L)+6

theorem finish_visits (vertices : Nat) (dimension size stream : Bits) (L : Nat)
    (count : vertices ≤ L) (dim : dimension.length ≤ L) (sz : size.length ≤ L)
    (sized : stream.length ≤ L) : (finish vertices dimension size stream).visits ≤ finishBound L := by
  have parseCost := Nat.le_trans (reply_read_visits stream) (Nat.add_le_add_left (Nat.mul_le_mul_left 5 sized) 30)
  unfold finish
  cases found : (replyCodec.read stream).complete with
  | none =>
    simp only [found]
    unfold finishBound
    omega
  | some triple =>
    obtain ⟨pos,neg,den⟩ := triple
    simp only [found]
    obtain ⟨p,q,d⟩ := reply_fields_le stream pos neg den found
    have orderCost := (tariff_covers den [] L (Nat.le_trans d sized) (Nat.zero_le _)).2.2.2.1
    let reply : ReplyWords := ⟨pos,neg,den⟩
    have scanCost := scanWidths_visits dimension size reply vertices L count dim sz
      (Nat.le_trans p sized) (Nat.le_trans q sized) (Nat.le_trans d sized)
    have scanCap := Nat.le_trans scanCost (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 1)
    let width := (scanWidths dimension size reply vertices).value
    have outWidth := Nat.le_trans (BinaryNatural.encode_length_le width)
      (Nat.le_trans (scanWidths_bounded dimension size reply vertices) count)
    have writer := Writer.binaryDigits_linear (BinaryNatural.encode width)
    unfold Counted.Linear at writer
    rw [binaryDigits_length] at writer
    split
    · simp only [BinaryNatural.encodeCounted_visits,BinaryNatural.encodeCounted_value]
      change _ + _ + (scanWidths dimension size reply vertices).visits +
        (6*(BinaryNatural.encode width).length+1)+(Writer.binaryDigits (BinaryNatural.encode width)).visits+6 ≤ _
      unfold finishBound
      omega
    · simp only
      unfold finishBound
      omega

/-- Successful query data, including the actual bytes that are sent to
the oracle and the trusted fields that remain at the caller. -/
def queryCodec : Codec (Matrix × Matrix) := matrixCodec.product matrixCodec

theorem queryWriter_value (data : GraphWords) (numbers : QueryFields) :
    (queryWriter data numbers).value =
      queryCodec.encode (data.rowBits,[numbers.budgetDen,numbers.toleranceNum,numbers.toleranceDen]) := by
  simp only [queryWriter,Writer.join_value,Writer.sequence_value,Writer.binaryDigits_value]
  rfl

/-- A graph with at least one edge takes the one-query branch. The very
fields in the emitted query have the budget and tolerance proved by
the entropy expansion, and the code words are in canonical coordinate
order. -/
theorem prepare_query (rows : Matrix) (a b : Fin rows.length) (edge : rows.graph.edge a b = true) :
    let n := rows.length
    let code := GraphCode.code rows.graph
    let data := (graphWords rows).value
    let q := (queryFields data.dimension data.size).value
    let positive := code.dim_positive (GraphCode.multiple_of_edge rows.graph a b edge)
    (prepare (matrixCodec.encode rows)).value = some (.query (queryCodec.encode
      (code.grid.cells.map (fun word => (List.finRange n).map word),[q.budgetDen,q.toleranceNum,q.toleranceDen]))
      n data.dimension data.size) ∧
    BinaryNatural.decode q.budgetDen = (budget n code.grid.cells.length).den ∧
    BinaryNatural.decode q.toleranceNum = (tolerance n code.grid.cells.length positive).num ∧
    BinaryNatural.decode q.toleranceDen = (tolerance n code.grid.cells.length positive).den := by
  let n := rows.length
  let code := GraphCode.code rows.graph
  let data := (graphWords rows).value
  let q := (queryFields data.dimension data.size).value
  obtain ⟨wordList,dim,size⟩ := graphWords_value rows
  have many := GraphCode.multiple_of_edge rows.graph a b edge
  have mult : 2 ≤ data.rowBits.length := by rw [wordList,List.length_map]; exact many
  have dp : 0 < BinaryNatural.decode data.dimension := by rw [dim,BinaryNatural.decode_encode]; exact code.dim_positive many
  have numbers := queryFields_value data.dimension data.size dp
  simp only [tolerance] at numbers
  change _ ∧ _ at numbers
  have dimDecoded : BinaryNatural.decode data.dimension = n := by simp only [data,dim,BinaryNatural.decode_encode,n]
  have sizeDecoded : BinaryNatural.decode data.size = code.grid.cells.length := by simp only [data,size,BinaryNatural.decode_encode,code]
  rw [dimDecoded,sizeDecoded] at numbers
  refine ⟨?_,numbers⟩
  have parsed : matrixCodec.decode (matrixCodec.encode rows) = some rows := (matrixCodec.decode_iff _ _).mpr rfl
  change (matrixCodec.read _).complete = _ at parsed
  simp only [prepare,parsed]
  change some (prepareRows rows).value = _
  simp only [prepareRows]
  split
  · simp only [queryWriter_value,Counted.length_value, ← wordList]
  · rename_i _ excluded
    cases h : data.rowBits with
    | nil => simp [h] at mult
    | cons first tail => cases tail with
      | nil => simp [h] at mult
      | cons second remaining => exact False.elim (excluded first second remaining h)

/-- Kernel-checked correctness of the measured answer reader and decoder
at the stated oracle contract. The maximum clique witness is used only
in the theorem, so the reduction cannot call a clique search internally. -/
theorem finish_recovers (rows : Matrix) (a b : Fin rows.length) (edge : rows.graph.edge a b = true)
    (largest : rows.graph.LargestClique) (reply : ReplyWords) (rp : 0 < BinaryNatural.decode reply.den)
    (valid : let code := GraphCode.code rows.graph
      Answers code (budget rows.length code.grid.cells.length)
        (tolerance rows.length code.grid.cells.length (code.dim_positive (GraphCode.multiple_of_edge rows.graph a b edge)))
        (reply.ratio rp)) :
    let data := (graphWords rows).value
    (finish rows.length data.dimension data.size (replyCodec.encode (reply.pos,reply.neg,reply.den))).value =
      some (Writer.binaryDigits (BinaryNatural.encode largest.vertices.length)).value := by
  obtain ⟨_,dim,size⟩ := graphWords_value rows
  have recovered := recover_with_one_answer rows.graph largest a b edge (reply.ratio rp) valid
  have np := (GraphCode.code rows.graph).dim_positive (GraphCode.multiple_of_edge rows.graph a b edge)
  have aligns : BinaryNatural.decode (graphWords rows).value.dimension = rows.length := by rw [dim,BinaryNatural.decode_encode]
  have alignedSize : BinaryNatural.decode (graphWords rows).value.size = (GraphCode.code rows.graph).grid.cells.length := by
    rw [size,BinaryNatural.decode_encode]
  have decode_align (n N k K : Nat) (p : 0 < n) (q : 0 < k) (first : n = k) (second : N = K) :
      decode n N p (reply.ratio rp) = decode k K q (reply.ratio rp) := by cases first; cases second; rfl
  have finished := finish_value rows.length (graphWords rows).value.dimension (graphWords rows).value.size reply aligns
    (aligns.symm ▸ np) rp
  rw [decode_align _ _ _ _ _ np aligns alignedSize, recovered] at finished
  exact finished


/-- The tolerances are inverse polynomial in the actual graph stream
length. This compares their values, separate from the cost of writing
noncanonical binary fields. -/
theorem encoded_accuracy (rows : Matrix) (positive : 0 < rows.length) :
    let n := rows.length
    let N := (GraphCode.code rows.graph).grid.cells.length
    let bits := (matrixCodec.encode rows).length
    let base := 60+bits+(bits*bits+1)
    QProb.LE ⟨1,base^budgetDegree,Nat.pow_pos (by omega)⟩ (budget n N) ∧
      QProb.LE ⟨1,base^toleranceDegree,Nat.pow_pos (by omega)⟩ (tolerance n N positive) := by
  let n := rows.length
  let N := (GraphCode.code rows.graph).grid.cells.length
  let bits := (matrixCodec.encode rows).length
  have nFit : n ≤ bits := encodedMatrix_vertices rows
  have sizeFit : N ≤ n*n+1 := by
    change (GraphCode.words rows.graph).length ≤ _
    rw [GraphCode.words_direct,List.length_cons,List.length_map]
    exact Nat.add_le_add_right (GraphCode.edges_length_le rows.graph) 1
  have base : 60+n+N ≤ 60+bits+(bits*bits+1) :=
    Nat.add_le_add (Nat.add_le_add_left nFit 60)
      (Nat.le_trans sizeFit (Nat.add_le_add_right (Nat.mul_le_mul nFit nFit) 1))
  refine ⟨?_,?_⟩
  · change 1 * budgetDenominator n N ≤ 1 * (60+bits+(bits*bits+1))^budgetDegree
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_trans (budget_polynomial n N) (Nat.pow_le_pow_left base _)
  · refine QProb.le_trans ?_ (tolerance_inverse_polynomial n N positive (GraphCode.code rows.graph).positive)
    change 1 * (60+n+N)^toleranceDegree ≤ 1 * (60+bits+(bits*bits+1))^toleranceDegree
    exact Nat.mul_le_mul_left 1 (Nat.pow_le_pow_left base _)

/-- The measured operation bound for the full valid-input pipeline,
exclusive of the oracle's computation. `prepareRowsBound` has degree
at most four in the vertex count, and `finishBound` has degree at most
three in its field cap. The cap itself is quadratic in the vertex count
and linear in the oracle's serialized reply length. In particular a
polynomial-time approximation algorithm could supply the reply within
polynomial bit length. Arbitrary padding of an oracle answer is charged.

The cost model charges actual Boolean digit loops and structural list
operations. Lengths, loop indices and visit counters are bounded by the
same polynomials, so using binary counters and ordinary pointer names
instead of unit-cost counters adds only polynomial overhead. The
standard NP-hardness implication uses CLIQUE's classical NP-completeness
and is separate from the kernel-checked reduction and cost bounds. -/
theorem pipeline_visits (rows : Matrix) (answer : Bits) :
    let input := matrixCodec.encode rows
    let data := (graphWords rows).value
    let L := graphFieldCap rows.length+answer.length
    rows.length ≤ input.length ∧
      (prepare input).visits+(finish rows.length data.dimension data.size answer).visits ≤
        1+9*input.length+prepareRowsBound rows.length+2+finishBound L := by
  let n := rows.length
  let input := matrixCodec.encode rows
  let data := (graphWords rows).value
  let L := graphFieldCap n+answer.length
  have parsed : (matrixCodec.read input).complete = some rows := (matrixCodec.decode_iff _ _).mpr rfl
  have cost : (prepare input).visits = (matrixCodec.read input).visits+(prepareRows rows).visits+2 := by
    simp only [prepare,parsed]
  have cap : n ≤ L := by unfold L graphFieldCap; omega
  have room : graphFieldCap n ≤ L := Nat.le_add_right _ _
  have answerFits : answer.length ≤ L := Nat.le_add_left _ _
  obtain ⟨dimension,size,_,_⟩ := graphWords_caps rows
  have parsedCost := matrix_read_visits input
  have queryCost := prepareRows_visits rows
  have finished := finish_visits n data.dimension data.size answer L cap (Nat.le_trans dimension room)
    (Nat.le_trans size room) answerFits
  refine ⟨encodedMatrix_vertices rows,?_⟩
  change (prepare input).visits+(finish n data.dimension data.size answer).visits ≤
    1+9*input.length+prepareRowsBound n+2+finishBound L
  rw [cost]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add parsedCost queryCost) 2) finished

end Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery
