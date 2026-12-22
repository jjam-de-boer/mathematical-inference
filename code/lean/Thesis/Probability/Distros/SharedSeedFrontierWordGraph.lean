import Thesis.Probability.Distros.SharedSeedFrontierWordQuery
import Thesis.Probability.BitStreamWriter

/-!
# Constructing the frontier query from a graph bit stream

The input is a terminated list of terminated bit rows. The number of
rows gives the number of vertices. For `i < j`, entry `(i,j)` of the upper
triangle decides the undirected edge. Absent entries count as zero. The
diagonal and lower triangle are ignored, so ordinary square adjacency
matrices are a special case and every parsed input defines a simple graph.

The constructor visits the upper triangle, generates one bit row per
actual edge and writes the all-zero row. The output is a list of the
accepted words followed by the binary fields for the numerical query.
No code complement or local flip graph has to be enumerated.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery

open MotzkinStraus BitStream

abbrev Matrix := List Bits

def matrixCodec : Codec Matrix := Codec.sequence (Codec.sequence Codec.bit)

/-- Read one column without calculating the length of the row. A short
row stops the loop early. -/
private def column : Bits → Nat → Counted Bool
  | [], _ => ⟨false,1⟩
  | b::_, 0 => ⟨b,1⟩
  | _::rest, j+1 =>
    let next := column rest j
    ⟨next.value,next.visits+1⟩

private theorem column_visits (row : Bits) (j : Nat) : (column row j).visits ≤ j+1 := by
  induction row generalizing j with
  | nil => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons b rest ih => cases j with
    | zero => exact Nat.le_refl _
    | succ j => exact Nat.succ_le_succ (ih j)

private def upper (rows : Matrix) (a b : Fin rows.length) : Counted Bool :=
  let row := Counted.get rows a
  let cell := column row.value b.val
  ⟨cell.value,row.visits+cell.visits+2⟩

private theorem upper_visits (rows : Matrix) (a b : Fin rows.length) :
    (upper rows a b).visits ≤ 2*rows.length+2 := by
  have visits := column_visits (Counted.get rows a).value b.val
  have ai := a.isLt
  have bi := b.isLt
  simp only [upper,Counted.get_visits]
  omega

/-- The semantics of an encoded graph uses one entry for both orientations.
The input needs no promise of symmetry. -/
def Matrix.graph (rows : Matrix) : Graph (Fin rows.length) where
  edge a b := if a < b then (upper rows a b).value else if b < a then (upper rows b a).value else false
  loopless a := by simp
  symmetric a b := by
    by_cases first : a < b
    · have backwards : ¬ b < a := Nat.not_lt_of_ge (Nat.le_of_lt first)
      simp [first,backwards]
    · by_cases second : b < a <;> simp [first,second]

private def maybeEdge (rows : Matrix) (a b : Fin rows.length) : Counted (Option (Fin rows.length × Fin rows.length)) :=
  if a < b then
    let cell := upper rows a b
    ⟨if cell.value then some (a,b) else none,cell.visits+2⟩
  else ⟨none,2⟩

private theorem maybeEdge_visits (rows : Matrix) (a b : Fin rows.length) :
    (maybeEdge rows a b).visits ≤ 2*rows.length+4 := by
  have bound := upper_visits rows a b
  unfold maybeEdge
  split <;> simp only <;> omega

private theorem filterMap_select (test : A → Bool) (out : A → B) (items : List A) :
    items.filterMap (fun x => if test x then some (out x) else none) = (items.filter test).map out := by
  induction items with
  | nil => rfl
  | cons x rest ih => cases selected : test x <;> simp [selected,ih]

private def scanRow (rows : Matrix) (indices : List (Fin rows.length)) (a : Fin rows.length) :=
  Counted.filterMap (maybeEdge rows a) indices

private theorem scanRow_value (rows : Matrix) (indices : List (Fin rows.length)) (a : Fin rows.length) :
    (scanRow rows indices a).value =
      (indices.filter (fun b => decide (a < b) && rows.graph.edge a b)).map (fun b => (a,b)) := by
  rw [scanRow,Counted.filterMap_value,← filterMap_select]
  apply congrArg (fun f => indices.filterMap f)
  funext b
  by_cases order : a < b <;> simp [maybeEdge,Matrix.graph,order]

/-- Counted upper-triangle edge enumeration in the given index order. -/
def scanEdges (rows : Matrix) (indices : List (Fin rows.length)) :=
  Counted.flatMap (scanRow rows indices) indices

private theorem filter_pairs (rows : Matrix) (domain columns : List (Fin rows.length)) :
    (domain.flatMap fun a => (columns.filter (fun b => decide (a < b) && rows.graph.edge a b)).map (fun b => (a,b))) =
      (domain.flatMap fun a => columns.map (fun b => (a,b))).filter
        (fun p => decide (p.1 < p.2) && rows.graph.edge p.1 p.2) := by
  induction domain with
  | nil => rfl
  | cons a rest ih => simp only [List.flatMap_cons,List.filter_append,List.filter_map,Function.comp_def,ih]

/-- The measured scan returns the declared edge list. -/
theorem scanEdges_value (rows : Matrix) :
    (scanEdges rows (List.finRange rows.length)).value = GraphCode.edges rows.graph := by
  simp only [scanEdges,Counted.flatMap_value,scanRow_value,filter_pairs,GraphCode.edges]

/-- Visits include all inspected columns and copied edge list cells. -/
theorem scanEdges_visits (rows : Matrix) (indices : List (Fin rows.length)) (fits : indices.length = rows.length) :
    (scanEdges rows indices).visits ≤ 1 + rows.length*(rows.length*(2*rows.length+9)+4) := by
  have result := Counted.flatMap_visits (scanRow rows indices) indices (rows.length*(2*rows.length+9)+4)
  rw [fits] at result
  apply result
  intro a _
  have rowsCost := Counted.filterMap_visits (maybeEdge rows a) indices (2*rows.length+4)
    (fun b _ => maybeEdge_visits rows a b)
  have rowSize : (scanRow rows indices a).value.length ≤ indices.length := by
    rw [scanRow_value,List.length_map]
    exact List.length_filter_le _ _
  rw [fits] at rowsCost rowSize
  change (scanRow rows indices a).visits ≤ _ at rowsCost
  simp only [Nat.mul_add] at rowsCost ⊢
  omega

/-- Serializing a word just evaluates each coordinate once on the same
ordered list of indices used by the edge scan. -/
def wordBits (indices : List (Fin n)) (word : Word n) : Counted Bits :=
  Counted.map (fun i => ⟨word i,4⟩) indices

theorem wordBits_value (indices : List (Fin n)) (word : Word n) :
    (wordBits indices word).value = indices.map word := Counted.map_value _ _

theorem wordBits_visits (indices : List (Fin n)) (word : Word n) :
    (wordBits indices word).visits ≤ 1+indices.length*6 := Counted.map_visits _ _ 4 (fun _ _ => Nat.le_refl _)

/-- The cover has the code rows and the exact binary dimension and size.
The latter two are also available to the decoder and are not read from
an untrusted oracle answer. -/
structure GraphWords where
  rowBits : List Bits
  dimension : Bits
  size : Bits

def graphWords (rows : Matrix) : Counted GraphWords :=
  let dim := Counted.length rows
  let indices := Counted.finRange rows.length
  let edges := scanEdges rows indices.value
  let code := Counted.map (fun p => wordBits indices.value (GraphCode.pairWord p.1 p.2)) edges.value
  let zero := wordBits indices.value GraphCode.zeroWord
  let size := Counted.length edges.value
  let d := BinaryNatural.encodeCounted dim.value
  let N := BinaryNatural.encodeCounted (size.value+1)
  ⟨⟨zero.value::code.value,d.value,N.value⟩,dim.visits+dim.visits+indices.visits+edges.visits+code.visits+zero.visits+size.visits+
    d.visits+N.visits+10⟩

/-- The emitted list represents the very code used by the analytic
frontier theorem. In particular there are no duplicate code words. -/
theorem graphWords_value (rows : Matrix) :
    let out := (graphWords rows).value
    let code := GraphCode.code rows.graph
    out.rowBits = code.grid.cells.map (fun word => (List.finRange rows.length).map word) ∧
      out.dimension = BinaryNatural.encode rows.length ∧ out.size = BinaryNatural.encode code.grid.cells.length := by
  change (graphWords rows).value.rowBits = _ ∧ (graphWords rows).value.dimension = _ ∧ (graphWords rows).value.size = _
  have exactWords : (GraphCode.code rows.graph).grid.cells =
      GraphCode.zeroWord :: (GraphCode.edges rows.graph).map (fun p => GraphCode.pairWord p.1 p.2) :=
    GraphCode.words_direct _
  rw [exactWords]
  simp only [graphWords,Counted.finRange_value,scanEdges_value,Counted.map_value,wordBits_value,Counted.length_value,
    BinaryNatural.encodeCounted_value,List.map_cons,List.map_map,List.length_cons,List.length_map,Function.comp_def,and_self]


/-- The scan, word construction and binary encodings have a common
polynomial bound in the explicit vertex count. The two traversals of
the outer list for its length are both charged. -/
def graphBound (n : Nat) : Nat :=
  (n+1)+(n+1)+(4*n+1)+(1+n*(n*(2*n+9)+4))+(1+n*n*((1+n*6)+2))+
    (1+n*6)+(n*n+1)+(6*n+1)+(6*(n*n+1)+1)+10

theorem graphWords_visits (rows : Matrix) : (graphWords rows).visits ≤ graphBound rows.length := by
  let n := rows.length
  let indices := (Counted.finRange n).value
  let edges := (scanEdges rows indices).value
  have indicesLength : indices.length = n := by simp [indices]
  have exactEdges : edges = GraphCode.edges rows.graph := by
    change (scanEdges rows (Counted.finRange n).value).value = _
    rw [Counted.finRange_value,scanEdges_value]
  have edgeCap : edges.length ≤ n*n := exactEdges ▸ GraphCode.edges_length_le rows.graph
  have scan := scanEdges_visits rows indices indicesLength
  have map := Counted.map_visits (fun p : Fin n × Fin n => wordBits indices (GraphCode.pairWord p.1 p.2)) edges
    (1+n*6) (fun p _ => by simpa only [indicesLength] using wordBits_visits indices (GraphCode.pairWord p.1 p.2))
  have mapCap := Nat.le_trans map (Nat.add_le_add_left (Nat.mul_le_mul_right _ edgeCap) 1)
  have zero : (wordBits indices (GraphCode.zeroWord : Word n)).visits ≤ 1+n*6 := by
    simpa only [indicesLength] using wordBits_visits indices (GraphCode.zeroWord : Word n)
  have eDim := BinaryNatural.encode_length_le n
  have eSize := Nat.le_trans (BinaryNatural.encode_length_le (edges.length+1)) (Nat.add_le_add_right edgeCap 1)
  simp only [graphWords,Counted.length_visits,Counted.length_value,Counted.finRange_visits,BinaryNatural.encodeCounted_visits]
  change (n+1)+(n+1)+(4*n+1)+(scanEdges rows indices).visits+
    (Counted.map (fun p => wordBits indices (GraphCode.pairWord p.1 p.2)) edges).visits+
    (wordBits indices GraphCode.zeroWord).visits+(edges.length+1)+(6*(BinaryNatural.encode n).length+1)+
    (6*(BinaryNatural.encode (edges.length+1)).length+1)+10 ≤ graphBound n
  unfold graphBound
  change (scanEdges rows indices).visits ≤ 1+n*(n*(2*n+9)+4) at scan
  change (Counted.map (fun p => wordBits indices (GraphCode.pairWord p.1 p.2)) edges).visits ≤ 1+n*n*((1+n*6)+2) at mapCap
  omega

private theorem sequence_length_cap (field : A → Bits) (items : List A) (L : Nat)
    (bound : ∀ a ∈ items, (field a).length ≤ L) :
    (FiniteBinaryEncoding.sequence field items).length ≤ 1 + items.length*(1+L) := by
  induction items with
  | nil => simp [FiniteBinaryEncoding.sequence]
  | cons a rest ih =>
    have first := bound a List.mem_cons_self
    have after := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    simp only [FiniteBinaryEncoding.sequence,List.length_cons,List.length_append,Nat.add_mul,Nat.one_mul]
    omega

theorem binaryDigits_length (bits : Bits) : (Writer.binaryDigits bits).value.length = 1+2*bits.length := by
  rw [Writer.binaryDigits_value]
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    simp only [FiniteBinaryEncoding.sequence,List.length_cons,List.length_append,List.singleton,List.length_nil,ih,Nat.mul_succ]
    omega

/-- A nonempty dense input exposes at least one structural marker per
vertex. Its encoded length dominates the numerical vertex count. -/
theorem encodedMatrix_vertices (rows : Matrix) : rows.length ≤ (matrixCodec.encode rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    change rs.length+1 ≤ (true :: ((Codec.sequence Codec.bit).encode r ++ matrixCodec.encode rs)).length
    simp only [List.length_cons,List.length_append]
    omega

theorem matrix_read_visits (stream : Bits) : (matrixCodec.read stream).visits ≤ 1+9*stream.length := by
  have pay := Reader.sequence_pays _ _ _ (Reader.sequence_pays _ _ _ Reader.bit_pays)
  exact Reader.Pays.visits_le pay stream

/-- The query format contains a matrix of accepted bit strings and three
length-delimited binary natural fields. The budget numerator is always one.
High zero digits in the natural fields have their usual binary meaning. -/
def queryWriter (data : GraphWords) (numbers : QueryFields) : Writer.Write :=
  Writer.join (Writer.sequence Writer.binaryDigits data.rowBits)
    (Writer.sequence Writer.binaryDigits [numbers.budgetDen,numbers.toleranceNum,numbers.toleranceDen])

/-- Bound the complete literal query writer, including the three numeric fields. -/
theorem writer_visits (data : GraphWords) (fields : QueryFields) (n k L : Nat)
    (all : ∀ row ∈ data.rowBits, row.length ≤ n) (count : data.rowBits.length ≤ k)
    (num : fields.budgetDen.length+fields.toleranceNum.length+fields.toleranceDen.length ≤ L) :
    (queryWriter data fields).visits ≤ 3+k*(9*(1+2*n)+10)+1+3*(7*(1+2*L)+8)+2 := by
  have rows := Writer.sequence_visits Writer.binaryDigits data.rowBits (5*(1+2*n+1)+2*(1+2*n)+3)
    (fun row mem => by
      have cap := Nat.mul_le_mul_left 2 (all row mem)
      have visits := Writer.binaryDigits_linear row
      unfold Counted.Linear at visits
      rw [binaryDigits_length] at visits ⊢
      omega)
  have numbers := Writer.sequence_visits Writer.binaryDigits [fields.budgetDen,fields.toleranceNum,fields.toleranceDen]
    (7*(1+2*L)+8) (fun digits listed => by
      have small : digits.length ≤ L := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
        rcases listed with rfl | rfl | rfl <;> omega
      have cap := Nat.mul_le_mul_left 2 small
      have visits := Writer.binaryDigits_linear digits
      unfold Counted.Linear at visits
      rw [binaryDigits_length] at visits ⊢
      omega)
  have length := sequence_length_cap (fun row => (Writer.binaryDigits row).value) data.rowBits (1+2*n)
    (fun row mem => by rw [binaryDigits_length]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (all row mem)) 1)
  rw [queryWriter,Writer.join_visits,Writer.sequence_value]
  have combined : (Writer.sequence Writer.binaryDigits data.rowBits).visits +
      2*(FiniteBinaryEncoding.sequence (fun row => (Writer.binaryDigits row).value) data.rowBits).length ≤
      3 + data.rowBits.length*(9*(1+2*n)+10) := by
    have paid := Nat.add_le_add rows (Nat.mul_le_mul_left 2 length)
    refine Nat.le_trans paid ?_
    let k := data.rowBits.length
    let b := 1+2*n
    change 1+k*(5*(b+1)+2*b+3)+2*(1+k*(1+b)) ≤ 3+k*(9*b+10)
    have same : 5*(b+1)+2*b+3+2*(1+b) = 9*b+10 := by omega
    rw [← same, Nat.mul_add k (5*(b+1)+2*b+3)]
    have doubled : 2*(1+k*(1+b)) = 2+k*(2*(1+b)) := by
      calc
        _ = 2*1 + 2*(k*(1+b)) := Nat.mul_add _ _ _
        _ = _ := congrArg (fun x => 2+x) (Nat.mul_left_comm 2 k (1+b))
    rw [doubled]
    omega
  have capped := Nat.le_trans combined (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 3)
  simp only [List.length_cons,List.length_nil] at numbers
  omega


/-- The arithmetic width parameter dominates both serialized natural
inputs, since the accepted code has at most `n*n+1` words. -/
def graphFieldCap (n : Nat) : Nat := n*n+n+1

theorem graphWords_caps (rows : Matrix) :
    let n := rows.length
    let data := (graphWords rows).value
    data.dimension.length ≤ graphFieldCap n ∧ data.size.length ≤ graphFieldCap n ∧
      data.rowBits.length ≤ n*n+1 ∧ ∀ row ∈ data.rowBits, row.length ≤ n := by
  obtain ⟨encoded,dim,size⟩ := graphWords_value rows
  dsimp only
  let n := rows.length
  have cells : (GraphCode.code rows.graph).grid.cells.length ≤ n*n+1 := by
    change (GraphCode.words rows.graph).length ≤ _
    rw [GraphCode.words_direct,List.length_cons,List.length_map]
    exact Nat.add_le_add_right (GraphCode.edges_length_le rows.graph) 1
  have capN : n ≤ graphFieldCap n := by unfold graphFieldCap; omega
  have capSize : n*n+1 ≤ graphFieldCap n := by unfold graphFieldCap; omega
  refine ⟨dim ▸ Nat.le_trans (BinaryNatural.encode_length_le n) capN,
    size ▸ Nat.le_trans (BinaryNatural.encode_length_le _) (Nat.le_trans cells capSize), ?_, ?_⟩
  · rw [encoded,List.length_map]
    exact cells
  · intro row present
    rw [encoded] at present
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp present
    simp

/-- Either return the answer directly for a graph with no edges, or
serialize the sole query with its trusted decoder fields. The cheap
case also handles the empty graph, whose clique width is zero. -/
inductive Prepared where
  | direct (answer : Bits)
  | query (payload : Bits) (vertices : Nat) (dimension size : Bits)

private def edgelessWriter : Matrix → Writer.Write
  | [] => Writer.binaryDigits []
  | _::_ => Writer.binaryDigits [true]

private theorem edgelessWriter_visits (rows : Matrix) : (edgelessWriter rows).visits ≤ 8 := by
  cases rows
  · decide
  · change (Writer.binaryDigits [true]).visits ≤ 8
    decide

def prepareRows (rows : Matrix) : Counted Prepared :=
  let graph := graphWords rows
  let data := graph.value
  match data.rowBits with
  | _::_::_ =>
    let fields := queryFields data.dimension data.size
    let payload := queryWriter data fields.value
    let vertices := Counted.length rows
    ⟨.query payload.value vertices.value data.dimension data.size,
      graph.visits+fields.visits+payload.visits+vertices.visits+5⟩
  | _ =>
    let written := edgelessWriter rows
    ⟨.direct written.value,graph.visits+written.visits+5⟩

/-- Unsuccessful prefix decoding or trailing bits yield no request. The
reported charge includes all visits up to the point of rejection. -/
def prepare (stream : Bits) : Counted (Option Prepared) :=
  let parsed := matrixCodec.read stream
  match parsed.complete with
  | none => ⟨none,parsed.visits+2⟩
  | some rows =>
    let request := prepareRows rows
    ⟨some request.value,parsed.visits+request.visits+2⟩

/-- The query writer is included in this bound. Its number of rows is
quadratic and each emitted code word has exactly `n` bits. -/
def prepareRowsBound (n : Nat) : Nat :=
  graphBound n + queryArithmeticBound (graphFieldCap n) +
    (3+(n*n+1)*(9*(1+2*n)+10)+1+3*(7*(1+2*queryWidth (graphFieldCap n))+8)+2) +(n+1)+30

theorem prepareRows_visits (rows : Matrix) : (prepareRows rows).visits ≤ prepareRowsBound rows.length := by
  obtain ⟨dimension,size,count,each⟩ := graphWords_caps rows
  let graph := graphWords rows
  let data := graph.value
  let n := rows.length
  let L := graphFieldCap n
  have graphCost := graphWords_visits rows
  have fieldCost := queryFields_visits data.dimension data.size L dimension size
  have width := queryFields_width data.dimension data.size L dimension size
  have serialization := writer_visits data (queryFields data.dimension data.size).value n (n*n+1) (queryWidth L)
    each count width
  simp only [prepareRows]
  split
  · simp only [Counted.length_visits]
    change graph.visits+(queryFields data.dimension data.size).visits+
      (queryWriter data (queryFields data.dimension data.size).value).visits+(n+1)+5 ≤ prepareRowsBound n
    change graph.visits ≤ graphBound n at graphCost
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add graphCost fieldCost) serialization) (n+1)) (by decide : 5 ≤ 30))
      (Nat.le_refl (prepareRowsBound n))
  · have small := edgelessWriter_visits rows
    change graph.visits+(edgelessWriter rows).visits+5 ≤ prepareRowsBound n
    change graph.visits ≤ graphBound n at graphCost
    unfold prepareRowsBound
    omega

/-- The raw parser and the actual construction and writing of the query
are all charged. The structural vertex count is bounded by the original
stream length. The remaining term is the displayed polynomial in that
count, even for an input with repeated or missing bit entries. -/
theorem prepare_visits (stream : Bits) :
    ∃ n ≤ stream.length, (prepare stream).visits ≤ 1+9*stream.length+prepareRowsBound n+2 := by
  have parseCost := matrix_read_visits stream
  unfold prepare
  cases found : (matrixCodec.read stream).complete with
  | none =>
    refine ⟨0,Nat.zero_le _,?_⟩
    simp only [found]
    omega
  | some rows =>
    have encoded := (matrixCodec.decode_iff stream rows).mp found
    have small : rows.length ≤ stream.length := encoded ▸ encodedMatrix_vertices rows
    refine ⟨rows.length,small,?_⟩
    simp only [found]
    have construction := prepareRows_visits rows
    omega

private theorem edgelessWriter_eq (rows : Matrix) : edgelessWriter rows =
    Writer.binaryDigits (BinaryNatural.encode (if rows = [] then 0 else 1)) := by
  cases rows <;> simp [edgelessWriter]

/-- A graph with no active edge returns its width locally, including
width zero on the empty vertex set. This branch issues no oracle query. -/
theorem prepare_edgeless (rows : Matrix) (off : ∀ a b, rows.graph.edge a b = false)
    (largest : rows.graph.LargestClique) : (prepare (matrixCodec.encode rows)).value =
      some (.direct (Writer.binaryDigits (BinaryNatural.encode largest.vertices.length)).value) := by
  have noEdges : GraphCode.edges rows.graph = [] := by
    cases e : GraphCode.edges rows.graph with
    | nil => rfl
    | cons h t =>
      obtain ⟨a,b⟩ := h
      have there : (a,b) ∈ GraphCode.edges rows.graph := e ▸ List.mem_cons_self
      have impossible := ((GraphCode.mem_edges rows.graph a b).mp there).2
      rw [off] at impossible
      cases impossible
  have noPair (xs : List (Fin rows.length)) (valid : rows.graph.Clique xs) : xs.length ≤ 1 := by
    rcases xs with _ | ⟨a,rest⟩
    · exact Nat.zero_le _
    · rcases rest with _ | ⟨b,rest⟩
      · exact Nat.le_refl _
      · have active := (List.pairwise_cons.mp valid).1 b List.mem_cons_self
        rw [off] at active
        cases active
  have parsed : matrixCodec.decode (matrixCodec.encode rows) = some rows := (matrixCodec.decode_iff _ _).mpr rfl
  obtain ⟨emitted,_,_⟩ := graphWords_value rows
  have oneWord : (graphWords rows).value.rowBits = [(List.finRange rows.length).map GraphCode.zeroWord] := by
    have words : (GraphCode.code rows.graph).grid.cells = GraphCode.words rows.graph := rfl
    rw [emitted,words,GraphCode.words_direct,noEdges]
    rfl
  change (matrixCodec.read _).complete = _ at parsed
  simp only [prepare,parsed,prepareRows,oneWord]
  rw [edgelessWriter_eq]
  apply congrArg (fun width => some (Prepared.direct (Writer.binaryDigits (BinaryNatural.encode width)).value))
  by_cases eq : rows = []
  · rw [if_pos eq]
    cases h : largest.vertices with
    | nil => rfl
    | cons a rest =>
      have dim := congrArg List.length eq
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le a.isLt (Nat.le_of_eq dim)))
  · rw [if_neg eq]
    have inhabited : Fin rows.length := ⟨0,List.length_pos_iff.mpr eq⟩
    exact Nat.le_antisymm (largest.positive inhabited) (noPair _ largest.clique)

end Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery
