import Thesis.Probability.Distros.SharedSeedFixedRatePrepare

/-!
# Correctness of the encoded one-query CLIQUE reduction

The source stream names the graph and its desired clique size. Easy
inputs write a decision directly. Every nontrivial valid input writes
one query and retains the checked signed comparison value. On the way
back, the parser accepts all positive-denominator representations of a
valid oracle answer, and the proved signed comparison writes the
original CLIQUE decision.

The proof consults a maximum clique only in the semantics of the
already proved converse. Neither preparation nor finishing calls a
clique search. The external source hardness fact is the classical
NP-completeness of CLIQUE with explicit adjacency-matrix input.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open MotzkinStraus BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

private theorem checkOrder_false (a b : Bits) (le : BinaryNatural.decode a ≤ BinaryNatural.decode b) :
    ((order a b).value == .gt) = false := by
  rw [order_value]
  cases h : compare (BinaryNatural.decode a) (BinaryNatural.decode b) with
  | lt => rfl
  | eq => rfl
  | gt => exact False.elim (Nat.not_lt_of_ge le (Nat.compare_eq_gt.mp h))

private theorem checkOrder_true (a b : Bits) (gt : BinaryNatural.decode b < BinaryNatural.decode a) :
    ((order a b).value == .gt) = true := by
  rw [order_value,Nat.compare_eq_gt.mpr gt]
  rfl

private theorem prepareParsed (rows : Matrix) (k : Bits) :
    (cliqueInput.read (cliqueInput.encode (rows,k))).complete = some (rows,k) :=
  (cliqueInput.decode_iff _ _).mpr rfl

private theorem aboveImpossible {n : Nat} (graph : Graph (Fin n)) (k : Nat) (past : n < k) :
    ¬ HasClique graph k := by
  intro existsClique
  obtain ⟨xs,cl,large⟩ := existsClique
  let all := List.finRange n
  let listed := all.filter (fun v => decide (v ∈ xs))
  have permutation : xs.Perm listed :=
    ConstructivePermutation.perm_of_nodup_mem_iff _ _ (graph.clique_nodup cl)
      ((finRange_nodup n).filter _) (fun v => by
        simp only [listed,all,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and])
  have cap : listed.length ≤ n := by
    have length := List.length_filter_le (fun v => decide (v ∈ xs)) all
    change listed.length ≤ all.length at length
    exact Nat.le_trans length (by simp only [all,List.length_finRange]; exact Nat.le_refl _)
  rw [← permutation.length_eq] at cap
  omega

private theorem easyClique {n : Nat} (graph : Graph (Fin n)) (k : Nat) (fits : k ≤ n) (small : k ≤ 1) :
    HasClique graph k := by
  cases k with
  | zero => exact ⟨[],by simp [Graph.Clique],Nat.zero_le _⟩
  | succ k =>
    have zero : k = 0 := by omega
    subst k
    exact ⟨[⟨0,by omega⟩],by simp [Graph.Clique],Nat.le_refl _⟩

/-- An oversized threshold is a negative instance, including when its
encoded magnitude is arbitrarily large. -/
theorem prepareFixed_oversize (rows : Matrix) (k : Bits) (past : rows.length < BinaryNatural.decode k) :
    (prepareFixed (cliqueInput.encode (rows,k))).value = some (.immediate [false]) ∧
      ¬ HasClique rows.graph (BinaryNatural.decode k) := by
  refine ⟨?_,aboveImpossible _ _ past⟩
  simp only [prepareFixed,prepareParsed,Counted.length_value,BinaryNatural.encodeCounted_value]
  have greater := checkOrder_true k (BinaryNatural.encode rows.length)
    (by simpa only [BinaryNatural.decode_encode] using past)
  simp only [greater,if_true]

/-- At threshold zero, or at threshold one on a nonempty graph, write
the positive answer with no oracle access. -/
theorem prepareFixed_small (rows : Matrix) (k : Bits) (fits : BinaryNatural.decode k ≤ rows.length)
    (small : BinaryNatural.decode k ≤ 1) :
    (prepareFixed (cliqueInput.encode (rows,k))).value = some (.immediate [true]) ∧
      HasClique rows.graph (BinaryNatural.decode k) := by
  refine ⟨?_,easyClique _ _ fits small⟩
  have within := checkOrder_false k (BinaryNatural.encode rows.length)
    (by simpa only [BinaryNatural.decode_encode] using fits)
  have short := checkOrder_false k [true] small
  simp only [prepareFixed,prepareParsed,Counted.length_value,BinaryNatural.encodeCounted_value,
    within,short,if_false,Bool.false_eq_true,bne]
  rfl

set_option maxHeartbeats 850000 in
private theorem fixedReduction_comparison (rows : Matrix) (kBits : Bits)
    (many : 2 ≤ BinaryNatural.decode kBits) (kn : BinaryNatural.decode kBits ≤ rows.length) :
    let k := BinaryNatural.decode kBits
    let graph := rows.graph
    let error := fixedTolerance graph (by omega)
    ∃ payload : Bits, ∃ cut : ReplyWords, ∃ den : Bits, ∃ comparison : SignedRatio,
      (prepareFixed (cliqueInput.encode (rows,kBits))).value = some (.ask payload cut) ∧
      queryCodec.decode payload =
        some ((code graph).grid.cells.map rowOf,[[true,true],[true],den]) ∧
      BinaryNatural.decode den = error.den ∧
      MidpointRounded graph k many kn comparison ∧
      ∀ (answer : ReplyWords) (ap : 0 < BinaryNatural.decode answer.den),
        (finishFixed cut (replyCodec.encode (answer.pos,answer.neg,answer.den))).value =
          some [decodeFixedDecision comparison (answer.ratio ap)] := by
  intro k graph error
  let fields := (cutFields (BinaryNatural.encode rows.length) (BinaryNatural.encode (anchorCount graph)) kBits).value
  let j := cutDepth graph (by omega)
  let c := (roundAt (thresholdArgument graph) (thresholdWeight graph k many) (2^j)
    (Nat.pow_pos (by decide))).value
  let payload := queryCodec.encode ((code graph).grid.cells.map rowOf,[[true,true],[true],fields.toleranceDen])
  refine ⟨payload,(encodeCut c).value,fields.toleranceDen,c,?_,(queryCodec.decode_iff _ _).mpr rfl,?_,
    roundAt_certified graph k many kn,?_⟩
  · have within := checkOrder_false kBits (BinaryNatural.encode rows.length)
      (by simpa only [BinaryNatural.decode_encode] using kn)
    have long := checkOrder_true kBits [true] (by change 1 < BinaryNatural.decode kBits; omega)
    simp only [prepareFixed,prepareParsed,Counted.length_value,BinaryNatural.encodeCounted_value,
      within,long,if_false,Bool.false_eq_true,bne,Bool.not_true]
    exact prepareQuery_value rows k many kn kBits rfl
  · exact (cutFields_value graph k many kn kBits rfl).1
  · intro answer ap
    let cp : 0 < BinaryNatural.decode (encodeCut c).value.den := (encodeCut_den c) ▸ c.den_pos
    have result := finishFixed_value (encodeCut c).value answer cp ap
    rw [encodeCut_value] at result
    exact result

set_option maxHeartbeats 850000 in
/-- The nontrivial branch sends precisely the explicit grid, budget
and tolerance. Every valid serialized reply to that query is answered
correctly even if its saving is approached only by a sequence of laws. -/
theorem fixedReduction_correct (rows : Matrix) (kBits : Bits)
    (many : 2 ≤ BinaryNatural.decode kBits) (kn : BinaryNatural.decode kBits ≤ rows.length) :
    let k := BinaryNatural.decode kBits
    let graph := rows.graph
    let error := fixedTolerance graph (by omega)
    ∃ payload : Bits, ∃ cut : ReplyWords, ∃ den : Bits,
      (prepareFixed (cliqueInput.encode (rows,kBits))).value = some (.ask payload cut) ∧
      queryCodec.decode payload =
        some ((code graph).grid.cells.map rowOf,[[true,true],[true],den]) ∧
      BinaryNatural.decode den = error.den ∧
      ∀ (answer : ReplyWords) (ap : 0 < BinaryNatural.decode answer.den),
        FrontierPrecision.Answers (code graph) fixedRejection error (answer.ratio ap) →
        ∃ b : Bool, (finishFixed cut (replyCodec.encode (answer.pos,answer.neg,answer.den))).value = some [b] ∧
          (b = true ↔ HasClique graph k) := by
  intro k graph error
  obtain ⟨payload,cut,den,comparison,prepared,written,tolerance,rounded,finished⟩ :=
    fixedReduction_comparison rows kBits many kn
  refine ⟨payload,cut,den,prepared,written,tolerance,fun answer ap valid => ⟨_,finished answer ap,?_⟩⟩
  exact decodeFixedDecision_correct graph k many kn comparison (answer.ratio ap) rounded valid

/-- The same encoded query decides CLIQUE given any rational reply
within the specified additive error of the all-seed supremum. The
supremum is used only in the proof, and its leastness covers the
case where no finite seed law attains it. -/
theorem fixedReduction_correct_allSeeds (rows : Matrix) (kBits : Bits)
    (many : 2 ≤ BinaryNatural.decode kBits) (kn : BinaryNatural.decode kBits ≤ rows.length) :
    let k := BinaryNatural.decode kBits
    let graph := rows.graph
    let error := fixedTolerance graph (by omega)
    ∃ payload : Bits, ∃ cut : ReplyWords, ∃ den : Bits,
      (prepareFixed (cliqueInput.encode (rows,kBits))).value = some (.ask payload cut) ∧
      queryCodec.decode payload =
        some ((code graph).grid.cells.map rowOf,[[true,true],[true],den]) ∧
      BinaryNatural.decode den = error.den ∧
      ∀ (answer : ReplyWords) (ap : 0 < BinaryNatural.decode answer.den),
        AllSeedAnswer (code graph) rate error (answer.ratio ap) →
        ∃ b : Bool, (finishFixed cut (replyCodec.encode (answer.pos,answer.neg,answer.den))).value = some [b] ∧
          (b = true ↔ HasClique graph k) := by
  intro k graph error
  obtain ⟨payload,cut,den,comparison,prepared,written,tolerance,rounded,finished⟩ :=
    fixedReduction_comparison rows kBits many kn
  refine ⟨payload,cut,den,prepared,written,tolerance,fun answer ap valid => ⟨_,finished answer ap,?_⟩⟩
  exact decodeFixedDecision_correct_allSeeds graph k many kn comparison (answer.ratio ap) rounded valid

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
