import Thesis.Probability.Distros.SharedSeedFixedRateRepair
import Thesis.Probability.Distros.SharedSeedParityFair
import Thesis.Probability.FiniteRecordConsistencyBounds

/-!
# An exact baseline witness for one-third rejection

The main product draws only the parity block fairly. Vertex and filler
coordinates are zero. The terminal zero chance calibrates the mass of
each accepted parity word to the uniform cap. Deterministic labels then
supply the graph and filler words with exactly that same mass. None of
these deterministic labels adds rejection.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProbRecord FiniteProduct MotzkinStraus

local instance baselineWordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n))

/-- The selected baseline seed, of mass `1/3+M*λ`. -/
def anchorWeight : QProb := ⟨2*codeSize graph-1,3*codeSize graph,Nat.mul_pos (by decide) (Nat.succ_pos _)⟩

theorem anchorWeight_pos : 0 < (anchorWeight graph).num := by
  change 0 < 2*(2*anchorCount graph+1)-1
  omega

/-- The baseline gate keeps a proposal with this probability before
the parity test. The omitted gate outcomes remain rejected proposals. -/
def baselineGate : QProb :=
  ⟨4*anchorCount graph,4*anchorCount graph+1,Nat.succ_pos _⟩

private abbrev Row := { p : QProb // QProb.LE p QProb.one }

private def biasRows : Fin (dimension graph) → Row :=
  Fin.addCases (Fin.addCases (Fin.addCases (fun _ => ⟨Parity.half,by decide⟩)
    (fun _ : Fin n => ⟨QProb.zero,QProb.zero_le _⟩))
    (fun _ : Fin (fillerWidth graph+fillerWidth graph) => ⟨QProb.zero,QProb.zero_le _⟩))
    (fun _ : Fin 1 => ⟨otherMass (baselineGate graph), otherMass_bounded _⟩)

def baselineBias (i : Fin (dimension graph)) : QProb := (biasRows graph i).val

theorem baselineBias_bounded (i : Fin (dimension graph)) : QProb.LE (baselineBias graph i) QProb.one :=
  (biasRows graph i).property

private def unitGrid : EntropyGrid Unit := ⟨[()],by decide⟩

private def bare : Protocol Unit (dimension graph) where
  seed := unitGrid.uniform (by decide)
  grid := unitGrid
  support := unitGrid.uniform_support (by decide)
  chance _ := baselineBias graph
  bounded _ := baselineBias_bounded graph

private theorem unitMass : (bare graph).seed.pmf () = QProb.one :=
  unitGrid.uniform_pmf (by decide) () (by decide)

private abbrev R := Code.productProposal (baselineBias graph) (baselineBias_bounded graph)

private theorem component_eq {α : Type u} [DecidableEq α] (p q : Protocol α k) (s : α)
    (same : ∀ i, p.chance s i = q.chance s i) : p.component s = q.component s := by
  unfold Protocol.component
  apply congrArg (record k (fun _ => Bool))
  funext i
  simp only [same]

private theorem uniformSingleton (w : Word k) :
    QProb.Equiv (((Parity.fair k).component ()).probVal (singletonEvent w))
      ⟨1,2^k,Nat.pow_pos (by decide)⟩ := by
  let row := fun (i : Fin k) => (bitLaw Parity.half (by decide)).pmf (w i)
  have read (i : Fin k) : QProb.Equiv (row i) Parity.half := by
    cases t : w i
    · simp only [row,t]
      exact bitLaw_pmf_false _ (by decide)
    · simp only [row,t]
      exact bitLaw_pmf_true _ (by decide)
  have repeatHalf (k : Nat) :
      QProb.Equiv (qProduct k (fun _ => Parity.half)) ⟨1,2^k,Nat.pow_pos (by decide)⟩ := by
    induction k with
    | zero => decide
    | succ k ih =>
      refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl Parity.half) ih) ?_
      simp only [QProb.Equiv,QProb.mul,Parity.half,Nat.mul_one,Nat.one_mul,Nat.pow_succ,Nat.mul_comm 2]
  exact QProb.equiv_trans ((Parity.fair k).component_word () w)
    (QProb.equiv_trans (qProduct_congr k read) (repeatHalf k))

private theorem zeroSingleton (p : Protocol Unit k) (full : ∀ i, p.chance () i = QProb.zero) :
    QProb.Equiv ((p.component ()).probVal (singletonEvent GraphCode.zeroWord)) QProb.one := by
  refine QProb.equiv_trans (p.component_word () GraphCode.zeroWord) ?_
  refine QProb.equiv_trans (qProduct_congr k (fun i => ?_)) (qProduct_one k)
  change QProb.Equiv ((bitLaw (p.chance () i) (p.bounded () i)).pmf false) QProb.one
  refine QProb.equiv_trans (bitLaw_pmf_false _ (p.bounded () i)) ?_
  rw [full]
  decide

private theorem gateSingleton :
    QProb.Equiv (((gateKernel graph (bare graph)).component ()).probVal (singletonEvent GraphCode.zeroWord))
      (baselineGate graph) := by
  let p := gateKernel graph (bare graph)
  refine QProb.equiv_trans (p.component_word () GraphCode.zeroWord) ?_
  have oneCoord := QProb.mul_one ((bitLaw (p.chance () 0) (p.bounded () 0)).pmf false)
  refine QProb.equiv_trans oneCoord ?_
  refine QProb.equiv_trans (bitLaw_pmf_false _ (p.bounded () 0)) ?_
  have gate : p.chance () 0 = otherMass (baselineGate graph) := by
    simp only [p,gateKernel,project,bare,baselineBias,biasRows,Fin.addCases_right]
  rw [gate,otherMass_involutive]
  · exact QProb.equiv_refl _
  · change (4*anchorCount graph)*1 ≤ 1*(4*anchorCount graph+1)
    omega

private theorem parityCell (u : Word (parityFree graph+1)) :
    QProb.Equiv (QProb.mul (anchorWeight graph) ((R graph).probVal (singletonEvent (parityWord graph u))))
      (cellMass graph) := by
  let p := bare graph
  let v := vertexKernel graph p
  let f := fillerKernel graph p
  let g := gateKernel graph p
  let a := anchorWeight graph
  have v0 (i : Fin n) : v.chance () i = QProb.zero := by
    simp only [v,vertexKernel,project,vertexIndex,p,bare,baselineBias,biasRows,Fin.addCases_left,Fin.addCases_right]
  have f0 (i : Fin (fillerWidth graph+fillerWidth graph)) : f.chance () i = QProb.zero := by
    simp only [f,fillerKernel,project,p,bare,baselineBias,biasRows,Fin.addCases_left,Fin.addCases_right]
  have U := component_eq (parityKernel graph p) (Parity.fair (parityFree graph+1)) () (fun i => by
    simp only [parityKernel,project,parityIndex,p,bare,baselineBias,biasRows,Fin.addCases_left,Parity.fair])
  have halfCell : QProb.Equiv (((parityKernel graph p).component ()).probVal (singletonEvent u))
      ⟨1,2*anchorCount graph,Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩ := by
    rw [U]
    have same : 2^(parityFree graph+1) = 2*anchorCount graph := by
      rw [Nat.pow_succ,Nat.mul_comm 2]
      rfl
    have read := uniformSingleton u
    exact QProb.equiv_trans read (by change 1*(2*anchorCount graph) = 1*2^(parityFree graph+1); rw [same])
  have pre := weighted_cell_blocks graph p () u GraphCode.zeroWord GraphCode.zeroWord GraphCode.zeroWord
  have normalized : QProb.Equiv (weightedCell graph p () (parityWord graph u))
      ((R graph).probVal (singletonEvent (parityWord graph u))) := by
    change QProb.Equiv (QProb.mul ((bare graph).seed.pmf ()) _) _
    rw [unitMass]
    exact QProb.one_mul _
  have split := QProb.equiv_trans (QProb.equiv_symm normalized) pre
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) split) ?_
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_congr
    (QProb.mul_congr (QProb.mul_congr (QProb.mul_congr (QProb.equiv_refl _) halfCell)
      (zeroSingleton v v0)) (zeroSingleton f f0)) (gateSingleton graph))) ?_
  have w := unitMass graph
  change (QProb.mul a (QProb.mul (QProb.mul (QProb.mul (QProb.mul ((bare graph).seed.pmf ()) _) QProb.one)
    QProb.one) (baselineGate graph))).Equiv (cellMass graph)
  rw [w]
  let M := anchorCount graph
  have norm : 2*codeSize graph-1 = 4*M+1 := by
    change 2*(2*M+1)-1 = 4*M+1
    omega
  simp only [a,anchorWeight,baselineGate,cellMass,QProb.Equiv,QProb.mul,QProb.one,Nat.one_mul,Nat.mul_one,norm]
  change ((4*M+1)*(4*M))*(3*codeSize graph) = 2*((3*codeSize graph)*((2*M)*(4*M+1)))
  have factor : 4*M = 2*(2*M) := by omega
  rw [factor]
  ac_rfl

private theorem forbiddenCoordinate (w : Word (dimension graph)) (i : Fin (dimension graph))
    (trueAt : w i = true) (deterministic : baselineBias graph i = QProb.zero) :
    QProb.Equiv ((R graph).probVal (singletonEvent w)) QProb.zero := by
  let r := R graph
  let atOne : Event (Word (dimension graph)) := fun v => singletonEvent true (v i)
  have dominates := r.probVal_mono (singletonEvent w) atOne (fun v yes => by
    have same : v = w := of_decide_eq_true yes
    simp only [atOne,same,trueAt,singletonEvent,decide_true])
  have marginal := record_coordinate_probVal (dimension graph) Bool
    (fun j => QProb.bernoulliRecord (baselineBias graph j) (baselineBias_bounded graph j)) i
    (singletonEvent true)
  have zero := QProb.equiv_trans marginal (bitLaw_pmf_true _ (baselineBias_bounded graph i))
  rw [deterministic] at zero
  exact Nat.le_antisymm (QProb.le_congr (QProb.equiv_refl _) zero dominates) (QProb.zero_le _)

private theorem edgeCell_zero (e : Fin n × Fin n) :
    QProb.Equiv ((R graph).probVal (singletonEvent (edgeWord graph e))) QProb.zero := by
  apply forbiddenCoordinate graph _ (vertexIndex graph e.1)
  · simp only [edgeWord,vertexIndex,join_left,join_right,GraphCode.pairWord,true_or,decide_true]
  · simp only [baselineBias,biasRows,vertexIndex,Fin.addCases_left,Fin.addCases_right]

private theorem fillerCell_zero (j : Fin (fillerCount graph)) :
    QProb.Equiv ((R graph).probVal (singletonEvent (fillerWord graph j))) QProb.zero := by
  apply forbiddenCoordinate graph _ (fillerIndex graph j)
  · exact fillerWord_at_self graph j
  · simp only [baselineBias,biasRows,fillerIndex,Fin.addCases_left,Fin.addCases_right]

private theorem mul_zero (a : QProb) : QProb.Equiv (QProb.mul a QProb.zero) QProb.zero := by
  simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]

private theorem sum_const_scale (list : List A) (q : QProb) :
    QProb.Equiv (QProb.listSum (list.map (fun _ => q))) (QProb.scale list.length q) := by
  have raw := QProb.listSum_mk_same_den q.den q.den_pos (list.map (fun _ => q.num))
  rw [List.map_map,List.map_const',List.sum_replicate_nat] at raw
  exact raw

private theorem cells_fit (w : Word (dimension graph)) (seen : w ∈ words graph) :
    QProb.LE (QProb.mul (anchorWeight graph) ((R graph).probVal (singletonEvent w))) (cellMass graph) := by
  simp only [words,List.mem_append,List.mem_map] at seen
  rcases seen with (⟨u,_,rfl⟩ | ⟨e,_,rfl⟩) | ⟨j,_,rfl⟩
  · exact Nat.le_of_eq (parityCell graph u)
  · exact QProb.le_congr (QProb.equiv_symm (QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl _) (edgeCell_zero graph e)) (mul_zero _)))
        (QProb.equiv_refl _) (QProb.zero_le _)
  · exact QProb.le_congr (QProb.equiv_symm (QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl _) (fillerCell_zero graph j)) (mul_zero _)))
        (QProb.equiv_refl _) (QProb.zero_le _)

private theorem baseline_weighted_acceptance :
    QProb.Equiv (QProb.mul (anchorWeight graph) ((R graph).probVal (code graph).accept))
      (QProb.scale (anchorCount graph) (cellMass graph)) := by
  let q := anchorWeight graph
  let f := fun w => QProb.mul q ((R graph).probVal (singletonEvent w))
  let a := (Parity.code (parityFree graph)).grid.cells
  let e := GraphCode.edges graph
  let j := List.finRange (fillerCount graph)
  have all := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl q)
    ((R graph).probVal_membership_equiv_listSum (words graph) (words_nodup graph)))
    (QProb.mul_listSum q ((words graph).map (fun w => (R graph).probVal (singletonEvent w))))
  simp only [words,List.map_map,List.map_append,Function.comp_def] at all
  refine QProb.equiv_trans all ?_
  refine QProb.equiv_trans (QProb.listSum_append _ _) ?_
  refine QProb.equiv_trans (QProb.add_congr (QProb.listSum_append _ _) (QProb.equiv_refl _)) ?_
  have anchors := qprob_listSum_map_congr_on_mem a (fun u => f (parityWord graph u))
    (fun _ => cellMass graph) (fun u _ => parityCell graph u)
  have count := sum_const_scale a (cellMass graph)
  rw [Parity.code_size] at count
  change QProb.Equiv _ (QProb.scale (anchorCount graph) (cellMass graph)) at count
  have graphs := qprob_listSum_map_congr_on_mem e (fun s => f (edgeWord graph s)) (fun _ => QProb.zero)
    (fun s _ => QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (edgeCell_zero graph s)) (mul_zero _))
  have fillers := qprob_listSum_map_congr_on_mem j (fun s => f (fillerWord graph s)) (fun _ => QProb.zero)
    (fun s _ => QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (fillerCell_zero graph s)) (mul_zero _))
  have empty (l : Nat) : QProb.Equiv (QProb.scale l QProb.zero) QProb.zero := by
    simp only [QProb.Equiv,QProb.scale,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  have graphZero := QProb.equiv_trans graphs (QProb.equiv_trans (sum_const_scale _ _) (empty _))
  have fillerZero := QProb.equiv_trans fillers (QProb.equiv_trans (sum_const_scale _ _) (empty _))
  refine QProb.equiv_trans (QProb.add_congr (QProb.add_congr (QProb.equiv_trans anchors count) graphZero) fillerZero) ?_
  exact QProb.equiv_trans (QProb.add_congr (QProb.add_zero _) (QProb.equiv_refl _)) (QProb.add_zero _)

private theorem baseline_weighted_rejection :
    QProb.Equiv (QProb.mul (anchorWeight graph) ((R graph).probVal (complement (code graph).accept)))
      ⟨1,3,by decide⟩ := by
  let W := anchorWeight graph
  let mass := QProb.scale (anchorCount graph) (cellMass graph)
  let r := (R graph).probVal (complement (code graph).accept)
  let b : QProb := ⟨1,3,by decide⟩
  have both := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_add_distrib W _ _))
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl W)
      ((⟨R graph⟩ : Distro _).probVal_complement_balance (code graph).accept)) (QProb.mul_one _))
  have left := QProb.equiv_trans
    (QProb.add_congr (QProb.equiv_symm (baseline_weighted_acceptance graph)) (QProb.equiv_refl _)) both
  have right : QProb.Equiv (QProb.add mass b) W := by
    let N := codeSize graph
    let M := anchorCount graph
    change ((M*2)*3+1*(3*N))*(3*N) = (2*N-1)*((3*N)*3)
    have h : (M*2)*3+1*(3*N) = (2*N-1)*3 := by
      change M*2*3+1*(3*(2*M+1)) = (2*(2*M+1)-1)*3
      omega
    rw [h]
    ac_rfl
  exact QProb.add_cancel_left (QProb.equiv_trans left (QProb.equiv_symm right))

/-- The all-zero word is the product's designated accepted label. -/
def baselineCenter : Word (dimension graph) := parityWord graph GraphCode.zeroWord

theorem baselineCenter_in : baselineCenter graph ∈ (code graph).grid.cells :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
    ((Parity.mem_cells GraphCode.zeroWord).mpr (odd_zero _))))

/-- Exact rational sampler with one anchor product and a deterministic
fill for every missing accepted mass. -/
def baselineWitness : Protocol (Word (dimension graph)) (dimension graph) :=
  (code graph).correctedProduct (baselineCenter graph) (baselineBias graph)
    (baselineBias_bounded graph) (baselineCenter_in graph)

theorem baselineWitness_certified :
    RepairCertified (code graph) (baselineCenter graph) (baselineBias graph)
      (baselineBias_bounded graph) (anchorWeight graph) (cellMass graph) (baselineWitness graph) := by
  apply corrected_at_fixed_rate _ _ _ _ _ _ _ (anchorWeight_pos graph)
    (by change 0 < 2; decide) (cells_fit graph) (parityCell graph GraphCode.zeroWord)
  · change ((code graph).grid.cells.length*2)*3 = 2*(3*codeSize graph)
    rw [code_size]
    ac_rfl
  · exact baseline_weighted_rejection graph

/-- Sum one distinguished exact-log term over a distinct grid. -/
theorem selected_term_sum {A : Type u} [DecidableEq A] (xs : List A) (center : A)
    (distinct : xs.Nodup) (seen : center ∈ xs) (term : ExactLog) :
    ExactLog.Equiv (ExactLog.listSum (xs.map (fun x => if x = center then term else ExactLog.zero))) term := by
  induction xs with
  | nil => cases seen
  | cons h t ih =>
    have nodup := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp seen with here | later
    · subst h
      have empty (xs : List A) (absent : center ∉ xs) :
          ExactLog.listSum (xs.map (fun x => if x = center then term else ExactLog.zero)) = ExactLog.zero := by
        induction xs with
        | nil => rfl
        | cons h t ih =>
          have different : h ≠ center := fun eq => absent (eq ▸ List.mem_cons_self)
          simp only [List.map_cons,if_neg different,ExactLog.listSum,
            ih (fun yes => absent (List.mem_cons_of_mem _ yes)),ExactLog.zero_add]
      simp only [List.map_cons,ExactLog.listSum,empty t nodup.1,ExactLog.add_zero]
      exact ExactLog.equiv_refl _
    · have diff : h ≠ center := fun equal => nodup.1 (equal ▸ later)
      simp only [List.map_cons,if_neg diff,ExactLog.listSum,ExactLog.zero_add]
      exact ih nodup.2 later

private theorem scaleEntropy_const_sum (xs : List A) (q : QProb) (score : ExactLog) :
    ExactLog.Equiv (ExactLog.listSum (xs.map (fun _ => ExactLog.scaleRatio q score)))
      (ExactLog.scaleRatio (QProb.scale xs.length q) score) := by
  have all := ExactLog.listSum_scaleRatio_weights (xs.map (fun _ => q)) score
  rw [List.map_map] at all
  exact ExactLog.equiv_trans all (ExactLog.scaleRatio_weight_congr (sum_const_scale _ _) score)

set_option maxHeartbeats 600000 in
/-- The displayed anchor expression is the cost of the verified
baseline sampler. It charges the selected component unconditionally
and every deterministic cell correction with its full seed weight. -/
theorem baselineWitness_cost :
    ExactLog.Equiv (baselineWitness graph).cost (anchorEntropy graph) := by
  let model := baselineWitness graph
  let cap := cellMass graph
  let a := anchorWeight graph
  let center := baselineCenter graph
  let P := (Parity.code (parityFree graph)).grid.cells.map (parityWord graph)
  let E := (GraphCode.edges graph).map (edgeWord graph)
  let J := (List.finRange (fillerCount graph)).map (fillerWord graph)
  let f := fun w => entropyTerm (model.seed.pmf w)
  let logCap := ExactLog.log (⟨3*codeSize graph,2,cap.den_pos,by decide⟩ : PositiveRatio)
  let c := baselineWitness_certified graph
  have pSeen : center ∈ P := List.mem_map_of_mem ((Parity.mem_cells GraphCode.zeroWord).mpr (odd_zero _))
  have distinct := words_nodup graph
  change ((P++E)++J).Nodup at distinct
  have pDistinct := (List.nodup_append.mp (List.nodup_append.mp distinct).1).1
  have matchParity : ExactLog.Equiv (ExactLog.listSum (P.map f)) (entropyTerm a) := by
    refine ExactLog.equiv_trans (ExactLog.listSum_map_congr P f
      (fun w => if w = center then entropyTerm a else ExactLog.zero) (fun w listed => ?_))
      (selected_term_sum P center pDistinct pSeen (entropyTerm a))
    change ExactLog.Equiv (f w) (if w = center then entropyTerm a else ExactLog.zero)
    by_cases same : w = center
    · subst w
      rw [if_pos rfl]
      exact entropyTerm_congr c.mass
    · rw [if_neg same]
      have one := c.residual w (List.mem_append_left _ (List.mem_append_left _ listed)) same
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp listed
      have vanish : QProb.Equiv (model.seed.pmf (parityWord graph u)) QProb.zero := by
        apply QProb.add_cancel_right (common := cap)
        exact QProb.equiv_trans (QProb.equiv_trans
          (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm (parityCell graph u))) one)
          (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)))
      exact ExactLog.equiv_trans (entropyTerm_congr vanish) (ExactLog.equiv_refl _)
  have readCell (w : Word (dimension graph)) (seen : w ∈ words graph) (apart : w ≠ center)
      (zero : QProb.Equiv ((R graph).probVal (singletonEvent w)) QProb.zero) :
      ExactLog.Equiv (f w) (ExactLog.scaleRatio cap logCap) := by
    have right := c.residual w seen apart
    have remove := QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl (model.seed.pmf w))
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl a) zero) (mul_zero a))) (QProb.add_zero _)
    have pmf := QProb.equiv_trans (QProb.equiv_symm remove) right
    refine ExactLog.equiv_trans (entropyTerm_congr pmf) ?_
    exact ExactLog.equiv_refl _
  have matchGraph : ExactLog.Equiv (ExactLog.listSum (E.map f))
      (ExactLog.scaleRatio (QProb.scale E.length cap) logCap) := by
    refine ExactLog.equiv_trans (ExactLog.listSum_map_congr E f _ (fun w listed => ?_))
      (scaleEntropy_const_sum E cap logCap)
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp listed
    refine readCell _ (List.mem_append_left _ (List.mem_append_right _ listed)) ?_ (edgeCell_zero graph e)
    intro same
    have read := congrFun same (vertexIndex graph e.1)
    simp only [edgeWord,center,baselineCenter,parityWord,vertexIndex,join_left,join_right,GraphCode.zeroWord,
      GraphCode.pairWord,true_or,decide_true] at read
    cases read
  have matchFiller : ExactLog.Equiv (ExactLog.listSum (J.map f))
      (ExactLog.scaleRatio (QProb.scale J.length cap) logCap) := by
    refine ExactLog.equiv_trans (ExactLog.listSum_map_congr J f _ (fun w listed => ?_))
      (scaleEntropy_const_sum J cap logCap)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp listed
    refine readCell _ (List.mem_append_right _ listed) ?_ (fillerCell_zero graph j)
    intro same
    have read := congrFun same (fillerIndex graph j)
    rw [fillerWord_at_self] at read
    simp only [center,baselineCenter,parityWord,fillerIndex,join_left,join_right,GraphCode.zeroWord] at read
    cases read
  have remainder : QProb.Equiv (QProb.add (QProb.scale E.length cap) (QProb.scale J.length cap))
      ⟨3*codeSize graph-(2*codeSize graph-1),3*codeSize graph,cap.den_pos⟩ := by
    have count : E.length+J.length = anchorCount graph+1 := by
      have le := anchorCount_ge_edges graph
      simp only [E,J,List.length_map,List.length_finRange,fillerCount]
      change edgeCount graph+(anchorCount graph+1-edgeCount graph) = _
      omega
    refine QProb.equiv_trans (QProb.add_mk_same_den cap.den cap.den_pos (E.length*cap.num) (J.length*cap.num)) ?_
    change (E.length*2+J.length*2)*(3*codeSize graph) =
      (3*codeSize graph-(2*codeSize graph-1))*(3*codeSize graph)
    rw [← Nat.add_mul,count]
    change (anchorCount graph+1)*2*(3*(2*anchorCount graph+1)) =
      (3*(2*anchorCount graph+1)-(2*(2*anchorCount graph+1)-1))*(3*(2*anchorCount graph+1))
    have eq (m : Nat) : (m+1)*2 = 3*(2*m+1)-(2*(2*m+1)-1) := by omega
    rw [eq]
  change ExactLog.Equiv (ExactLog.listSum (((P++E)++J).map f)) (anchorEntropy graph)
  rw [List.map_append,List.map_append,ExactLog.listSum_append,ExactLog.listSum_append,ExactLog.add_assoc]
  refine ExactLog.equiv_trans (ExactLog.add_congr matchParity (ExactLog.add_congr matchGraph matchFiller)) ?_
  refine ExactLog.add_congr (ExactLog.equiv_refl _) ?_
  exact ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight _ _ _))
    (ExactLog.scaleRatio_weight_congr remainder logCap)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
