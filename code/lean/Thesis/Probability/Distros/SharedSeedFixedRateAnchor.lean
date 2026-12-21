import Thesis.Probability.Distros.SharedSeedFixedRateBlocks

/-!
# A positive parity anchor for the dominant label

The large seed label has substantial accepted mass. The graph cells
are individually capped and the long private fillers have negligible
combined mass, so the parity block must account for at least one quarter
of all proposals. Inside that block, positive parity bias is paid for
by the square of a single capped parity word.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProbRecord FiniteProduct MotzkinStraus

local instance anchorWordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

/-- Sum just the graph edge cells. Any nonedge proposal remains in the
original rejection budget. The set of edges is not assumed to be a
rectangular event or the support of an independent product. -/
def graphMass : QProb := QProb.listSum ((GraphCode.edges graph).map
  (fun e => weightedCell graph model z (edgeWord graph e)))

def fillerMass : QProb := QProb.listSum ((List.finRange (fillerCount graph)).map
  (fun j => weightedCell graph model z (fillerWord graph j)))

/-- The selected component's acceptance includes all three sectors,
and no duplicate cell. -/
theorem weightedAcceptance_split :
    QProb.Equiv (QProb.mul (model.seed.pmf z) ((model.component z).probVal (code graph).accept))
      (QProb.add (QProb.add (parityMass graph model z) (graphMass graph model z))
        (fillerMass graph model z)) := by
  let r := model.component z
  let weight := model.seed.pmf z
  let f := weightedCell graph model z
  have sliced := r.probVal_membership_equiv_listSum (words graph) (words_nodup graph)
  have out := QProb.mul_listSum weight ((words graph).map (fun w => r.probVal (singletonEvent w)))
  rw [List.map_map] at out
  have raw : QProb.Equiv (QProb.mul weight (r.probVal (code graph).accept))
      (QProb.listSum ((words graph).map f)) :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) sliced) out
  refine QProb.equiv_trans raw ?_
  unfold words
  simp only [List.map_append,List.map_map]
  exact QProb.equiv_trans (QProb.listSum_append _ _)
    (QProb.add_congr (QProb.listSum_append _ _) (QProb.equiv_refl _))

private theorem sum_const_scale (list : List A) (q : QProb) :
    QProb.Equiv (QProb.listSum (list.map (fun _ => q))) (QProb.scale list.length q) := by
  induction list with
  | nil => simp only [List.map_nil,List.length_nil,QProb.Equiv,QProb.listSum,QProb.zero,QProb.scale,Nat.zero_mul]
  | cons _ rest ih =>
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl q) ih) ?_
    refine QProb.equiv_trans (QProb.add_mk_same_den q.den q.den_pos q.num (rest.length*q.num)) ?_
    simp only [List.length_cons,QProb.Equiv,QProb.scale,Nat.succ_mul,Nat.add_comm]

/-- Every graph edge by itself is capped at one uniform cell. This rough
budget does not need the odds estimate and therefore does not assume
that the vertex zero event is already supported. -/
theorem graphMass_le_count (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) :
    QProb.LE (graphMass graph model z) (QProb.scale (edgeCount graph) (cellMass graph)) := by
  have each := QProb.listSum_map_mono (GraphCode.edges graph)
    (fun p => weightedCell graph model z (edgeWord graph p)) (fun _ => cellMass graph) (fun p seen =>
      weightedCell_le_cellMass graph model z fit exactRate listed _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem seen))))
  exact QProb.le_congr (QProb.equiv_refl _) (sum_const_scale _ _) each

private theorem scale_edgeCount_small :
    QProb.LE (QProb.scale (edgeCount graph) (cellMass graph)) ⟨1,100,by decide⟩ := by
  have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
  change 200*(edgeCount graph+5) ≤ 3*codeSize graph at radius
  change (edgeCount graph*2)*100 ≤ 1*(3*codeSize graph)
  omega

private theorem filler_tiny :
    QProb.LE ⟨2^5,(3*codeSize graph)^5,Nat.pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))⟩
      ⟨1,100,by decide⟩ := by
  have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
  have enough : 10 ≤ 3*codeSize graph := by
    change 200*(edgeCount graph+5) ≤ 3*codeSize graph at radius
    omega
  change 2^5*100 ≤ 1*(3*codeSize graph)^5
  rw [Nat.one_mul]
  exact Nat.le_trans (by decide : 2^5*100 ≤ 10^5) (Nat.pow_le_pow_left enough _)

private theorem add_cancel_right {a b k : QProb} (order : QProb.LE (QProb.add a k) (QProb.add b k)) :
    QProb.LE a b := by
  apply (SignedRatio.toSignedRatio_le_iff _ _).mp
  apply (SignedRatio.add_le_add_right_iff _ _ k.toSignedRatio).mp
  simpa only [QProb.toSignedRatio_add] using (SignedRatio.toSignedRatio_le_iff _ _).mpr order

/-- The dominant label places at least a quarter of all proposals in
the accepted parity block. Graph edges and fillers each have a separate
budget of one hundredth here. -/
theorem parityMass_quarter (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) :
    QProb.LE ⟨1,4,by decide⟩ (parityMass graph model z) := by
  let quarter : QProb := ⟨1,4,by decide⟩
  let threeTenths : QProb := ⟨3,10,by decide⟩
  let small : QProb := ⟨1,100,by decide⟩
  let m := parityMass graph model z
  let f := fillerMass graph model z
  let g := graphMass graph model z
  have mass := weightedAcceptance_large graph model z exactRate listed large
  have enough : QProb.LE quarter threeTenths := by decide
  have capF : QProb.LE f small :=
    QProb.le_trans (weightedFiller_le graph model z fit exactRate listed (QProb.le_trans enough mass)) (filler_tiny graph)
  have capG : QProb.LE g small :=
    QProb.le_trans (graphMass_le_count graph model z fit exactRate listed) (scale_edgeCount_small graph)
  have actual := QProb.le_congr (QProb.equiv_refl _) (weightedAcceptance_split graph model z) mass
  have upper := QProb.add_le_add (QProb.add_le_add (QProb.le_refl m) capG) capF
  have add := QProb.le_congr (QProb.equiv_refl _) (QProb.add_assoc _ _ _) (QProb.le_trans actual upper)
  have lower : QProb.LE (QProb.add quarter (QProb.add small small)) threeTenths := by decide
  exact add_cancel_right (QProb.le_trans lower add)

/-- The non-parity factor is at least the mass that survives the
parity test. In particular it is supported for a competitive label. -/
theorem parityMass_le_prefactor :
    QProb.LE (parityMass graph model z) (anchorPrefactor graph model z) := by
  let k := anchorPrefactor graph model z
  let r := (parityKernel graph model).component z
  have monotone := QProb.mul_le_mul (QProb.le_refl k) (r.probVal_le_one (fun w => !Parity.odd w))
  exact QProb.le_congr (QProb.equiv_symm (parityMass_factor graph model z)) (QProb.mul_one k) monotone

private theorem scale_mul (factor : Nat) (a b : QProb) :
    QProb.Equiv (QProb.scale factor (QProb.mul a b)) (QProb.mul a (QProb.scale factor b)) := by
  simp only [QProb.Equiv,QProb.scale,QProb.mul]
  ac_rfl

private theorem even_le_half_from_odd [DecidableEq S] (p : Protocol S d) (y : S)
    (mode : Parity.odd (p.modalWord y) = true) :
    QProb.LE (QProb.scale 2 ((p.component y).probVal (fun w => !Parity.odd w))) QProb.one := by
  let r := p.component y
  let even := eventMass r.atoms (fun w => !Parity.odd w)
  let odd := eventMass r.atoms Parity.odd
  have count := Parity.parity_mode_count p y
  simp only [mode,if_true] at count
  change even ≤ odd at count
  have both := (eventMass_add_complement r.atoms Parity.odd).trans r.total_mass
  change odd+even = r.den at both
  change (2*even)*1 ≤ 1*r.den
  omega

private theorem even_le_modal_square [DecidableEq S] (p : Protocol S d) (y : S) :
    let r := p.component y
    let a := r.probVal (fun w => !Parity.odd w)
    let b := r.probVal (singletonEvent (p.modalWord y))
    QProb.LE (QProb.scale 2 a) (QProb.add QProb.one (QProb.mul b b)) := by
  let r := p.component y
  let d := r.den
  let e := eventMass r.atoms (fun w => !Parity.odd w)
  let o := eventMass r.atoms Parity.odd
  let m := eventMass r.atoms (singletonEvent (p.modalWord y))
  have h := Parity.parity_mode_count_squared p y
  change d*e ≤ d*o+m*m at h
  have partition := (eventMass_add_complement r.atoms Parity.odd).trans r.total_mass
  change o+e = d at partition
  have rewrite : d*o+d*e=d*d := by rw [← Nat.mul_add,partition]
  have estimate : d*(2*e) ≤ d*d+m*m := by
    rw [Nat.two_mul,Nat.mul_add]
    omega
  change (2*e)*(1*(d*d)) ≤ (1*(d*d)+(m*m)*1)*d
  simp only [Nat.one_mul,Nat.mul_one]
  rw [← Nat.mul_assoc,Nat.mul_comm (2*e) d]
  exact Nat.mul_le_mul_right d estimate

/-- The anchor mass is at most `(K+4λ²)/2`. When the raw parity mode
is odd, the even sector is at most half the parity product. When it
is even, its accepted singleton has total mass at most `λ`. Squared
parity bias and the lower bound on `K` then give the same conclusion
without assuming a fair coordinate. -/
theorem anchorPrefactor_controls_parity (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) :
    QProb.LE (QProb.scale 2 (parityMass graph model z))
      (QProb.add (anchorPrefactor graph model z) (QProb.scale 4 (QProb.mul (cellMass graph) (cellMass graph)))) := by
  let quarter : QProb := ⟨1,4,by decide⟩
  let capMass := cellMass graph
  let k := anchorPrefactor graph model z
  let p := parityKernel graph model
  let mode := p.modalWord z
  let r := p.component z
  let single := r.probVal (singletonEvent mode)
  let even := r.probVal (fun w => !Parity.odd w)
  have kPos := QProb.le_trans (parityMass_quarter graph model z fit exactRate listed large)
    (parityMass_le_prefactor graph model z)
  have twice : QProb.Equiv (QProb.scale 2 (parityMass graph model z)) (QProb.mul k (QProb.scale 2 even)) :=
    QProb.equiv_trans (QProb.scale_congr 2 (parityMass_factor graph model z)) (scale_mul 2 k even)
  cases modeOdd : Parity.odd mode
  · have inParity := (Parity.mem_cells mode).mpr modeOdd
    have inCode : parityWord graph mode ∈ words graph := List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem inParity))
    have cap := QProb.le_congr (weighted_parity_cell graph model z mode) (QProb.equiv_refl _)
      (weightedCell_le_cellMass graph model z fit exactRate listed _ inCode)
    have small : QProb.LE single (QProb.scale 4 capMass) := by
      have bounded := QProb.le_trans (QProb.mul_le_mul kPos (QProb.le_refl single)) cap
      change (1*single.num)*capMass.den ≤ capMass.num*(4*single.den) at bounded
      change single.num*capMass.den ≤ (4*capMass.num)*single.den
      rw [← Nat.mul_assoc capMass.num 4 single.den,Nat.mul_comm capMass.num 4,Nat.mul_assoc] at bounded
      simpa only [Nat.one_mul] using bounded
    have paid := QProb.mul_le_mul cap small
    have regroup : QProb.Equiv (QProb.mul (QProb.mul k single) single)
        (QProb.mul k (QProb.mul single single)) := QProb.mul_assoc _ _ _
    have exchange : QProb.Equiv (QProb.mul capMass (QProb.scale 4 capMass))
        (QProb.scale 4 (QProb.mul capMass capMass)) := QProb.equiv_symm (scale_mul 4 capMass capMass)
    have square := QProb.le_congr regroup exchange paid
    have bounded := QProb.mul_le_mul (QProb.le_refl k) (even_le_modal_square p z)
    refine QProb.le_trans (QProb.le_congr (QProb.equiv_symm twice) (QProb.mul_add_distrib _ _ _) bounded) ?_
    exact QProb.add_le_add (QProb.le_congr (QProb.equiv_symm (QProb.mul_one k)) (QProb.equiv_refl _) (QProb.le_refl k)) square
  · have h := even_le_half_from_odd p z modeOdd
    have cap := QProb.le_congr (QProb.equiv_symm twice) (QProb.mul_one k)
      (QProb.mul_le_mul (QProb.le_refl k) h)
    exact QProb.le_trans cap (QProb.le_add_left _ _)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
