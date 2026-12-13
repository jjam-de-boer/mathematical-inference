import Thesis.Probability.Distros.SharedSeedParity

/-!
# Independent fair proposals on the even-parity code

Each proposal word starts with the same unit weight. Parity accepts exactly
half of them, so the resulting law is uniform on the even code. The
sampler uses one constant seed label at every dimension and rate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Parity

open FiniteProbRecord FiniteProduct

private instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The probability one half in its literal two-ticket presentation. -/
def half : QProb := ⟨1,2,by decide⟩

private def singletonGrid : EntropyGrid Unit := ⟨[()],by decide⟩

/-- A constant seed and independent fair local bits. -/
def fair (n : Nat) : Protocol Unit n where
  seed := singletonGrid.uniform (by decide)
  grid := singletonGrid
  support := singletonGrid.uniform_support (by decide)
  chance := fun _ _ => half
  bounded := fun _ _ => by decide

/-- The literal component law is the uniform binary-grid law. This uses
the product construction's actual atoms and denominator. -/
theorem fair_component_uniform (n : Nat) :
    let grid := ExchangeableCountEntropy.binaryGrid n
    let live := List.length_pos_of_mem (ExchangeableCountEntropy.binaryGrid_complete n (fun _ => false))
    (fair n).component () = (grid.uniform live).record := by
  let row : Fin n → FiniteProbRecord Bool := fun _ => QProb.bernoulliRecord half (by decide)
  have unit : ∀ i, (row i).atoms = ([false,true] : List Bool).map (fun b => (b,1)) := fun _ => rfl
  have atoms := record_atoms_eq_unit n (fun _ => Bool) row (fun _ => [false,true]) unit
  have den := record_den_eq_length n (fun _ => Bool) row (fun _ => [false,true]) unit
  have eqRecord (left right : FiniteProbRecord (Word n)) (ha : left.atoms = right.atoms)
      (hd : left.den = right.den) : left = right := by
    cases left; cases right; cases ha; cases hd; rfl
  exact eqRecord _ _ atoms den

/-- There is only one possible seed, so integrating out that seed leaves
its literal component law for all events. -/
theorem fair_proposal (n : Nat) (event : Event (Word n)) :
    QProb.Equiv ((fair n).proposal.probVal event) (((fair n).component ()).probVal event) := by
  have expanded := (fair n).proposal_event event
  have unitMass : (fair n).seed.pmf () = QProb.one := by
    change ((singletonGrid.uniform (by decide)).pmf ()) = _
    exact singletonGrid.uniform_pmf (by decide) () (by decide)
  simp only [fair,singletonGrid,List.map_cons,List.map_nil,QProb.listSum] at expanded
  exact QProb.equiv_trans expanded (QProb.equiv_trans (QProb.add_zero _) (by
    change QProb.Equiv (QProb.mul ((fair n).seed.pmf ()) _) _
    rw [unitMass]
    exact QProb.one_mul _))

theorem fair_cost (n : Nat) : ExactLog.Equiv (fair n).cost ExactLog.zero := by
  change ExactLog.Equiv ((singletonGrid.uniform (by decide)).entropy singletonGrid (singletonGrid.uniform_support (by decide))) _
  decide

private theorem fair_den (n : Nat) : ((fair n).component ()).den = 2^n := by
  change denominator n (fun _ => Bool) (fun _ => QProb.bernoulliRecord half (by decide)) = _
  induction n with
  | zero => rfl
  | succ n ih => rw [denominator,ih,Nat.pow_succ,Nat.mul_comm]; rfl

private theorem fair_component_singleton (word : Word n) :
    ((fair n).component ()).probVal (singletonEvent word) = ⟨1,2^n,Nat.pow_pos (by decide)⟩ := by
  have live := List.length_pos_of_mem (ExchangeableCountEntropy.binaryGrid_complete n word)
  have h := (ExchangeableCountEntropy.binaryGrid n).uniform_pmf live word (ExchangeableCountEntropy.binaryGrid_complete n word)
  change ((ExchangeableCountEntropy.binaryGrid n).uniform live).record.probVal (singletonEvent word) = _ at h
  rw [← fair_component_uniform n] at h
  have eq (p q : QProb) (first : p.num = q.num) (second : p.den = q.den) : p = q := by
    cases p; cases q; cases first; cases second; rfl
  have singletonNum : (((fair n).component ()).probVal (singletonEvent word)).num = 1 := congrArg QProb.num h
  exact eq _ _ singletonNum (fair_den n)

/-- In a nonempty fair product, any one fair coordinate kills the signed
parity product. The two sectors therefore each have probability one half. -/
theorem fair_acceptance (n : Nat) : QProb.Equiv ((fair (n+1)).proposal.probVal (code n).accept) half := by
  refine QProb.equiv_trans (fair_proposal _ _) ?_
  let r := (fair (n+1)).component ()
  have signed := component_counts (fair (n+1)) ()
  have signedZero : iProduct (n+1) (fun i => ((fair (n+1)).chance () i).den - (2 : Int)*((fair (n+1)).chance () i).num) = 0 :=
    iProduct_eq_zero _ _ (Fin.last n) (by change (2 : Int)-2*1 = 0; decide)
  rw [signedZero] at signed
  have partition := (eventMass_add_complement r.atoms odd).trans r.total_mass
  rw [show (code n).accept = (fun w => !odd w) from funext code_accept]
  change eventMass r.atoms (fun w => !odd w)*2 = 1*r.den
  change (eventMass r.atoms (fun w => !odd w) : Int)-(eventMass r.atoms odd : Int) = 0 at signed
  omega

/-- Every strictly positive rate at most one half has an exact
zero-cost parity sampler. It uses no random seed beyond a point mass. -/
theorem fair_fit (n : Nat) (a : QProb) (within : QProb.LE a half) : (code n).Feasible (fair (n+1)) a := by
  let r := fair (n+1)
  have supported : r.proposal.EventPositive (code n).accept := (QProb.equiv_num_pos_iff (fair_acceptance n)).mpr Nat.zero_lt_one
  refine ⟨supported,QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (fair_acceptance n)) within,?_⟩
  apply ((code n).conditionOn_uniform r supported).mp
  intro word _
  have cell := QProb.equiv_trans (fair_proposal _ (singletonEvent word))
    (by rw [fair_component_singleton]; exact QProb.equiv_refl _)
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) cell) ?_
  apply QProb.equiv_trans _ (QProb.equiv_symm (fair_acceptance n))
  simp only [code_size,QProb.Equiv,QProb.mul,QProb.ofNat,half,Nat.one_mul,Nat.mul_one,Nat.pow_succ]

end Thesis.Probability.Distros.SharedSeedAcceptance.Parity
