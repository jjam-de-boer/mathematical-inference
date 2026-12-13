import Thesis.Probability.Distros.SharedSeedParity
import Thesis.Probability.Distros.SharedSeedInterventions
import Thesis.Probability.Distros.EntropyFibreConditioning
import Thesis.Probability.Distros.SharedSeedParityCoupling
import Thesis.Causality.SharedSeedNativeSwitch

/-!
# Growing parity switch laws

On `k+2` output bits, a setting changes which first-bit half is spread
uniformly across `2^k` acceptable words. The opposite half places all
its mass on a declared word. Both settings leave the first bit fair.
The following definitions retain the actual finite rational record.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.GrowingParity

open FiniteProbRecord FiniteProduct Thesis.Causality.SharedSeedSwitch

private instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The first coordinate chooses a parity half. The final coordinate is
filled by the parity of that bit and the `k` free interior coordinates. -/
def halfWord (s : Bool) (interior : Word k) : Word (k+2) := Parity.complete (fun i : Fin (k+1) => Fin.cases s interior i)

@[simp] theorem halfWord_first (s : Bool) (interior : Word k) : halfWord s interior 0 = s := by
  change Parity.complete (fun i : Fin (k+1) => Fin.cases s interior i) (0 : Fin (k+1)).castSucc = _
  rw [Parity.complete,extend_castSucc]
  rfl

@[simp] theorem halfWord_middle (s : Bool) (interior : Word k) (i : Fin k) :
    halfWord s interior i.succ.castSucc = interior i := by
  simp only [halfWord,Parity.complete,extend_castSucc,Fin.cases_succ]

@[simp] theorem halfWord_even (s : Bool) (interior : Word k) : Parity.odd (halfWord s interior) = false := by
  unfold halfWord
  apply Parity.odd_complete

private theorem halfWord_injective (s : Bool) : Function.Injective (halfWord (k := k) s) := by
  intro a b equal
  funext i
  simpa only [halfWord_middle] using congrFun equal i.succ.castSucc

/-- Enumerate one whole half of the accepted parity sector. -/
def halfCells (k : Nat) (s : Bool) : List (Word (k+2)) :=
  (ExchangeableCountEntropy.binaryGrid k).cells.map (halfWord s)

def size (k : Nat) : Nat := (ExchangeableCountEntropy.binaryGrid k).cells.length

private theorem size_pos (k : Nat) : 0 < size k :=
  List.length_pos_of_mem (ExchangeableCountEntropy.binaryGrid_complete k (fun _ => false))

theorem size_eq (k : Nat) : size k = 2^k := by
  have h := Parity.code_size k
  change ((ExchangeableCountEntropy.binaryGrid k).cells.map Parity.complete).length = _ at h
  simpa only [List.length_map] using h

private theorem halfCells_distinct (k : Nat) (s : Bool) : (halfCells k s).Nodup :=
  ConstructivePermutation.nodup_map_of_injective_on _ _ (fun _ _ _ _ equal => halfWord_injective s equal)
    (ExchangeableCountEntropy.binaryGrid k).distinct

private theorem halfCells_length (k : Nat) (s : Bool) : (halfCells k s).length = size k := List.length_map _

private theorem halfCells_first (s : Bool) (w : Word (k+2)) (listed : w ∈ halfCells k s) : w 0 = s := by
  obtain ⟨initial,_,rfl⟩ := List.mem_map.mp listed
  exact halfWord_first s initial

/-- The mass in the opposite half is concentrated at this declared word. -/
def fixedWord (k : Nat) (s : Bool) : Word (k+2) := halfWord s (fun _ => false)

def target (k : Nat) (s : Bool) : Distro (Word (k+2)) :=
  ⟨⟨(fixedWord k (!s),size k) :: (halfCells k s).map (fun word => (word,1)),2*size k,
    Nat.mul_pos (by decide) (size_pos k),by
      simp only [totalMass,totalMass_unit,halfCells_length,Nat.two_mul]⟩⟩

private def half : QProb := ⟨1,2,by decide⟩

private theorem eventMass_listed (atoms : List (A × Nat)) (left right : Event A)
    (same : ∀ atom ∈ atoms, left atom.1 = right atom.1) : eventMass atoms left = eventMass atoms right := by
  induction atoms with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨value,weight⟩ := a
    simp only [eventMass,same (value,weight) List.mem_cons_self,ih (fun atom h => same atom (List.mem_cons_of_mem _ h))]

/-- The broad half always has total mass one half. -/
theorem target_half (k : Nat) (s : Bool) : QProb.Equiv ((target k s).record.probVal (fun w => decide (w 0 = s))) half := by
  have off : decide (fixedWord k (!s) 0 = s) = false := by cases s <;> simp [fixedWord]
  have all := eventMass_listed ((halfCells k s).map (fun w => (w,1))) (fun w => decide (w 0 = s)) topEvent
    (fun atom listed => by
      obtain ⟨base,member,rfl⟩ := List.mem_map.mp listed
      exact decide_eq_true (halfCells_first _ _ member))
  change eventMass ((fixedWord k (!s),size k) :: _) (fun w => decide (w 0 = s))*2 = 1*(2*size k)
  simp only [eventMass,off,Bool.false_eq_true,if_false,all,eventMass_top,totalMass_unit,halfCells_length,Nat.one_mul,Nat.mul_comm]

/-- Every singleton in the broad half has mass at most `1/(2*2^k)`.
The explicit high-weight atom lies in the opposite half. -/
theorem target_cell_cap (k : Nat) (s : Bool) (w : Word (k+2)) (broad : w 0 = s) :
    QProb.LE ((target k s).pmf w) ⟨1,2*size k,Nat.mul_pos (by decide) (size_pos k)⟩ := by
  have off : fixedWord k (!s) ≠ w := by
    intro eq
    have first := congrFun eq 0
    change halfWord (!s) (fun _ : Fin k => false) 0 = w 0 at first
    rw [halfWord_first,broad] at first
    cases s <;> cases first
  refine QProb.le_of_same_den (p := (target k s).pmf w) (q := ⟨1,2*size k,_⟩) rfl ?_
  change eventMass ((fixedWord k (!s),size k) :: _) (singletonEvent w) ≤ 1
  have filter : (singletonEvent w) (fixedWord k (!s)) = false := decide_eq_false off
  simp only [eventMass,filter,Bool.false_eq_true,if_false]
  by_cases listed : w ∈ halfCells k s
  · rw [eventMass_unit_singleton _ (halfCells_distinct k s) w listed]
    exact Nat.le_refl _
  · have empty := eventMass_listed ((halfCells k s).map (fun word => (word,1))) (singletonEvent w) bottomEvent
      (fun atom seen => by
        obtain ⟨b,inside,rfl⟩ := List.mem_map.mp seen
        exact decide_eq_false (fun h => listed (h ▸ inside)))
    rw [empty,show bottomEvent = (fun _ : Word (k+2) => false) from rfl,eventMass_false]
    exact Nat.zero_le _

/-- Both targets are supported on even words, including at the
concentrated word in the opposite half. -/
theorem target_even (k : Nat) (s : Bool) : QProb.Equiv ((target k s).record.probVal Parity.odd) QProb.zero := by
  refine QProb.equiv_trans ((target k s).probVal_congr_positive _ _ ?_) (target k s).record.probVal_false
  intro atom listed _
  change atom ∈ (fixedWord k (!s),size k) :: (halfCells k s).map (fun word => (word,1)) at listed
  rcases List.mem_cons.mp listed with rfl | inTail
  · exact halfWord_even _ _
  · obtain ⟨w,inHalf,rfl⟩ := List.mem_map.mp inTail
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp inHalf
    exact halfWord_even _ _


private def indexWord (k : Nat) (i : Fin (size k)) : Word k :=
  (ExchangeableCountEntropy.binaryGrid k).cells.getD i.val (fun _ => false)

private def finGrid (r : Nat) : EntropyGrid (Fin r) := ⟨List.finRange r,finRange_nodup r⟩

private def responsiveSeed (k : Nat) : Distro (Fin (size k+1)) :=
  ⟨⟨(0,size k) :: ((List.finRange (size k)).map Fin.succ).map (fun i => (i,1)),2*size k,
    Nat.mul_pos (by decide) (size_pos k),by
      simp only [totalMass,List.length_finRange,totalMass_unit,Nat.two_mul,List.length_map]⟩⟩

private def responsiveRead (k : Nat) (s : Bool) : Fin (size k+1) → Word (k+2) :=
  Fin.cases (fixedWord k (!s)) (fun i => halfWord s (indexWord k i))

private def bitMass (b : Bool) : QProb := if b then QProb.one else QProb.zero

/-- A seed of one half-weight label and `2^k` equiprobable tail labels
realizes both experiments with the same seed entropy. Each local equation
may read the hard switch. -/
def responsive (k : Nat) : Model (Fin (size k+1)) (k+2) where
  seed := responsiveSeed k
  grid := finGrid (size k+1)
  support := fun atom _ _ => List.mem_finRange atom.1
  canRead := fun _ => true
  row z i s := bitMass (responsiveRead k s z i)
  bounded := by intro z i s; cases responsiveRead k s z i <;> decide

/-- The responsive seed readout is exactly the declared target record,
including the concentrated label and every unit-weight tail cell. -/
theorem responsive_seed_law (k : Nat) (s : Bool) :
    ((responsive k).seed.map (responsiveRead k s)).SameLaw (target k s) := by
  have atoms : ((responsiveSeed k).record.map (responsiveRead k s)).atoms = (target k s).record.atoms := by
    change List.map (fun p => (responsiveRead k s p.1,p.2)) ((0,size k) :: ((List.finRange (size k)).map Fin.succ).map (fun i => (i,1))) = _
    simp only [List.map_cons,List.map_map,Function.comp_def,responsiveRead,Fin.cases_zero,Fin.cases_succ,target,halfCells]
    congr 1
    exact finRange_getD_map (ExchangeableCountEntropy.binaryGrid k).cells (fun _ => false)
      (fun w => (halfWord s w,1))
  intro event
  change QProb.Equiv (((responsiveSeed k).record.map (responsiveRead k s)).probVal event) ((target k s).record.probVal event)
  simp only [QProb.Equiv,FiniteProbRecord.probVal,atoms]
  rfl

/-- Realization under actual native interventions uses the original
fixed equations and the shared seed, with only the switch node set. -/
theorem responsive_native_law (k : Nat) (s : Bool) :
    (⟨nativeProposal (responsive k) s⟩ : Distro (Word (k+2))).SameLaw (target k s) := by
  let model := responsive k
  have deterministic : model.atSetting s = Protocol.deterministic model.seed model.grid model.support (responsiveRead k s) := by
    cases s <;> rfl
  refine Distro.SameLaw.trans (nativeProposal_sameLaw model s) ?_
  rw [deterministic]
  exact Distro.SameLaw.trans (Protocol.deterministic_sameLaw model.seed model.grid model.support (responsiveRead k s))
    (responsive_seed_law k s)

private def splitCells (m : Nat) : List (Fin (m+m)) :=
  (List.finRange m).map (fun i => i.castAdd m) ++ (List.finRange m).map (fun i => i.natAdd m)

private theorem splitCells_nodup (m : Nat) : (splitCells m).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨ConstructivePermutation.nodup_map_of_injective_on _ _ (fun a _ b _ eq =>
    Fin.ext (congrArg (fun i : Fin (m+m) => i.val) eq)) (finRange_nodup m),
    ConstructivePermutation.nodup_map_of_injective_on _ _ (fun a _ b _ eq =>
      Fin.ext (Nat.add_left_cancel (congrArg (fun i : Fin (m+m) => i.val) eq))) (finRange_nodup m),?_⟩
  intro x left y right equal
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp left
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp right
  have clash := congrArg (fun i : Fin (m+m) => i.val) equal
  have bounds := a.isLt
  change a.val = m+b.val at clash
  omega

private def restrictedGrid (k : Nat) : EntropyGrid (Fin (size k+size k)) :=
  ⟨splitCells (size k),splitCells_nodup (size k)⟩

private theorem restrictedGrid_length (k : Nat) : (restrictedGrid k).cells.length = 2*size k := by
  simp only [restrictedGrid,splitCells,List.length_append,List.length_map,List.length_finRange,Nat.two_mul]

private def privateChoice (k : Nat) : Fin (size k+size k) → Bool := Fin.addCases (fun _ => false) (fun _ => true)

private def restrictedRead (k : Nat) (s : Bool) : Fin (size k+size k) → Word (k+2) :=
  Fin.addCases (fun i => if s then fixedWord k false else halfWord false (indexWord k i))
    (fun i => if s then halfWord true (indexWord k i) else fixedWord k true)

theorem restricted_first (k : Nat) (s : Bool) (z : Fin (size k+size k)) : restrictedRead k s z 0 = privateChoice k z := by
  refine Fin.addCases (motive := fun z => restrictedRead k s z 0 = privateChoice k z) ?_ ?_ z <;>
    intro i <;> cases s <;> simp only [restrictedRead,privateChoice,Fin.addCases_left,Fin.addCases_right,if_true,
      if_false,Bool.false_eq_true,fixedWord,halfWord_first]

/-- Two equally weighted blocks of seed labels correspond to the common
first-bit readout. Within a block one setting spreads all its labels
and the other gives the fixed word. The first equation cannot see the
switch in this model's native signature. -/
def restricted (k : Nat) : Model (Fin (size k+size k)) (k+2) where
  seed := (restrictedGrid k).uniform (by rw [restrictedGrid_length]; exact Nat.mul_pos (by decide) (size_pos k))
  grid := restrictedGrid k
  support := (restrictedGrid k).uniform_support _
  canRead := fun i => decide (i ≠ 0)
  row z i s := bitMass (restrictedRead k s z i)
  bounded := by intro z i s; cases restrictedRead k s z i <;> decide

theorem restricted_missing_edge (k : Nat) :
    (nativeSignature (restricted k)).directed (0 : Fin ((k+2)+1)) (0 : Fin (k+2)).succ = false := by
  rw [native_reads_switch]
  change decide ((0 : Fin (k+2)) ≠ 0) = false
  exact decide_eq_false (fun h => h rfl)

private theorem point_total (m : Nat) (word : Word n) (event : Event (Word n)) :
    eventMass ((List.finRange m).map (fun _ => (word,1))) event = if event word then m else 0 := by
  have counted (xs : List (Fin m)) : eventMass (xs.map (fun _ => (word,1))) event = if event word then xs.length else 0 := by
    induction xs with
    | nil => cases event word <;> rfl
    | cons x xs ih => cases h : event word <;> simp only [List.map_cons,eventMass,List.length_cons,h,Bool.false_eq_true,
        if_false,if_true] at ih ⊢ <;> omega
  simpa only [List.length_finRange] using counted (List.finRange m)

/-- The two blocks produce the diffuse and concentrated halves with the
same masses as the target, under each actual hard intervention. -/
theorem restricted_seed_law (k : Nat) (s : Bool) :
    ((restricted k).seed.map (restrictedRead k s)).SameLaw (target k s) := by
  intro event
  have sameDen : ((restricted k).seed.record.map (restrictedRead k s)).den = (target k s).record.den := restrictedGrid_length k
  change QProb.Equiv (((restricted k).seed.record.map (restrictedRead k s)).probVal event) ((target k s).record.probVal event)
  change eventMass ((restricted k).seed.record.map (restrictedRead k s)).atoms event * (target k s).record.den =
    eventMass (target k s).record.atoms event * ((restricted k).seed.record.map (restrictedRead k s)).den
  rw [sameDen]
  apply congrArg (fun c => c*(target k s).record.den)
  have rows (s : Bool) :
      ((List.finRange (size k)).map (fun i => (halfWord s (indexWord k i),1))) =
        (halfCells k s).map (fun word => (word,1)) := by
    change _ = _
    rw [halfCells,List.map_map]
    exact finRange_getD_map (ExchangeableCountEntropy.binaryGrid k).cells (fun _ => false)
      (fun w => (halfWord s w,1))
  cases s <;> simp only [restricted,EntropyGrid.uniform,restrictedGrid,splitCells,FiniteProbRecord.map,List.map_append,
    List.map_map,Function.comp_def,restrictedRead,Fin.addCases_left,Fin.addCases_right,target,Bool.not_false,Bool.not_true,
    if_true,if_false,Bool.false_eq_true,eventMass_append,eventMass,point_total,rows] <;>
    first | cases h : event (fixedWord k true) <;> simp [h,Nat.add_comm] |
      cases h : event (fixedWord k false) <;> simp [h,Nat.add_comm]

theorem restricted_native_law (k : Nat) (s : Bool) :
    (⟨nativeProposal (restricted k) s⟩ : Distro (Word (k+2))).SameLaw (target k s) := by
  let model := restricted k
  let actual := fun z i => restrictedRead k (s && model.canRead i) z i
  have deterministic : model.atSetting s = Protocol.deterministic model.seed model.grid model.support actual := rfl
  refine Distro.SameLaw.trans (nativeProposal_sameLaw model s) ?_
  rw [deterministic]
  refine Distro.SameLaw.trans (Protocol.deterministic_sameLaw model.seed model.grid model.support actual) ?_
  have agree : actual = restrictedRead k s := by
    funext z i
    by_cases zero : i = 0
    · subst i
      simp only [actual,restricted_first]
    · have parent : model.canRead i = true := decide_eq_true zero
      simp only [actual,parent,Bool.and_true]
  rw [agree]
  exact restricted_seed_law k s


private def oneBit : ExactLog := ExactLog.log (PositiveRatio.ofNat 2 (by decide))

/-- The responsive cost on `k+2` bits is `1+k/2`. -/
def responsiveCost (k : Nat) : ExactLog :=
  ExactLog.add oneBit (ExactLog.scaleRatio half (ExactLog.scaleNat k oneBit))

/-- The restricted cost on `k+2` bits is `k+1`. -/
def restrictedCost (k : Nat) : ExactLog := ExactLog.scaleNat (k+1) oneBit

private theorem halfEntropy : entropyTerm half = ExactLog.scaleRatio half oneBit := by
  have positive : 0 < half.num := by decide
  simp only [entropyTerm,positive,↓reduceDIte]
  rfl

private theorem twice_half_entropy : ExactLog.Equiv (ExactLog.add (entropyTerm half) (entropyTerm half)) oneBit := by
  rw [halfEntropy]
  refine ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight _ _ _)) ?_
  have unit := ExactLog.scaleRatio_weight_congr (show QProb.Equiv (QProb.add half half) QProb.one from by decide) oneBit
  rwa [ExactLog.scaleRatio_one] at unit

private theorem uniform_log (grid : EntropyGrid A) (k : Nat) (sizeEq : grid.cells.length = 2^k)
    (positive : 0 < grid.cells.length) : ExactLog.Equiv (ExactLog.log (PositiveRatio.ofNat grid.cells.length positive))
      (ExactLog.scaleNat k oneBit) := by
  rw [show oneBit = ExactLog.log (PositiveRatio.ofNat 2 (by decide)) from rfl,← ExactLog.log_pow]
  apply (ExactLog.log_equiv_log_iff _ _).mpr
  change grid.cells.length * 1^k = 2^k * 1
  rw [sizeEq,Nat.one_pow]

private theorem heavyLightEntropy [DecidableEq A] (μ : Distro A) (full tail : EntropyGrid A) (head : A)
    (k : Nat) (whole : full.cells = head :: tail.cells) (tailSize : tail.cells.length = 2^k)
    (support : μ.AlmostSurely (fun a => a ∈ full.cells)) (positive : 0 < tail.cells.length)
    (first : QProb.Equiv (μ.pmf head) half)
    (rest : ∀ a ∈ tail.cells, QProb.Equiv (μ.pmf a) (QProb.mul half ((tail.uniform positive).pmf a))) :
    ExactLog.Equiv (μ.entropy full support) (responsiveCost k) := by
  let ν := tail.uniform positive
  let masses := tail.cells.map ν.pmf
  have tailEq := entropySum_map_congr tail.cells μ.pmf (fun a => QProb.mul half (ν.pmf a)) rest
  have normalized := ν.pmf_grid_normalization tail (tail.uniform_support positive)
  have scaled := entropySum_scale_normalized half masses normalized
  simp only [masses,List.map_map,Function.comp_def] at scaled
  have value : ExactLog.Equiv (entropySum masses) (ExactLog.scaleNat k oneBit) :=
    ExactLog.equiv_trans (by simpa only [masses,entropySum,Distro.entropy,List.map_map,Function.comp_def] using
      (tail.uniform_entropy positive)) (uniform_log tail k tailSize positive)
  have combined := ExactLog.add_congr (entropyTerm_congr first) (ExactLog.equiv_trans tailEq
    (ExactLog.equiv_trans scaled (ExactLog.add_congr (ExactLog.equiv_refl _)
      (ExactLog.scaleRatio_value_congr half value))))
  have cost : μ.entropy full support = ExactLog.add (entropyTerm (μ.pmf head)) (entropySum (tail.cells.map μ.pmf)) := by
    simp only [Distro.entropy,whole,List.map_cons,ExactLog.listSum,entropySum,List.map_map,Function.comp_def]
  rw [cost]
  refine ExactLog.equiv_trans combined ?_
  rw [← ExactLog.add_assoc]
  exact ExactLog.add_congr twice_half_entropy (ExactLog.equiv_refl _)

private theorem eventMass_unit_absent [DecidableEq A] (cells : List A) (head : A) (absent : head ∉ cells) :
    eventMass (cells.map fun a => (a,1)) (singletonEvent head) = 0 := by
  have empty := eventMass_listed (cells.map fun a => (a,1)) (singletonEvent head) bottomEvent (fun atom listed => by
    obtain ⟨a,present,rfl⟩ := List.mem_map.mp listed
    exact decide_eq_false (fun h => absent (h ▸ present)))
  rw [empty,show bottomEvent = (fun _ : A => false) from rfl,eventMass_false]

private theorem heavyLightMasses [DecidableEq A] (μ : Distro A) (tail : EntropyGrid A) (head : A)
    (positive : 0 < tail.cells.length) (absent : head ∉ tail.cells)
    (atoms : μ.record.atoms = (head,tail.cells.length) :: tail.cells.map (fun x => (x,1)))
    (den : μ.record.den = 2*tail.cells.length) :
    QProb.Equiv (μ.pmf head) half ∧
      ∀ a ∈ tail.cells, QProb.Equiv (μ.pmf a) (QProb.mul half ((tail.uniform positive).pmf a)) := by
  constructor
  · change eventMass μ.record.atoms (singletonEvent head)*2 = 1*μ.record.den
    rw [atoms,den]
    simp only [eventMass,singletonEvent,decide_true,if_true,eventMass_unit_absent _ _ absent,Nat.add_zero,Nat.one_mul,Nat.mul_comm]
  · intro a listed
    have different : head ≠ a := fun e => absent (e.symm ▸ listed)
    rw [tail.uniform_pmf positive a listed]
    change eventMass μ.record.atoms (singletonEvent a)*(2*tail.cells.length) = (1*1)*μ.record.den
    rw [atoms,den]
    simp only [eventMass,singletonEvent,decide_eq_false different, Bool.false_eq_true,if_false,Nat.one_mul]
    rw [eventMass_unit_singleton _ tail.distinct a listed,Nat.one_mul]

private theorem heavy_absent (k : Nat) (s : Bool) : fixedWord k (!s) ∉ halfCells k s := by
  intro listed
  have first := halfCells_first s _ listed
  change halfWord (!s) (fun _ : Fin k => false) 0 = s at first
  rw [halfWord_first] at first
  cases s <;> cases first

/-- The nonzero support of the prescribed target. -/
def targetGrid (k : Nat) (s : Bool) : EntropyGrid (Word (k+2)) :=
  ⟨fixedWord k (!s) :: halfCells k s,List.nodup_cons.mpr ⟨heavy_absent k s,halfCells_distinct k s⟩⟩

private theorem targetSupport (k : Nat) (s : Bool) : (target k s).AlmostSurely (fun w => w ∈ (targetGrid k s).cells) := by
  intro atom listed _
  rcases List.mem_cons.mp listed with rfl | inTail
  · exact List.mem_cons_self
  · obtain ⟨_,member,rfl⟩ := List.mem_map.mp inTail
    exact List.mem_cons_of_mem _ member

/-- Each target entropy is `1+k/2`, with one bit for the first-bit
partition and `k` bits only within the broad half. -/
theorem target_entropy (k : Nat) (s : Bool) :
    ExactLog.Equiv ((target k s).entropy (targetGrid k s) (targetSupport k s)) (responsiveCost k) := by
  let tail : EntropyGrid (Word (k+2)) := ⟨halfCells k s,halfCells_distinct k s⟩
  let head := fixedWord k (!s)
  have absent : head ∉ tail.cells := by
    intro listed
    have first := halfCells_first s head listed
    change halfWord (!s) (fun _ : Fin k => false) 0 = s at first
    rw [halfWord_first] at first
    cases s <;> cases first
  have positive : 0 < tail.cells.length := (halfCells_length k s).symm ▸ size_pos k
  have tailSize : tail.cells.length = 2^k := (halfCells_length k s).trans (size_eq k)
  have atoms : (target k s).record.atoms = (head,tail.cells.length) :: tail.cells.map (fun x => (x,1)) := by
    simp only [target,head,tail,halfCells_length]
  have den : (target k s).record.den = 2*tail.cells.length := congrArg (fun x => 2*x) (halfCells_length k s).symm
  obtain ⟨first,rest⟩ := heavyLightMasses (target k s) tail head positive absent atoms den
  exact heavyLightEntropy (target k s) (targetGrid k s) tail head k rfl tailSize (targetSupport k s) positive first rest

/-- The responsive seed itself has the sharp target entropy. -/
theorem responsive_cost (k : Nat) : ExactLog.Equiv (responsive k).cost (responsiveCost k) := by
  let tail : EntropyGrid (Fin (size k+1)) :=
    ⟨(List.finRange (size k)).map Fin.succ,ConstructivePermutation.nodup_map_of_injective_on _ _
      (fun a _ b _ equal => Fin.ext (Nat.succ.inj (congrArg (fun i : Fin (size k+1) => i.val) equal))) (finRange_nodup _)⟩
  have same : (responsive k).grid.cells = 0::tail.cells := List.finRange_succ
  have tailLength : tail.cells.length = size k := by simp [tail]
  have positive : 0 < tail.cells.length := tailLength.symm ▸ size_pos k
  have absent : (0 : Fin (size k+1)) ∉ tail.cells := by
    intro listed
    obtain ⟨i,_,impossible⟩ := List.mem_map.mp listed
    have h := congrArg (fun i : Fin (size k+1) => i.val) impossible
    exact Nat.succ_ne_zero _ h
  have atoms : (responsive k).seed.record.atoms = (0,tail.cells.length)::tail.cells.map (fun i => (i,1)) := by
    simp only [responsive,responsiveSeed,tailLength,tail]
  have den : (responsive k).seed.record.den = 2*tail.cells.length := congrArg (fun x => 2*x) tailLength.symm
  obtain ⟨first,rest⟩ := heavyLightMasses (responsive k).seed tail 0 positive absent atoms den
  exact heavyLightEntropy (responsive k).seed (responsive k).grid tail 0 k same (tailLength.trans (size_eq k))
    (responsive k).support positive first rest

/-- The uniform restricted seed pays exactly the logarithm of its
`2*2^k` labels. -/
theorem restricted_cost (k : Nat) : ExactLog.Equiv (restricted k).cost (restrictedCost k) := by
  refine ExactLog.equiv_trans ((restrictedGrid k).uniform_entropy _) ?_
  exact uniform_log (restrictedGrid k) (k+1)
    (by rw [restrictedGrid_length,size_eq,Nat.pow_succ,Nat.mul_comm]) _


/-- The native responsive witness meets the certain-acceptance specification. -/
theorem responsive_certain (k : Nat) : CertainParity.Fits (responsive k) (target k) := by
  have same (s : Bool) := Distro.SameLaw.trans (nativeProposal_sameLaw (responsive k) s).symm (responsive_native_law k s)
  exact ⟨same,fun s => QProb.equiv_trans (same s Parity.odd) (target_even k s)⟩

/-- The native restricted witness meets the same certain-acceptance
specification with the first switch edge absent. -/
theorem restricted_certain (k : Nat) : CertainParity.Fits (restricted k) (target k) := by
  have same (s : Bool) := Distro.SameLaw.trans (nativeProposal_sameLaw (restricted k) s).symm (restricted_native_law k s)
  exact ⟨same,fun s => QProb.equiv_trans (same s Parity.odd) (target_even k s)⟩

/-- A target's entropy is a lower bound for any seed at certain parity
acceptance, regardless of which mechanisms can read the switch. -/
theorem responsive_lower [DecidableEq Z] (model : Model Z (k+2)) (fit : CertainParity.Fits model (target k)) :
    ExactLog.LE (responsiveCost k) model.cost := by
  let p := model.atSetting false
  let words := ExchangeableCountEntropy.binaryGrid (k+2)
  let complete := ExchangeableCountEntropy.binaryGrid_complete (k+2)
  have exactLaw := Distro.SameLaw.trans (CertainParity.certain_modal_law p (fit.certain false)) (fit.same false)
  have equal := Distro.entropy_sameLaw exactLaw words (fun a _ _ => complete a.1) (fun a _ _ => complete a.1)
  have regrid := (target k false).entropy_complete_grid (targetGrid k false) words (targetSupport k false) complete
  have exactEntropy := ExactLog.equiv_trans equal (ExactLog.equiv_trans (ExactLog.equiv_symm regrid) (target_entropy k false))
  have bound := model.seed.entropy_map_le_supported p.modalWord model.grid words model.support
    (fun a _ _ => complete a.1) (fun z _ => complete (p.modalWord z))
  exact (ExactLog.le_congr exactEntropy (ExactLog.equiv_refl _)).mp bound

/-- At certainty, choose the broad setting at each seed label according
to the common first modal bit. The label's own mass can be no greater
than its modal output probability in that setting. The target caps all
such cells at `1/(2*2^k)`, giving the sharp restricted cost `k+1`. -/
theorem restricted_lower [DecidableEq Z] (model : Model Z (k+2)) (fixed : model.canRead 0 = false)
    (fit : CertainParity.Fits model (target k)) : ExactLog.LE (restrictedCost k) model.cost := by
  let cap : QProb := ⟨1,2*size k,Nat.mul_pos (by decide) (size_pos k)⟩
  have labelCap (z : Z) (_ : z ∈ model.grid.cells) : QProb.LE (model.seed.pmf z) cap := by
    let s := modalBit (model.row z 0 false)
    let p := model.atSetting s
    let w := p.modalWord z
    have first : w 0 = s := by
      change modalBit (model.chance z 0 s) = _
      rw [model.chance_of_fixed 0 fixed s z]
    have same := Distro.SameLaw.trans (CertainParity.certain_modal_law p (fit.certain s)) (fit.same s)
    have label : QProb.LE (model.seed.pmf z) ((model.seed.map p.modalWord).pmf w) := by
      refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (model.seed.record.map_probVal p.modalWord (singletonEvent w))) ?_
      apply model.seed.record.probVal_mono
      intro other appears
      change decide (other = z) = true at appears
      rw [of_decide_eq_true appears]
      exact decide_eq_true rfl
    exact QProb.le_trans label (QProb.le_congr (QProb.equiv_symm (same (singletonEvent w))) (QProb.equiv_refl _)
      (target_cell_cap k s w first))
  have estimate := (model.atSetting false).log_inv_cap_le_cost cap Nat.zero_lt_one labelCap
  have card : ExactLog.Equiv (ExactLog.log (PositiveRatio.inv ⟨cap.num,cap.den,Nat.zero_lt_one,cap.den_pos⟩))
      (restrictedCost k) := by
    rw [restrictedCost,oneBit,← ExactLog.log_pow]
    apply (ExactLog.log_equiv_log_iff _ _).mpr
    change (2*size k)*1^(k+1) = 2^(k+1)*1
    rw [size_eq,Nat.one_pow,Nat.mul_one,Nat.mul_one,Nat.pow_succ,Nat.mul_comm]
  exact (ExactLog.le_congr card (ExactLog.equiv_refl _)).mp estimate

end Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.GrowingParity
