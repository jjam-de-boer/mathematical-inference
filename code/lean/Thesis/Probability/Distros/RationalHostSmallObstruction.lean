import Thesis.Probability.Distros.RationalHostConvexBand
import Thesis.Probability.Distros.RationalLinearSmallSystems
import Thesis.Probability.Distros.RationalUniformWitnesses

/-!
# A short, replayable obstruction for one compatible band

An affine chart represents every admissible macro. In its coordinates
each original law imposes a closed subsystem. For margin-determined
risks, row-wise maximizers reduce checking the whole band to finitely
many compatible original laws. Constructive finite Helly reduces an
infeasible such system to at most one more law than the chart dimension.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

/-- Pulling back an inequality to the coordinate space is exact. The
surjectivity premise only concerns admissible macro laws. A chart of
the affine hull gives the affine-dimension bound. -/
structure AffineChart (candidates : List (Inequality n)) (dimension : Nat) where
  expand : (Fin dimension → SignedRatio) → Fin n → SignedRatio
  pullback : Inequality n → Inequality dimension
  exactRow : ∀ row coordinates, (pullback row).Holds coordinates ↔ row.Holds (expand coordinates)
  covers : ∀ target, Satisfies candidates target →
    ∃ coordinates, ∀ i, Equiv (expand coordinates i) (target i)

def AffineChart.identity (candidates : List (Inequality n)) : AffineChart candidates n :=
  ⟨id, id, fun _ _ => Iff.rfl, fun target _ => ⟨target, fun _ => equiv_refl _⟩⟩

private def simplexExpansion (coords : Fin d → SignedRatio) : Fin (d + 1) → SignedRatio :=
  extend coords (sub one (dot d (fun _ => 1) coords))

private def simplexPullback (row : Inequality (d + 1)) : Inequality d :=
  ⟨fun i => row.coefficients i.castSucc - row.pivot, sub row.bound (scaleInt row.pivot one)⟩

private theorem simplexPullback_iff (row : Inequality (d + 1)) (coords : Fin d → SignedRatio) :
    (simplexPullback row).Holds coords ↔ row.Holds (simplexExpansion coords) := by
  let rest := dot d row.trim.coefficients coords
  let total := dot d (fun _ => 1) coords
  let constant := scaleInt row.pivot one
  let adjustment := scaleInt row.pivot total
  have scaled : Equiv (dot d (fun _ => row.pivot) coords) adjustment := by
    simpa only [adjustment, total, Int.mul_one] using dot_scale_coefficients d row.pivot (fun _ => 1) coords
  have body : Equiv (dot d (simplexPullback row).coefficients coords) (sub rest adjustment) :=
    equiv_trans (dot_add_coefficients d row.trim.coefficients (fun _ => -row.pivot) coords)
      (add_congr (equiv_refl _) (equiv_trans (dot_neg_coefficients d (fun _ => row.pivot) coords) (neg_congr scaled)))
  have expanded : Equiv (dot (d + 1) row.coefficients (simplexExpansion coords))
      (add (dot d (simplexPullback row).coefficients coords) constant) := by
    rw [simplexExpansion, dot_extend]
    refine equiv_trans (add_congr (scaleInt_sub row.pivot one total) (equiv_refl rest)) ?_
    exact equiv_trans (add_assoc constant (neg adjustment) rest)
      (equiv_trans (add_comm constant _) (add_congr
        (equiv_trans (add_comm (neg adjustment) rest) (equiv_symm body)) (equiv_refl constant)))
  exact (add_le_iff_le_sub _ _ _).symm.trans (le_congr expanded (equiv_refl _)).symm

/-- Drop the last mass using normalization. A simplex of `d + 1`
weights has this affine chart in `d` coordinates. Additional candidate
constraints are allowed and can reduce the dimension further. -/
def AffineChart.simplex (candidates : List (Inequality (d + 1)))
    (normalized : ∀ target, Satisfies candidates target → Simplex target) : AffineChart candidates d :=
  ⟨simplexExpansion, simplexPullback, simplexPullback_iff, fun target fits => by
    let earlier : Fin d → SignedRatio := fun i => target i.castSucc
    let total := dot d (fun _ => 1) earlier
    have sums : Equiv (add (target (Fin.last d)) total) one :=
      equiv_trans (add_congr (equiv_symm (one_scaleInt _)) (equiv_refl _)) (normalized target fits).2
    have final : Equiv (sub one total) (target (Fin.last d)) :=
      equiv_of_le_of_le
        ((sub_le_iff_le_add _ _ _).mpr ((le_congr (equiv_refl _) sums).mpr (le_refl _)))
        ((add_le_iff_le_sub _ _ _).mp ((le_congr sums (equiv_refl _)).mpr (le_refl _)))
    refine ⟨earlier, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · simpa only [simplexExpansion, extend_last, total] using final
    · simp only [simplexExpansion, extend_castSucc, earlier]
      exact equiv_refl _⟩

theorem AffineChart.pulled_iff {candidates : List (Inequality n)} {dimension : Nat}
    (chart : AffineChart candidates dimension) (rows : List (Inequality n)) (coords : Fin dimension → SignedRatio) :
    Satisfies (rows.map chart.pullback) coords ↔ Satisfies rows (chart.expand coords) := by
  constructor
  · intro holds row listed
    exact (chart.exactRow row coords).mp (holds _ (List.mem_map_of_mem listed))
  · intro holds row listed
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact (chart.exactRow source coords).mpr (holds source member)

namespace HostDesignProblem

variable {read targetCount old joint d : Nat} (host : HostDesignProblem read targetCount old joint)
variable (checked : host.CheckedSafety) (center radii : Fin read → SignedRatio)
variable (chart : AffineChart host.candidates d)

private abbrev Population := FittedPoint (host.populationRows center radii)

/-- One group includes ordinary macro admissibility and the inequalities
imposed by this one exact original population. -/
def rowsAt (point : host.Population center radii) : List (Inequality d) :=
  (host.candidates ++ (host.pairRows checked).map (fun row => row.fibre point.val)).map chart.pullback

theorem rowsAt_iff (point : host.Population center radii) (coords : Fin d → SignedRatio) :
    Satisfies (host.rowsAt checked center radii chart point) coords ↔
      Satisfies host.candidates (chart.expand coords) ∧ host.ForPopulation point.val (chart.expand coords) := by
  rw [rowsAt, chart.pulled_iff, appendRows_iff]
  refine and_congr_right (fun _ => ?_)
  refine Iff.trans ?_ (host.pairRows_iff checked point.val (chart.expand coords))
  constructor
  · intro holds row listed
    exact (row.fibre_iff _ _).mp (holds _ (List.mem_map_of_mem listed))
  · intro holds row listed
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact (source.fibre_iff _ _).mpr (holds source member)

structure SmallBandObstruction where
  populations : List (host.Population center radii)
  bound : populations.length ≤ d + 1
  trace : Infeasibility d (populations.flatMap (host.rowsAt checked center radii chart))

/-- Replay excludes a single simultaneous macro for the listed
populations. The trace is checked against the actual band, host, and
coordinate chart carried by the certificate type. -/
theorem SmallBandObstruction.excludes
    (certificate : host.SmallBandObstruction checked center radii chart)
    (target : Fin targetCount → SignedRatio) (fits : Satisfies host.candidates target) :
    ¬ ∀ point ∈ certificate.populations, host.ForPopulation point.val target := by
  intro qualifies
  obtain ⟨coords, same⟩ := chart.covers target fits
  have pairSame (point : Fin old → SignedRatio) (i : Fin (old + targetCount)) :
      Equiv (Fin.addCases point (chart.expand coords) i) (Fin.addCases point target i) := by
    refine Fin.addCases (motive := fun i =>
      Equiv (Fin.addCases point (chart.expand coords) i) (Fin.addCases point target i))
      (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
      exact equiv_refl _
    · simpa only [Fin.addCases_right] using same j
  apply certificate.trace.not_exists
  refine ⟨coords, fun row listed => ?_⟩
  obtain ⟨point, selected, member⟩ := List.mem_flatMap.mp listed
  apply (host.rowsAt_iff checked center radii chart point coords).mpr _ row member
  constructor
  · intro constraint present
    exact (le_congr (dot_congr _ constraint.coefficients _ _ same) (equiv_refl _)).mpr (fits constraint present)
  · apply (host.pairRows_iff checked point.val _).mp
    intro constraint present
    have atTarget := (host.pairRows_iff checked point.val target).mpr (qualifies point selected) constraint present
    exact (le_congr (dot_congr _ constraint.coefficients _ _ (pairSame point.val)) (equiv_refl _)).mpr atTarget

inductive SmallBandCheck where
  | inconsistent (refutes : Infeasibility old (host.populationRows center radii))
  | macroFound (target : Fin targetCount → SignedRatio)
      (serves : host.ServesOn (host.InBand center radii) target)
  | obstructed (compatible : host.Population center radii)
      (certificate : host.SmallBandObstruction checked center radii chart)

/-- Check an arbitrary bounded band in the certified convex fragment.
Row maximization constructs a finite adequate test set internally.
The seed also witnesses compatibility when there are no pair rows. -/
def checkSmallBand (bounded : LinearlyBounded (host.populationRows center radii)) :
    host.SmallBandCheck checked center radii chart :=
  match solvePruned old (host.populationRows center radii) with
  | .infeasible certificate => .inconsistent certificate
  | .feasible point fits =>
    let seed : host.Population center radii := ⟨point, fits⟩
    let finite := uniformWitnesses _ seed bounded (host.pairRows checked)
    let groups := seed :: finite.points
    let rows := host.rowsAt checked center radii chart
    match solvePruned d (groups.flatMap rows) with
    | .infeasible excludes =>
      let small := smallRowObstruction rows groups excludes
      .obstructed seed ⟨small.selected, small.bound, small.refutes⟩
    | .feasible coords valid => by
      have all (p : host.Population center radii) (member : p ∈ groups) :=
        (host.rowsAt_iff checked center radii chart p coords).mp
          (fun row listed => valid row (List.mem_flatMap.mpr ⟨p, member, listed⟩))
      refine .macroFound (chart.expand coords) ((host.servesBand_iff checked center radii _).mpr
        ⟨(all seed (List.mem_cons_self ..)).1, finite.covers _ ?_⟩)
      intro p member
      exact (host.pairRows_iff checked p.val _).mpr (all p (List.mem_cons_of_mem _ member)).2

end HostDesignProblem

end Thesis.Probability.Distros.RationalLinear
