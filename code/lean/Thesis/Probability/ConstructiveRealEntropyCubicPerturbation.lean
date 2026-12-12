import Thesis.Probability.ConstructiveRealEntropyTransferTaylor

/-!
A perturbation of size `e` in a cubic moment has error proportional to
`e` times the sum of the three quadratic magnitude bounds. In the
acceptance application the perturbation is quadratic in rejection and
both magnitudes are linear, giving a fourth-order error.
-/

namespace Thesis.Probability.ConstructiveReal.EntropyTaylor

open ConstructiveReal Distros

private def qreal (p : QProb) := ofSignedRatio p.toSignedRatio

private def sixth : ConstructiveReal := ofSignedRatio ⟨1,6,by decide⟩

private def square (x : ConstructiveReal) := mul x x
private def cube (x : ConstructiveReal) := mul x (square x)

private def cubicTerm (v : SignedRatio) := mul (cube (ofSignedRatio v)) sixth

/-- Rational bound on a difference of cubes. The magnitudes and error
are all nonnegative finite ratios; signed displacements may vanish
or have either sign. -/
theorem magnitude_cube_difference (a b : SignedRatio) (maxA maxB error : QProb)
    (close : QProb.LE (SignedRatio.sub a b).magnitude error)
    (boundedA : QProb.LE a.magnitude maxA) (boundedB : QProb.LE b.magnitude maxB) :
    QProb.LE (SignedRatio.sub (SignedRatio.mul a (SignedRatio.mul a a))
        (SignedRatio.mul b (SignedRatio.mul b b))).magnitude
      (QProb.mul error (QProb.add (QProb.mul maxA maxA) (QProb.mul maxB (QProb.add maxA maxB)))) := by
  let sqA := SignedRatio.mul a a
  let sqB := SignedRatio.mul b b
  let aw := QProb.mul maxA maxA
  let squaredError := QProb.mul error (QProb.add maxA maxB)
  have size : QProb.LE sqA.magnitude aw :=
    QProb.le_congr (QProb.equiv_symm (SignedRatio.magnitude_mul a a)) (QProb.equiv_refl _)
      (QProb.mul_le_mul boundedA boundedA)
  have raw := SignedRatio.product_error_bound a a b b error error maxB maxA close close boundedB boundedA
  have regroup : QProb.Equiv (QProb.add (QProb.mul error maxA) (QProb.mul maxB error)) squaredError :=
    QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.mul_comm _ _))
      (QProb.equiv_symm (QProb.mul_add_distrib _ _ _))
  have squared := QProb.le_congr (QProb.equiv_refl _) regroup raw
  have cubed := SignedRatio.product_error_bound a sqA b sqB error squaredError maxB aw close squared boundedB size
  have collected : QProb.Equiv (QProb.add (QProb.mul error aw) (QProb.mul maxB squaredError))
      (QProb.mul error (QProb.add aw (QProb.mul maxB (QProb.add maxA maxB)))) := by
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ?_)
      (QProb.equiv_symm (QProb.mul_add_distrib _ _ _))
    simp only [squaredError, QProb.Equiv, QProb.mul]
    ac_rfl
  exact QProb.le_congr (QProb.equiv_refl _) collected cubed

private theorem cell_cubic_error (a b : SignedRatio) (maxA maxB error : QProb)
    (close : QProb.LE (SignedRatio.sub a b).magnitude error)
    (boundedA : QProb.LE a.magnitude maxA) (boundedB : QProb.LE b.magnitude maxB) :
    let E := mul (qreal (QProb.mul error
      (QProb.add (QProb.mul maxA maxA) (QProb.mul maxB (QProb.add maxA maxB))))) sixth
    LE (cubicTerm a) (add (cubicTerm b) E) ∧ LE (cubicTerm b) (add (cubicTerm a) E) := by
  let k := QProb.mul error (QProb.add (QProb.mul maxA maxA) (QProb.mul maxB (QProb.add maxA maxB)))
  let first := SignedRatio.mul a (SignedRatio.mul a a)
  let second := SignedRatio.mul b (SignedRatio.mul b b)
  have bounded : QProb.LE (SignedRatio.sub first second).magnitude k :=
    magnitude_cube_difference a b maxA maxB error close boundedA boundedB
  have both := (SignedRatio.magnitude_sub_le_iff first second k).mp bounded
  have lift (x : SignedRatio) : Equiv (ofSignedRatio (SignedRatio.mul x (SignedRatio.mul x x)))
      (cube (ofSignedRatio x)) :=
    equiv_trans (equiv_symm (ofSignedRatio_mul _ _))
      (mul_congr (equiv_refl _) (equiv_symm (ofSignedRatio_mul _ _)))
  have scale : LE zero sixth := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have step (x y : SignedRatio) (ordered : SignedRatio.LE (SignedRatio.mul x (SignedRatio.mul x x))
      (SignedRatio.add (SignedRatio.mul y (SignedRatio.mul y y)) k.toSignedRatio)) :
      LE (cubicTerm x) (add (cubicTerm y) (mul (qreal k) sixth)) := by
    have order := (le_congr (lift x) (equiv_trans (equiv_symm (ofSignedRatio_add _ _))
      (add_congr (lift y) (equiv_refl _)))).mp ((ofSignedRatio_le_iff _ _).mpr ordered)
    exact (le_congr (equiv_refl _) (add_mul _ _ _)).mp (mul_le_mul_nonnegative_right scale order)
  exact ⟨step a b both.1, step b a both.2⟩

private theorem average_shift (cells : List A) (nonempty : 0 < cells.length)
    (term : A → ConstructiveReal) (constant : ConstructiveReal) :
    Equiv (average cells nonempty (fun a => add (term a) constant))
      (add (average cells nonempty term) constant) := by
  let invSize := ofSignedRatio ⟨1,cells.length,nonempty⟩
  let size := ofSignedRatio ⟨Int.ofNat cells.length,1,by decide⟩
  have normalize : Equiv (mul invSize size) one := by
    refine equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.mul, SignedRatio.one, Nat.mul_one, Int.natCast_one,
      Int.one_mul, Int.mul_one]
    rfl
  exact equiv_trans (mul_congr (equiv_refl _) (listSum_map_add cells term (fun _ => constant)))
    (equiv_trans (mul_add _ _ _) (add_congr (equiv_refl _) (equiv_trans
      (mul_congr (equiv_refl _) (listSum_const cells constant)) (equiv_trans
        (equiv_symm (mul_assoc _ _ _)) (equiv_trans (mul_congr normalize (equiv_refl _)) (one_mul _))))))

/-- The averaged cubic part is stable under uniformly bounded
coordinate errors. The same modulus applies on either side. -/
theorem average_cubic_stable (cells : List A) (nonempty : 0 < cells.length)
    (actual nominal : A → SignedRatio) (maxActual maxNominal error : QProb)
    (actualBound : ∀ cell ∈ cells, QProb.LE (actual cell).magnitude maxActual)
    (nominalBound : ∀ cell ∈ cells, QProb.LE (nominal cell).magnitude maxNominal)
    (close : ∀ cell ∈ cells, QProb.LE (SignedRatio.sub (actual cell) (nominal cell)).magnitude error) :
    let first := average cells nonempty (fun cell => cubicTerm (actual cell))
    let second := average cells nonempty (fun cell => cubicTerm (nominal cell))
    let E := mul (qreal (QProb.mul error
      (QProb.add (QProb.mul maxActual maxActual) (QProb.mul maxNominal (QProb.add maxActual maxNominal))))) sixth
    LE first (add second E) ∧ LE second (add first E) := by
  let invSize := ofSignedRatio ⟨1,cells.length,nonempty⟩
  have nonneg : LE zero invSize := (ofSignedRatio_le_iff _ _).mpr
    ((SignedRatio.zero_le_iff_nonnegative _).mpr (show (0 : Int) ≤ 1 from by decide))
  have point (cell : A) (listed : cell ∈ cells) :=
    cell_cubic_error (actual cell) (nominal cell) maxActual maxNominal error
      (close cell listed) (actualBound cell listed) (nominalBound cell listed)
  exact ⟨(le_congr (equiv_refl _) (average_shift cells nonempty _ _)).mp (mul_le_mul_nonnegative nonneg
    (listSum_map_mono cells _ _ (fun cell listed => (point cell listed).1))),
    (le_congr (equiv_refl _) (average_shift cells nonempty _ _)).mp (mul_le_mul_nonnegative nonneg
      (listSum_map_mono cells _ _ (fun cell listed => (point cell listed).2)))⟩

end Thesis.Probability.ConstructiveReal.EntropyTaylor
