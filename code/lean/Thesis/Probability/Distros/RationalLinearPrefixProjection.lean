import Thesis.Probability.Distros.RationalLinearEqualityProjection

/-!
# Exact projection with a retained block

Remove the trailing coordinates of a finite rational inequality system.
The resulting rows characterize the entire set of retained assignments.
Back-substitution constructs a rational extension of each satisfying
assignment and preserves even literal zero coordinates in the retained block.
-/

namespace Thesis.Probability.Distros.RationalLinear

private def projectPrefixStep (rows : List (Inequality (n + 1))) : PrunedRows (project rows) :=
  let restricted := restrictProjection rows
  let shortened := pruneStored restricted.rows
  ⟨shortened.rows, fun row listed => restricted.subset row (shortened.subset row listed),
    fun values holds => restricted.restores values (shortened.restores values holds)⟩

/-- A projection step also discards rows implied by retained rows.
Pruning carries its own proof that all discarded rows can be restored. -/
def projectPrefix (retained : Nat) :
    (eliminated : Nat) → List (Inequality (retained + eliminated)) → List (Inequality retained)
  | 0, rows => rows
  | eliminated + 1, rows => projectPrefix retained eliminated (projectPrefixStep rows).rows

theorem projectPrefix_sound (retained eliminated : Nat)
    (rows : List (Inequality (retained + eliminated)))
    (values : Fin (retained + eliminated) → SignedRatio) (valid : Satisfies rows values) :
    Satisfies (projectPrefix retained eliminated rows) (fun i => values (i.castAdd eliminated)) := by
  induction eliminated with
  | zero => exact valid
  | succ eliminated ih =>
    let previous := fun i : Fin (retained + eliminated) => values i.castSucc
    have restored : extend previous (values (Fin.last (retained + eliminated))) = values :=
      extend_restrict (variables := retained + eliminated) values
    have projected : Satisfies (project rows) previous :=
      project_sound rows previous (values (Fin.last _)) (restored.symm ▸ valid)
    exact ih (projectPrefixStep rows).rows previous
      (fun row listed => projected row ((projectPrefixStep rows).subset row listed))

/-- Lift through the same pruned projections used to produce the retained
rows. Each recursive step restores any implied rows before solving for the
last coordinate. -/
def liftPrefix (retained : Nat) :
    (eliminated : Nat) → (rows : List (Inequality (retained + eliminated))) →
      (values : Fin retained → SignedRatio) → Satisfies (projectPrefix retained eliminated rows) values →
      {whole : Fin (retained + eliminated) → SignedRatio //
        Satisfies rows whole ∧ ∀ i, whole (i.castAdd eliminated) = values i}
  | 0, _, values, valid => ⟨values, valid, fun _ => rfl⟩
  | eliminated + 1, rows, values, valid => by
    let pruned := projectPrefixStep rows
    let previous := liftPrefix retained eliminated pruned.rows values valid
    let last := lift rows previous.val (pruned.restores previous.val previous.property.1)
    refine ⟨extend previous.val last.val, last.property, fun i => ?_⟩
    change extend previous.val last.val (i.castAdd eliminated).castSucc = values i
    exact (extend_castSucc _ _ _).trans (previous.property.2 i)

theorem projectPrefix_iff (retained eliminated : Nat)
    (rows : List (Inequality (retained + eliminated))) (values : Fin retained → SignedRatio) :
    Satisfies (projectPrefix retained eliminated rows) values ↔
      ∃ whole, Satisfies rows whole ∧ ∀ i, whole (i.castAdd eliminated) = values i := by
  constructor
  · intro valid
    let lifted := liftPrefix retained eliminated rows values valid
    exact ⟨lifted.val, lifted.property⟩
  · rintro ⟨whole, valid, fixed⟩
    have equal : (fun i : Fin retained => whole (i.castAdd eliminated)) = values := funext fixed
    exact equal ▸ projectPrefix_sound retained eliminated rows whole valid

end Thesis.Probability.Distros.RationalLinear
