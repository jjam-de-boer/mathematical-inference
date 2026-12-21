import Thesis.Probability.Distros.SharedSeedFixedRateFiller

/-!
# Product blocks of the fixed-rate code

The parity block, graph vertex block, filler block and last bit are
conditionally independent given the same seed. The proof factors the
actual singleton probabilities through those four projections. A
graph edge uses the common zero-vertex factor times its two vertex
odds, even when the raw product mode is somewhere else.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProbRecord FiniteProduct MotzkinStraus

local instance blockWordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Project independent rows onto a list of positions of the original
proposal. The intended projections here are injections into disjoint
blocks. The definition simply reuses the supplied rational rows. -/
def project [DecidableEq Z] (model : Protocol Z n) (positions : Fin k → Fin n) : Protocol Z k where
  seed := model.seed
  grid := model.grid
  support := model.support
  chance z i := model.chance z (positions i)
  bounded z i := model.bounded z (positions i)

private theorem qProduct_join (l r : Nat) (p : Fin (l+r) → QProb) :
    QProb.Equiv (qProduct (l+r) p)
      (QProb.mul (qProduct l (fun i => p (i.castAdd r)))
        (qProduct r (fun i => p (Fin.natAdd l i)))) := by
  induction r with
  | zero => exact QProb.equiv_symm (QProb.mul_one _)
  | succ r ih =>
    simp only [qProduct]
    have inside := ih (fun i => p i.castSucc)
    change QProb.Equiv (qProduct (l+r) (fun i => p i.castSucc))
      (QProb.mul (qProduct l (fun i => p (i.castAdd (r+1))))
        (qProduct r (fun i => p (Fin.natAdd l i.castSucc)))) at inside
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) inside) ?_
    exact QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _))
      (QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm _ _) (QProb.equiv_refl _)) (QProb.mul_assoc _ _ _))

private theorem component_join [DecidableEq Z] (l r : Nat) (model : Protocol Z (l+r)) (z : Z)
    (u : Word l) (v : Word r) :
    QProb.Equiv ((model.component z).probVal (singletonEvent (join u v)))
      (QProb.mul
        (((project model (fun i => i.castAdd r)).component z).probVal (singletonEvent u))
        (((project model (Fin.natAdd l)).component z).probVal (singletonEvent v))) := by
  let row := fun i =>
    (QProb.bernoulliRecord (model.chance z i) (model.bounded z i)).probVal
      (singletonEvent (join u v i))
  refine QProb.equiv_trans (model.component_word z (join u v)) ?_
  refine QProb.equiv_trans (qProduct_join l r row) ?_
  apply QProb.mul_congr
  · have same := qProduct_congr l (fun i => by
      change QProb.Equiv (row (i.castAdd r))
        ((QProb.bernoulliRecord (model.chance z (i.castAdd r)) (model.bounded z (i.castAdd r))).probVal
          (singletonEvent (u i)))
      unfold row
      rw [join_left]
      exact QProb.equiv_refl _)
    exact QProb.equiv_trans same
      (QProb.equiv_symm ((project model (fun i => i.castAdd r)).component_word z u))
  · have same := qProduct_congr r (fun i => by
      change QProb.Equiv (row (Fin.natAdd l i))
        ((QProb.bernoulliRecord (model.chance z (Fin.natAdd l i)) (model.bounded z (Fin.natAdd l i))).probVal
          (singletonEvent (v i)))
      unfold row
      rw [join_right]
      exact QProb.equiv_refl _)
    exact QProb.equiv_trans same
      (QProb.equiv_symm ((project model (Fin.natAdd l)).component_word z v))

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

def parityKernel : Protocol Z (parityFree graph+1) :=
  project model (parityIndex graph)

def vertexKernel : Protocol Z n :=
  project model (vertexIndex graph)

def fillerKernel : Protocol Z (fillerWidth graph+fillerWidth graph) :=
  project model (fun i => (Fin.natAdd (parityFree graph+1+n) i).castAdd 1)

def gateKernel : Protocol Z 1 :=
  project model (Fin.natAdd ((parityFree graph+1+n)+(fillerWidth graph+fillerWidth graph)))

private def cell [DecidableEq Z] (kernel : Protocol Z n) (z : Z) (w : Word n) : QProb :=
  (kernel.component z).probVal (singletonEvent w)

/-- The chosen seed's mass before restricting its parity sector, with
vertex, filler and gate outcomes forced to zero. -/
def anchorPrefactor : QProb :=
  QProb.mul (QProb.mul (QProb.mul (model.seed.pmf z) (cell (vertexKernel graph model) z GraphCode.zeroWord))
    (cell (fillerKernel graph model) z GraphCode.zeroWord))
    (cell (gateKernel graph model) z GraphCode.zeroWord)

/-- Factor an arbitrary four-block singleton into its conditional block
probabilities. The equality is between unreduced rational weights. -/
theorem weighted_cell_blocks (u : Word (parityFree graph+1)) (v : Word n)
    (f : Word (fillerWidth graph+fillerWidth graph)) (b : Word 1) :
    QProb.Equiv (weightedCell graph model z (join (join (join u v) f) b))
      (QProb.mul (QProb.mul (QProb.mul (QProb.mul (model.seed.pmf z)
        (cell (parityKernel graph model) z u)) (cell (vertexKernel graph model) z v))
          (cell (fillerKernel graph model) z f)) (cell (gateKernel graph model) z b)) := by
  let w := parityFree graph+1
  let F := fillerWidth graph+fillerWidth graph
  let initial := project model (fun i : Fin ((w+n)+F) => i.castAdd 1)
  let earlier := project initial (fun i : Fin (w+n) => i.castAdd F)
  have last := component_join ((w+n)+F) 1 model z (join (join u v) f) b
  have middle := component_join (w+n) F initial z (join u v) f
  have first := component_join w n earlier z u v
  change QProb.Equiv (cell model z (join (join (join u v) f) b))
    (QProb.mul (cell initial z (join (join u v) f)) (cell (gateKernel graph model) z b)) at last
  change QProb.Equiv (cell initial z (join (join u v) f))
    (QProb.mul (cell earlier z (join u v)) (cell (fillerKernel graph model) z f)) at middle
  change QProb.Equiv (cell earlier z (join u v))
    (QProb.mul (cell (parityKernel graph model) z u) (cell (vertexKernel graph model) z v)) at first
  have joined := QProb.equiv_trans last
    (QProb.mul_congr (QProb.equiv_trans middle (QProb.mul_congr first (QProb.equiv_refl _)))
      (QProb.equiv_refl _))
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl (model.seed.pmf z)) joined) ?_
  simp only [QProb.Equiv,QProb.mul]
  ac_rfl

/-- An accepted parity word uses the same non-parity factor at every
cell, including the all-zero parity word. -/
theorem weighted_parity_cell (u : Word (parityFree graph+1)) :
    QProb.Equiv (weightedCell graph model z (parityWord graph u))
      (QProb.mul (anchorPrefactor graph model z) (cell (parityKernel graph model) z u)) := by
  refine QProb.equiv_trans (weighted_cell_blocks graph model z u GraphCode.zeroWord
    GraphCode.zeroWord GraphCode.zeroWord) ?_
  simp only [anchorPrefactor,QProb.Equiv,QProb.mul]
  ac_rfl

/-- The selected component's accepted mass on the parity block. -/
def parityMass : QProb := QProb.listSum ((Parity.code (parityFree graph)).grid.cells.map
  (fun w => weightedCell graph model z (parityWord graph w)))

theorem parityMass_factor :
    QProb.Equiv (parityMass graph model z)
      (QProb.mul (anchorPrefactor graph model z)
        (((parityKernel graph model).component z).probVal (fun w => !Parity.odd w))) := by
  let p := parityFree graph
  let rows := (Parity.code p).grid.cells
  let k := anchorPrefactor graph model z
  let component := (parityKernel graph model).component z
  have accepted := component.probVal_membership_equiv_listSum rows (Parity.code p).grid.distinct
  have same : membershipEvent rows = fun (w : Word (p+1)) => !Parity.odd w :=
    funext Parity.code_accept
  rw [same] at accepted
  have pull := QProb.mul_listSum k (rows.map (fun w => component.probVal (singletonEvent w)))
  rw [List.map_map] at pull
  unfold parityMass
  refine QProb.equiv_trans (qprob_listSum_map_congr_on_mem rows _ _ (fun w _ =>
    weighted_parity_cell graph model z w)) ?_
  exact QProb.equiv_trans (QProb.equiv_symm pull)
    (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm accepted))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
