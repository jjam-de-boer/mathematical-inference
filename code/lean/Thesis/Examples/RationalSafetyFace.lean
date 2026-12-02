import Thesis.Probability.Distros.RationalToleranceBoundarySearch

/-!
A square of compatible laws has safe set `x = 0, y ≤ 1/2`.
Reading `y` misses the face, reading `x` misses the remaining safety
threshold, and reading both settles safety. Both failures recover safe
and unsafe rational points with the same readings.
-/

namespace Thesis.Examples.RationalSafetyFace

open Probability SignedRatio
open Thesis.Probability.Distros.RationalLinear

private def x : Fin 2 → Int := fun i => if i = 0 then 1 else 0
private def y : Fin 2 → Int := fun i => if i = 1 then 1 else 0

def baseline : List (Inequality 2) :=
  [⟨fun i => -x i, zero⟩, ⟨x, one⟩, ⟨fun i => -y i, zero⟩, ⟨y, one⟩]

def safety : List (Inequality 2) :=
  [⟨x, zero⟩, ⟨y, ⟨1, 2, by decide⟩⟩]

private def origin : Assignment 2 := fun _ => zero

def check (measurements : List (Fin 2 → Int)) : ProperFaceCheck baseline safety measurements :=
  checkProperFace baseline safety measurements origin (by decide +kernel) (by decide +kernel)

#guard match check [y] with
  | .crossesFace _ => true
  | _ => false

#guard match check [x] with
  | .crossesTolerance _ => true
  | _ => false

#guard match check [x, y] with
  | .decides _ => true
  | _ => false

end Thesis.Examples.RationalSafetyFace
