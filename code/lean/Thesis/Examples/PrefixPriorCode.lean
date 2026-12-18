import Thesis.Probability.Distros.FixedWidthPriorCode

/-!
# Duplicate descriptions and shortest-description weighting

False has one one-bit description and true has two two-bit descriptions.
Their semantic masses are equal, while retaining just the shortest
description of each gives true one third of the normalized mass.
-/

namespace Thesis.Examples.PrefixPriorCode

open Probability Probability.Distros
open Probability.Distros.PrefixPriorCode

private def aliases : Tree Bool :=
  .fork (.leaf false) (.fork (.leaf true) (.leaf true))

theorem summed_aliases_have_half_mass :
    QProb.Equiv ((aliases.prior (by decide)).record.probVal id) ⟨1, 2, by decide⟩ := by
  decide +kernel

theorem shortest_alias_has_one_third :
    QProb.Equiv (QProb.div (aliases.shortestMass true)
      (QProb.add (aliases.shortestMass false) (aliases.shortestMass true)) (by decide))
      ⟨1, 3, by decide⟩ := by
  decide +kernel

theorem fixed_width_padding_rejects :
    (Tree.forCatalogue [false, true, false]).decode [true, true] = none := by
  decide +kernel

theorem dyadic_three_to_one_has_code :
    ∃ code : Tree Bool, QProb.Equiv (code.mass id) ⟨3, 4, by decide⟩ := by
  let law := ofWeightedAtoms [(false, 1), (true, 3)] (by decide)
  obtain ⟨code, agrees⟩ := Tree.dyadic_realizable law 2 (by decide)
  exact ⟨code, agrees id⟩

end Thesis.Examples.PrefixPriorCode
