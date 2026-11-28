module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 1033: the question whether `h(n) ≥ 3n/2`

The statement below is copied from Formal Conjectures
(`FormalConjectures/ErdosProblems/1033.lean` at commit
`f606af160664c5a10952e9a957b100a1cd45bbeb`) under the Apache License 2.0.
-/

open Filter Finset

namespace Erdos1033

/--
In [Er82e] it is asked whether $h(n)\geq \frac{3}{2}n$. The answer is no, since the construction
of Erdős and Laskar [ErLa85] gives $h(n) \leq 2(\sqrt{3}-1)n+O(1)$ and
$2(\sqrt{3}-1) < \frac{3}{2}$.
-/
theorem erdos_1033.variants.three_halves :
    ¬ ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ^ 2 < 4 * #G.edgeFinset →
      ∃ t, G.IsNClique 3 t ∧ 3 * n ≤ 2 * ∑ v ∈ t, G.degree v := by
  sorry

end Erdos1033
