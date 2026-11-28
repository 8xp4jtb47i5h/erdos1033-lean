module

public import E1033

public section

/-! # Proved solution

The statement of `Challenge.lean`, proved in `E1033/Proof.lean`. -/

open Filter Finset

namespace Erdos1033

/--
In [Er82e] it is asked whether $h(n)\geq \frac{3}{2}n$. The answer is no, since the construction
of Erdős and Laskar [ErLa85] gives $h(n) \leq 2(\sqrt{3}-1)n+O(1)$ and
$2(\sqrt{3}-1) < \frac{3}{2}$.
-/
theorem erdos_1033.variants.three_halves :
    ¬ ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ^ 2 < 4 * #G.edgeFinset →
      ∃ t, G.IsNClique 3 t ∧ 3 * n ≤ 2 * ∑ v ∈ t, G.degree v :=
  E1033Proof.three_halves

end Erdos1033
