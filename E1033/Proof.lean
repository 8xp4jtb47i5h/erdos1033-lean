module

public import Mathlib

@[expose] public section

/-!
# A graph on 61 vertices answering the `3n/2` question of Erdős Problem 1033

`G` is the blow-up of a 7-vertex graph `H` with 11 edges, whose parts are independent sets of
sizes `13, 6, 11, 7, 11, 6, 7`. It has `931` edges, so `61² = 3721 < 3724 = 4 · 931`, and every
triangle of `G` has degree sum `91`, while `3 · 61 = 183 > 182 = 2 · 91`.

A triangle of a blow-up with independent parts lies over a triangle of `H`, so the triangle
condition is checked on `H`; degrees are checked vertex by vertex.
-/

open Finset

namespace E1033Proof

/-- The edges of the base graph `H` on `Fin 7`. -/
def edgeList : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (2, 3), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6)]

/-- Adjacency of the base graph `H`. -/
def H (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ edgeList ∨ (j.val, i.val) ∈ edgeList)

theorem H_symm : ∀ i j : Fin 7, H i j = H j i := by decide

theorem H_irrefl : ∀ i : Fin 7, H i i = false := by decide

/-- The part of a vertex: parts have sizes `13, 6, 11, 7, 11, 6, 7`. -/
def part (v : Fin 61) : Fin 7 :=
  if v.val < 13 then 0 else if v.val < 19 then 1 else if v.val < 30 then 2 else
  if v.val < 37 then 3 else if v.val < 48 then 4 else if v.val < 54 then 5 else 6

/-- The blow-up of `H`. -/
def G : SimpleGraph (Fin 61) where
  Adj u v := H (part u) (part v) = true
  symm := ⟨fun u v (h : H (part u) (part v) = true) => (H_symm (part v) (part u)).trans h⟩
  loopless := ⟨fun v (h : H (part v) (part v) = true) => by rw [H_irrefl] at h; exact Bool.false_ne_true h⟩

instance instDecAdj (u v : Fin 61) : Decidable (G.Adj u v) :=
  inferInstanceAs (Decidable (H (part u) (part v) = true))

/-- The degree of a vertex in each part. -/
def d : Fin 7 → ℕ := ![34, 24, 33, 29, 33, 24, 29]

theorem degree_eq : ∀ v : Fin 61, G.degree v = d (part v) := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

theorem sum_degree : ∑ v, G.degree v = 1862 := by
  rw [Finset.sum_congr rfl (fun v _ => degree_eq v)]
  decide

theorem card_edgeFinset : #G.edgeFinset = 931 := by
  have := G.sum_degrees_eq_twice_card_edges
  have := sum_degree
  omega

theorem triangle_H : ∀ i j k : Fin 7, H i j = true → H i k = true → H j k = true →
    2 * (d i + d j + d k) < 183 := by
  decide

theorem triangle_sum {t : Finset (Fin 61)} (ht : G.IsNClique 3 t) :
    2 * ∑ v ∈ t, G.degree v < 3 * 61 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  have hab' : a ≠ b := G.ne_of_adj hab
  have hac' : a ≠ c := G.ne_of_adj hac
  have hbc' : b ≠ c := G.ne_of_adj hbc
  rw [Finset.sum_insert (by simp [hab', hac']), Finset.sum_pair hbc', degree_eq, degree_eq,
    degree_eq]
  have := triangle_H (part a) (part b) (part c) (show H _ _ = true from hab)
    (show H _ _ = true from hac) (show H _ _ = true from hbc)
  omega

theorem three_halves :
    ¬ ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ^ 2 < 4 * #G.edgeFinset →
      ∃ t, G.IsNClique 3 t ∧ 3 * n ≤ 2 * ∑ v ∈ t, G.degree v := by
  intro h
  obtain ⟨t, ht, hsum⟩ := h 61 G (by rw [card_edgeFinset]; norm_num)
  have := triangle_sum ht
  omega

end E1033Proof
