import CycleForests

/-! # Proper minors of the two cycle models in the occupation manuscript
The symmetric model permits arbitrary common diagonal and edge magnitudes.
The bipartite model uses I plus a cyclic shift with one weight per column.
Formalization assisted by Astra (OpenAI Codex). -/

noncomputable section
namespace OccupationForest
open SimpleGraph Matrix
variable {k n : ℕ}

theorem omitted (r : Fin k → Fin n) (hk : k < n) : ∃ a, ∀ i, r i ≠ a := by
  classical
  by_contra! h
  have hh := Fintype.card_le_of_surjective r (show Function.Surjective r from h)
  simp only [Fintype.card_fin] at hh
  omega

/-- One diagonal sign per retained vertex suffices for every sign change
on the induced subgraph, including any single edge reversal. -/
theorem proper_cycle_gauge (A B : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (hd : ∀ i, B i i = A i i) (hm : ∀ i j, |B i j| = |A i j|)
    (hs : ∀ i j, i ≠ j → A i j ≠ 0 → i = finRotate n j ∨ j = finRotate n i)
    (r : Fin k ↪ Fin n) (hk : k < n) :
    ∃ g : Fin k → ℝ, (∀ i, g i * g i = 1) ∧
      B.submatrix r r = diagonal g * A.submatrix r r * diagonal g ∧
      (B.submatrix r r).det = (A.submatrix r r).det := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,ha'⟩ := omitted r hk
  have hG := broken_acyclic r r.injective a ha'
  obtain ⟨g,hg,h⟩ := forest_conjugation hG (A.submatrix r r) (B.submatrix r r)
    (fun i j => ha _ _) (fun i j => hb _ _) (fun i => hd _) (fun i j => hm _ _)
    (fun i j hij hne => ⟨r.injective.ne hij,hs _ _ (r.injective.ne hij) hne⟩)
  exact ⟨g,hg,h,by rw [h,gauge_det _ g hg]⟩

/-- Matrix I+P with the entry of P at row σ(j), column j weighted by w(j).
With n ≥ 2 there is no overlap of the two terms. -/
def shifted (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 else if i = finRotate n j then w j else 0

def reversed (a : Fin n) (j : Fin n) : ℝ := if j = a then -1 else 1

theorem shifted_support (w : Fin n → ℝ) (i j : Fin n)
    (h : shifted w i j ≠ 0) : i = j ∨ i = finRotate n j := by
  by_cases h₁ : i = j
  · exact Or.inl h₁
  by_cases h₂ : i = finRotate n j
  · exact Or.inr h₂
  exact (h (by simp only [shifted,of_apply,ite_eq_right h₁,ite_eq_right h₂])).elim

theorem shifted_abs (a i j : Fin n) :
    |shifted (reversed a) i j| = |shifted (fun _ => 1) i j| := by
  simp only [shifted,of_apply,reversed]
  split_ifs <;> simp

/-- On each proper square submatrix at most one determinant term is nonzero. -/
theorem proper_unique_term (w : Fin n → ℝ) (r c : Fin k ↪ Fin n) (hk : k < n)
    (p q : Equiv.Perm (Fin k))
    (hp : ∏ j, shifted w (r (p j)) (c j) ≠ 0)
    (hq : ∏ j, shifted w (r (q j)) (c j) ≠ 0) : p = q := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,ha⟩ := omitted r hk
  have hG := alternating_acyclic r c r.injective c.injective a ha
  exact unique_matching hG p q
    (fun j => shifted_support w _ _ (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ _)))
    (fun j => shifted_support w _ _ (Finset.prod_ne_zero_iff.mp hq j (Finset.mem_univ _)))

theorem proper_square_abs (a : Fin n) (r c : Fin k ↪ Fin n) (hk : k < n) :
    |((shifted (reversed a)).submatrix r c).det| =
      |((shifted (fun _ => 1)).submatrix r c).det| := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨b,hb⟩ := omitted r hk
  have hG := alternating_acyclic r c r.injective c.injective b hb
  exact forest_bipartite_det hG _ _ (fun i j => shifted_abs a _ _)
    (fun i j h => shifted_support (fun _ => 1) (r i) (c j) h)

#print axioms omitted
#print axioms proper_cycle_gauge
#print axioms shifted_support
#print axioms shifted_abs
#print axioms proper_unique_term
#print axioms proper_square_abs

end OccupationForest
end
