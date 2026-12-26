import ForestMatrices
import Mathlib.GroupTheory.Perm.Fin

/-! # Forests from proper submatrices of cycles
The missing label serves as the cut point. After rotating this label to
zero, the remaining edges have consecutive ranks. For the bipartite
version, use even ranks for rows and odd ranks for columns.
Formalization assisted by Astra (OpenAI Codex). -/

noncomputable section
namespace OccupationForest
open SimpleGraph Matrix
variable {V : Type*} {n : ℕ}

def brokenCycle (r : V → Fin n) : SimpleGraph V where
  Adj i j := r i ≠ r j ∧ (r i = finRotate n (r j) ∨ r j = finRotate n (r i))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def alternatingCycle (r c : V → Fin n) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl i, .inr j => r i = c j ∨ r i = finRotate n (c j)
    | .inr j, .inl i => r i = c j ∨ r i = finRotate n (c j)
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

def cutRank [NeZero n] (a i : Fin n) : ℕ := (i - a).val

theorem rank_injective [NeZero n] (a : Fin n) : Function.Injective (cutRank a) := by
  intro i j hij
  exact (Equiv.subRight a).injective (Fin.ext hij)

theorem rank_next [NeZero n] (a i : Fin n) (h : finRotate n i ≠ a) :
    cutRank a (finRotate n i) = cutRank a i + 1 := by
  have hx : cutRank a (finRotate n i) ≠ 0 := by
    intro hz
    exact h (sub_eq_zero.mp (Fin.ext hz))
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    simp only [cutRank,finRotate_apply,add_sub_right_comm,Fin.val_add_one] at hx ⊢
    split
    · rename_i hlast
      exact (hx (ite_eq_left hlast)).elim
    · rfl

theorem broken_acyclic [NeZero n] (r : V → Fin n) (hr : Function.Injective r)
    (a : Fin n) (ha : ∀ i, r i ≠ a) : (brokenCycle r).IsAcyclic := by
  refine rank_forest (fun i => cutRank a (r i)) ((rank_injective a).comp hr) ?_
  intro i j h
  rcases h.2 with h|h
  · right
    rw [h,rank_next a _ (h ▸ ha i)]
  · left
    rw [h,rank_next a _ (h ▸ ha j)]

theorem alternating_acyclic [NeZero n] (r c : V → Fin n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (a : Fin n) (ha : ∀ i, r i ≠ a) : (alternatingCycle r c).IsAcyclic := by
  let f : V ⊕ V → ℕ := Sum.elim (fun i => 2 * cutRank a (r i))
    (fun j => 2 * cutRank a (c j) + 1)
  have hi : Function.Injective f := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [f,Sum.elim_inl] at h
        exact congrArg Sum.inl (hr (rank_injective a (by omega)))
      | inr j => simp only [f,Sum.elim_inl,Sum.elim_inr] at h; omega
    | inr i =>
      cases j with
      | inl j => simp only [f,Sum.elim_inl,Sum.elim_inr] at h; omega
      | inr j =>
        simp only [f,Sum.elim_inr] at h
        exact congrArg Sum.inr (hc (rank_injective a (by omega)))
  have step (i j : V) (h : r i = c j ∨ r i = finRotate n (c j)) :
      f (.inl i) + 1 = f (.inr j) ∨ f (.inr j) + 1 = f (.inl i) := by
    simp only [f,Sum.elim_inl,Sum.elim_inr]
    rcases h with h|h
    · exact Or.inl (by rw [h])
    · right
      rw [h,rank_next a _ (h ▸ ha i)]
      omega
  refine rank_forest f hi ?_
  rintro (i|i) (j|j) h
  · exact False.elim h
  · exact step i j h
  · exact (step j i h).symm
  · exact False.elim h

#print axioms rank_injective
#print axioms rank_next
#print axioms broken_acyclic
#print axioms alternating_acyclic
end OccupationForest
end
