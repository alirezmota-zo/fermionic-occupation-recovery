import CycleMinors

/-! # Full minors for the bipartite cycle example
The only contributing permutations are the identity and the given rotation.
Formalization assisted by Astra (OpenAI Codex). -/

noncomputable section
namespace OccupationForest
open Matrix Equiv.Perm
variable {n : ℕ}

theorem rotation_moves (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  rw [← mem_support,support_finRotate_of_le hn]
  exact Finset.mem_univ _

theorem shifted_is_sum (hn : 2 ≤ n) (w : Fin n → ℝ) :
    shifted w = 1 + Matrix.of (fun i j => if i = finRotate n j then w j else 0) := by
  ext i j
  simp only [shifted,of_apply,Matrix.add_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (rotation_moves hn i).symm,add_zero]
  · rw [ite_eq_right h,ite_eq_right h,zero_add]

theorem two_matchings (hn : 2 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : ∀ j, p j = j ∨ p j = finRotate n j) :
    p = 1 ∨ p = finRotate n := by
  by_cases h : ∀ i, p i = i
  · exact Or.inl (Equiv.ext h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  right
  have go (k : ℕ) : p ((finRotate n ^ k) i) = finRotate n ((finRotate n ^ k) i) := by
    induction k with
    | zero => simpa using (hp i).resolve_left hi
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      apply (hp _).resolve_left
      intro he
      exact rotation_moves hn _ (p.injective (he.trans ih.symm))
  apply Equiv.ext
  intro j
  obtain ⟨k,hk⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq
    (rotation_moves hn i) (rotation_moves hn j)
  rw [← hk]
  exact go k

theorem shifted_det (hn : 2 ≤ n) (w : Fin n → ℝ) :
    (shifted w).det = 1 + (-1:ℝ)^(n-1) * ∏ j, w j := by
  classical
  have hneq : (1 : Equiv.Perm (Fin n)) ≠ finRotate n := by
    intro he
    let i : Fin n := ⟨0,by omega⟩
    exact rotation_moves hn i (congrArg (fun p : Equiv.Perm (Fin n) => p i) he.symm)
  rw [det_apply',Finset.sum_eq_add_of_mem _ _ (Finset.mem_univ _) (Finset.mem_univ _) hneq]
  · have hw (i : Fin n) : shifted w (finRotate n i) i = w i := by
      simp only [shifted,of_apply,ite_eq_right (rotation_moves hn i),ite_true]
    have hi (i : Fin n) : shifted w ((1 : Equiv.Perm (Fin n)) i) i = 1 := by
      simp only [shifted,of_apply,Equiv.Perm.one_apply,ite_true]
    simp_rw [hw,hi]
    rw [sign_finRotate,Units.val_pow_eq_pow_val]
    simp
  · intro p _ hp
    have hz : ∏ j, shifted w (p j) j = 0 := by
      by_contra h
      exact (two_matchings hn p fun j =>
        shifted_support w _ _ (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _))).elim hp.1 hp.2
    rw [hz,mul_zero]

theorem full_pair (hn : 2 ≤ n) (a : Fin n) :
    (shifted (fun _ : Fin n => 1)).det = 1 + (-1:ℝ)^(n-1) ∧
    (shifted (reversed a)).det = 1 - (-1:ℝ)^(n-1) := by
  rw [shifted_det hn,shifted_det hn]
  simp [reversed,sub_eq_add_neg]

theorem full_pair_zero_two (hn : 2 ≤ n) (a : Fin n) :
    ((shifted (fun _ : Fin n => 1)).det = 0 ∧ (shifted (reversed a)).det = 2) ∨
    ((shifted (fun _ : Fin n => 1)).det = 2 ∧ (shifted (reversed a)).det = 0) := by
  obtain ⟨hp,hm⟩ := full_pair hn a
  rw [hp,hm]
  rcases Nat.even_or_odd (n-1) with he|ho
  · rw [he.neg_one_pow]
    right
    constructor <;> norm_num
  · rw [ho.neg_one_pow]
    left
    constructor <;> norm_num

#print axioms rotation_moves
#print axioms shifted_is_sum
#print axioms two_matchings
#print axioms shifted_det
#print axioms full_pair
#print axioms full_pair_zero_two

end OccupationForest
end
