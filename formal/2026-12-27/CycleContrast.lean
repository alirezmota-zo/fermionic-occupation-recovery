import CycleImports

/-! Signed-cycle lower-bound construction for all m ≥ 3. The shifted rows
give both padded principal minors and exact occupation cells. Formal
development assisted by Astra (OpenAI Codex). -/
noncomputable section
namespace OccupationCycle
open Matrix TinyGaussian FermionicFock Finset Equiv.Perm
variable {n : ℕ}

def rows (w v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => w i * M i j + if i = j then v i else 0

theorem commute (w v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) (hab : a ≠ b) :
    rows w v (flipEdge M a b) = flipEdge (rows w v M) a b := by
  ext i j
  by_cases h : i = j
  · subst j
    have hh : ¬ ((i=a ∧ i=b) ∨ (i=b ∧ i=a)) := by grind
    simp [rows,flipEdge,hh]
  · simp [rows,flipEdge,h]

theorem det_contrast (hn : 3 ≤ n) (d w v : Fin n → ℝ) (t : ℝ) (a : Fin n) :
    (rows w v (flipEdge (cycleLoaded d t) a (finRotate n a))).det -
      (rows w v (cycleLoaded d t)).det = 4*t^n * ∏ i, w i := by
  let c := finRotate n
  let M := rows w v (cycleLoaded d t)
  have hfixed : ∀ x, c x ≠ x := rotate_fixed_free (by omega)
  have h2 : ∀ x, c (c x) ≠ x := rotate_no_backtrack hn
  have hf (i) : M (c i) i = w (c i) * -t := by
    change w (c i) * (if c i = i then d (c i) else
      if c i = c i ∨ c i = c.symm i then -t else 0) + (if c i = i then v (c i) else 0) = _
    rw [ite_eq_right (hfixed i),ite_eq_right (hfixed i),ite_eq_left (Or.inl rfl),add_zero]
  have hr (i) : M (c.symm i) i = w (c.symm i) * -t := by
    have hi : c.symm i ≠ i := by
      intro h
      exact hfixed i ((congrArg c h).symm.trans (c.apply_symm_apply i))
    change w (c.symm i) * (if c.symm i = i then d (c.symm i) else
      if c.symm i = c i ∨ c.symm i = c.symm i then -t else 0) +
      (if c.symm i = i then v (c.symm i) else 0) = _
    rw [ite_eq_right hi,ite_eq_right hi,ite_eq_left (Or.inr rfl),add_zero]
  have h := cycle_det_flip M c a hfixed h2
    (rotate_reaches (by omega)) (rotate_reverse_reaches (by omega))
    (fun i j hj => by
      by_contra hno
      push Not at hno
      apply hj
      change w j * (if j = i then d j else if j = c i ∨ j = c.symm i then -t else 0) +
        (if j = i then v j else 0) = 0
      rw [ite_eq_right hno.1, ite_eq_right hno.1, ite_eq_right (not_or.mpr hno.2),mul_zero,add_zero])
  simp_rw [hf,hr,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  rw [Equiv.prod_comp c w, Equiv.prod_comp c.symm w, Equiv.Perm.sign_symm] at h
  rw [commute _ _ _ _ _ (hfixed a).symm]
  change (flipEdge M a (c a)).det - M.det = _
  rw [h]
  rcases Nat.even_or_odd n with he|ho
  · have hodd : Odd (n-1) := by obtain ⟨k,hk⟩ := he; exact ⟨k-1, by omega⟩
    simp [c, sign_finRotate, hodd.neg_one_pow, he.neg_pow]
    ring
  · have he : Even (n-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
    simp [c, sign_finRotate, he.neg_one_pow, ho.neg_pow]
    ring

#print axioms commute
#print axioms det_contrast
end OccupationCycle
end
