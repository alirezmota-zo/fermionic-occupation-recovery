import FermionicFock
import Mathlib.Analysis.Matrix.Order

/-! Positivity of the particle sectors of the finite fermionic Gaussian state.
The Gram expansion sums over ordered tuples, including repeated indices.
Formal development assisted by Astra (OpenAI Codex). -/
noncomputable section
namespace FermionicFock
open Matrix Finset
open scoped ComplexOrder Matrix MatrixOrder
variable {ι : Type*} [Fintype ι] {r : ℕ}

theorem gram_expansion (B : Matrix ι ι ℂ) (d e : Fin r → ι) :
    ((Bᴴ * B).submatrix d e).det =
      ∑ v : Fin r → ι, star (B.submatrix v d).det * ∏ i, B (v i) (e i) := by
  classical
  rw [Matrix.det_apply']
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Matrix.det_transpose (B.submatrix v d), Matrix.det_apply', star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, star_mul, star_prod,
    star_intCast, Finset.prod_mul_distrib]
  ring

theorem gram_antisym (B : Matrix ι ι ℂ) (d e : Fin r → ι) :
    (∑ v : Fin r → ι, star (B.submatrix v d).det * (B.submatrix v e).det) =
      (r.factorial : ℂ) * ((Bᴴ * B).submatrix d e).det := by
  classical
  have h (v : Fin r → ι) : star (B.submatrix v d).det * (B.submatrix v e).det =
      ∑ σ : Equiv.Perm (Fin r), star (B.submatrix (v ∘ σ) d).det *
        ∏ i, B ((v ∘ σ) i) (e i) := by
    rw [Matrix.det_apply' (B.submatrix v e),Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hp : B.submatrix (v ∘ σ) d = (B.submatrix v d).submatrix σ id := rfl
    rw [hp, Matrix.det_permute, star_mul, star_intCast]
    simp only [Matrix.submatrix_apply, Function.comp_apply]
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  have hg (σ : Equiv.Perm (Fin r)) :
      (∑ v : Fin r → ι, star (B.submatrix (v ∘ σ) d).det * ∏ i, B ((v ∘ σ) i) (e i)) =
      ((Bᴴ * B).submatrix d e).det := by
    rw [gram_expansion]
    exact Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl ι))
      (fun v => star (B.submatrix v d).det * ∏ i, B (v i) (e i))
  simp_rw [hg]
  simp [Fintype.card_perm]


variable [LinearOrder ι]

def sector (B : Matrix ι ι ℂ) (k : ℕ) : Matrix (Fin k → ι) (Finset ι) ℂ :=
  Matrix.of fun v D =>
    if h : D.card = k then (B.submatrix v (D.orderEmbOfFin h)).det else 0

theorem gram_sector (B : Matrix ι ι ℂ) (D E : Finset ι) (k : ℕ) :
    ((k.factorial : ℂ)⁻¹ • ((sector B k)ᴴ * sector B k)) D E =
      if E.card = k then exteriorLift (Bᴴ*B) D E else 0 := by
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  by_cases he : E.card = k
  · subst k
    rw [ite_eq_left rfl]
    by_cases hd : D.card = E.card
    · simp only [Matrix.conjTranspose_apply, sector, Matrix.of_apply, dite_eq_left hd, dite_true,
        exteriorLift]
      rw [gram_antisym, inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero E.card)]
    · simp [Matrix.conjTranspose_apply, sector, exteriorLift, hd]
  · simp [sector, he]

theorem exterior_factorization (B : Matrix ι ι ℂ) :
    exteriorLift (Bᴴ*B) = ∑ k ∈ Finset.range (Fintype.card ι + 1),
      (k.factorial : ℂ)⁻¹ • ((sector B k)ᴴ * sector B k) := by
  ext D E
  rw [Matrix.sum_apply]
  simp only [gram_sector]
  have h : E.card ∈ Finset.range (Fintype.card ι + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ E))
  simp [h]

theorem exterior_positive (L : Matrix ι ι ℂ) (hl : L.PosSemidef) :
    (exteriorLift L).PosSemidef := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hl.nonneg
  change (exteriorLift (Bᴴ*B)).PosSemidef
  rw [exterior_factorization]
  apply Matrix.posSemidef_sum
  intro k _
  apply (Matrix.posSemidef_conjTranspose_mul_self _).smul
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem gaussian_positive (C : Matrix ι ι ℂ) (hc : C.PosSemidef)
    (hh : (1-C).PosSemidef) (hi : IsUnit (1-C).det) :
    (gaussian C).PosSemidef :=
  (exterior_positive _ (odds_psd C hc hh hi)).smul hh.det_nonneg

#print axioms gram_expansion
#print axioms gram_antisym
#print axioms gram_sector
#print axioms exterior_factorization
#print axioms exterior_positive
#print axioms gaussian_positive
end FermionicFock
end
