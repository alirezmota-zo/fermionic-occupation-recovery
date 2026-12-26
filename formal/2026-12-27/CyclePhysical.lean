import GaussianPositive
import CycleCells

/-!
# Strict interior and density matrices for the two signed cycles

Ali Reza Motavalli, Independent researcher
For Zohre

The signed diagonal perturbation dominates twice the edge magnitude.
The resulting one-body bounds are uniform for all small positive u.
The last calculation uses the diagonal of the exterior-lift density directly.
Formal development assisted by Astra (OpenAI Codex).
-/

noncomputable section
namespace OccupationCycle
open Matrix Finset FermionicFock TinyGaussian
open scoped ComplexOrder Matrix MatrixOrder

variable {n : ℕ}

def radius (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ j, if i = j then 0 else ‖M i j‖

theorem entry_bound (x a y : ℂ) :
    0 ≤ 2 * (star x * (a * y)).re + ‖a‖ * ‖x‖^2 + ‖a‖ * ‖y‖^2 := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (star x * (a * y)))).1
  rw [norm_mul,norm_star,norm_mul] at h
  nlinarith [mul_nonneg (norm_nonneg a) (sq_nonneg (‖x‖ - ‖y‖))]

theorem dominant_psd (M : Matrix (Fin n) (Fin n) ℂ)
    (hs : M.IsHermitian) (hd : ∀ i, radius M i ≤ (M i i).re) :
    M.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hs
  intro x
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · let w (i j : Fin n) := (if i = j then 0 else ‖M i j‖) * ‖x i‖^2
    let d (i : Fin n) := (M i i).re * ‖x i‖^2
    let q (i j : Fin n) := (star (x i) * (M i j * x j)).re
    have hw : (∑ i, ∑ j, w i j) ≤ ∑ i, d i := by
      apply sum_le_sum
      intro i _
      unfold w d
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
    have hentry (i j : Fin n) :
        2 * (if i=j then d i else 0) ≤ 2 * q i j + w i j + w j i := by
      by_cases he : i = j
      · subst j
        have hq : q i i = d i := by
          unfold q d
          rw [mul_left_comm, mul_comm (star (x i)), Complex.star_def, Complex.mul_conj]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.normSq_eq_norm_sq]
        simp [w, hq]
      · have hnorm : ‖M j i‖ = ‖M i j‖ := by rw [← hs.apply i j,norm_star]
        simpa only [w,q,ite_eq_right he,ite_eq_right (Ne.symm he), hnorm, mul_zero]
          using entry_bound (x i) (M i j) (x j)
    have hh := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => hentry i j))
    have hflip : (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j := sum_comm
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, hflip] at hh
    have hq : 0 ≤ ∑ i, ∑ j, q i j := by linarith
    simpa only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, q] using hq
  · exact (hs.im_star_dotProduct_mulVec_self x).symm

structure Interior (C : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) : Prop where
  positive : 0 < δ
  lower : (C - δ • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef
  upper : (1 - C - δ • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef

theorem interior_of_rows (C : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hs : C.IsHermitian)
    (hd : ∀ i, radius C i + δ ≤ (C i i).re ∧ (C i i).re ≤ 1 - (radius C i + δ)) :
    Interior C δ := by
  have hI := (Matrix.PosDef.one (n := Fin n) (R := ℂ)).isHermitian
  have hδI := ((Matrix.PosDef.one (n := Fin n) (R := ℂ)).smul hδ).isHermitian
  refine ⟨hδ, dominant_psd _ (hs.sub hδI) ?_, dominant_psd _ ((hI.sub hs).sub hδI) ?_⟩
  · intro i
    have he : radius (C - δ • (1 : Matrix (Fin n) (Fin n) ℂ)) i = radius C i := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i=j <;> simp [hij]
    rw [he]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
      mul_one, Complex.sub_re, Complex.ofReal_re]
    linarith [(hd i).1]
  · intro i
    have he : radius (1 - C - δ • (1 : Matrix (Fin n) (Fin n) ℂ)) i = radius C i := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i=j <;> simp [hij]
    rw [he]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
      mul_one, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith [(hd i).2]

variable {C : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ}

theorem Interior.definite (h : Interior C δ) : C.PosDef ∧ (1 - C).PosDef := by
  have hp := (Matrix.PosDef.one (n := Fin n) (R := ℂ)).smul h.positive
  exact ⟨by simpa using hp.add_posSemidef h.lower, by simpa using hp.add_posSemidef h.upper⟩

theorem Interior.density (h : Interior C δ) :
    (gaussian C).PosSemidef ∧ (gaussian C).trace = 1 ∧
    ∀ E, gaussian C E E = cell C E := by
  obtain ⟨hp,hq⟩ := h.definite
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hq.isUnit
  exact ⟨gaussian_positive C hp.posSemidef hq.posSemidef hu,
    gaussian_normalized C hu, gaussian_cell C hu⟩

/-- The data used from a signed cycle, before complexification. -/
structure RowBounds (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (t : ℝ) : Prop where
  symm : ∀ i j, M i j = M j i
  diag : ∀ i, M i i = d i
  off : ∀ i, (∑ j, if i = j then 0 else |M i j|) ≤ 2*t

theorem original_rows (d : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    RowBounds (cycleLoaded d t) d t := by
  let f := finRotate n
  have adj (i j : Fin n) : (i = f j ∨ i = f.symm j) ↔ (j = f i ∨ j = f.symm i) := by
    have e : (i = f j) ↔ (j = f.symm i) := by
      exact f.symm_apply_eq.symm.trans eq_comm
    have g : (i = f.symm j) ↔ (j = f i) := eq_comm.trans f.symm_apply_eq
    rw [e,g,or_comm]
  unfold f at adj
  refine ⟨?_,fun i => by simp [cycleLoaded],?_⟩
  · intro i j
    by_cases he : i = j
    · rw [he]
    simp only [cycleLoaded, ite_eq_right he, ite_eq_right (Ne.symm he)]
    simp only [adj i j]
  · intro i
    calc
      _ ≤ ∑ j, ((if j = f i then t else 0) + (if j = f.symm i then t else 0)) := by
        apply sum_le_sum
        intro j _
        by_cases he : i=j
        · rw [ite_eq_left he]
          split_ifs <;> linarith
        simp only [cycleLoaded, ite_eq_right he]
        simp only [adj i j]
        unfold f
        split_ifs <;> simp [abs_of_nonneg ht] <;> grind
      _ = 2*t := by simp [sum_add_distrib, two_mul]

variable {M : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {t : ℝ}

theorem RowBounds.flip (h : RowBounds M d t) (a b : Fin n) (hab : a ≠ b) :
    RowBounds (flipEdge M a b) d t := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have he : ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ↔ ((j=a ∧ i=b) ∨ (j=b ∧ i=a)) := by grind
    unfold flipEdge
    simp only [he,h.symm i j]
  · intro i
    have he : ¬ ((i=a ∧ i=b) ∨ (i=b ∧ i=a)) := by grind
    simp [flipEdge,he,h.diag]
  · intro i
    refine le_trans (le_of_eq ?_) (h.off i)
    apply sum_congr rfl
    intro j _
    unfold flipEdge
    split_ifs <;> simp

theorem RowBounds.interior (h : RowBounds M d t) (hδ : 0 < δ)
    (hd : ∀ i, 2*t + δ ≤ d i ∧ d i ≤ 1-(2*t+δ)) :
    Interior (toC M) δ := by
  apply interior_of_rows _ _ hδ
  · ext i j
    rw [Matrix.conjTranspose_apply]
    change star (M j i : ℂ) = (M i j : ℂ)
    rw [h.symm j i,Complex.star_def,Complex.conj_ofReal]
  · intro i
    have hr : radius (toC M) i ≤ 2*t := by
      refine le_trans (le_of_eq ?_) (h.off i)
      apply sum_congr rfl
      intro j _
      change (if i = j then 0 else ‖(M i j : ℂ)‖) = _
      rw [Complex.norm_real,Real.norm_eq_abs]
    have he : (toC M i i).re = d i := h.diag i
    rw [he]
    constructor <;> linarith [(hd i).1,(hd i).2]

/-- The diagonal of P_A + uK, where k is the signed diagonal of K. -/
def perturbed (A : Finset (Fin n)) (k : Fin n → ℝ) (u : ℝ) (i : Fin n) : ℝ :=
  (if i ∈ A then 1 else 0) + u * k i

/-- Strict signed diagonal dominance of K on each side of the cut. -/
def Signed (A : Finset (Fin n)) (k : Fin n → ℝ) (b : ℝ) : Prop :=
  ∀ i, if i ∈ A then k i < -(2*b) else 2*b < k i

theorem small_window (hn : 3 ≤ n) (A : Finset (Fin n)) (k : Fin n → ℝ)
    (b : ℝ) (hb : 0 < b) (hk : Signed A k b) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ u : ℝ, 0 < u → u < ε →
      ∀ i, 2*(b*u) + c*u ≤ perturbed A k u i ∧
        perturbed A k u i ≤ 1 - (2*(b*u) + c*u) := by
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨lo,_,hlo⟩ := exists_min_image univ (fun i => |k i|) hu
  obtain ⟨hi,_,hhi⟩ := exists_max_image univ (fun i => |k i|) hu
  have hk' (i) : 2*b < |k i| := by
    have h := hk i
    split at h
    · linarith [neg_le_abs (k i)]
    · exact lt_of_lt_of_le h (le_abs_self _)
  let c := |k lo| - 2*b
  have hc : 0 < c := sub_pos.mpr (hk' lo)
  have hsum : 0 < |k hi| + 2*b + c := by positivity
  refine ⟨c,1 / (|k hi| + 2*b + c),hc,by positivity,?_⟩
  intro u hup hus i
  have small := (lt_div_iff₀ hsum).mp hus
  have hmin : 2*b + c ≤ |k i| := by unfold c; linarith [hlo i (mem_univ _)]
  have hmax : |k i| ≤ |k hi| := hhi i (mem_univ _)
  have lower := mul_le_mul_of_nonneg_left hmin hup.le
  have upper := mul_le_mul_of_nonneg_left hmax hup.le
  have h := hk i
  unfold perturbed
  by_cases ha : i ∈ A
  · rw [ite_eq_left ha] at h ⊢
    have he : |k i| = -k i := abs_of_neg (by linarith)
    rw [he] at lower upper
    constructor <;> linarith
  · rw [ite_eq_right ha] at h ⊢
    have he : |k i| = k i := abs_of_pos (by linarith)
    rw [he] at lower upper
    constructor <;> linarith

theorem gaussian_contrast (hn : 3 ≤ n) (a : Fin n)
    (h₀ : Interior (original d t) δ) (h₁ : Interior (changed d t a) δ)
    (E : Finset (Fin n)) :
    prob (gaussian (changed d t a)) E - prob (gaussian (original d t)) E =
      4*t^n*(-1:ℝ)^(n-E.card) := by
  unfold prob
  rw [h₀.density.2.2,h₁.density.2.2,← Complex.sub_re,cell_contrast hn]
  have he : 4*(t:ℂ)^n*(-1:ℂ)^(n-E.card) = ((4*t^n*(-1:ℝ)^(n-E.card):ℝ):ℂ) := by
    push_cast
    rfl
  rw [he,Complex.ofReal_re]

/-- The same margin and small-u window work for every flipped edge.
Both exterior formulas give actual density matrices, with the signed
occupation contrast read directly from their diagonals. -/
theorem physical_pair (hn : 3 ≤ n) (A : Finset (Fin n)) (k : Fin n → ℝ)
    (b : ℝ) (hb : 0 < b) (hk : Signed A k b) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ (u : ℝ), 0 < u → u < ε → ∀ a : Fin n,
      let C := original (perturbed A k u) (b*u)
      let D := changed (perturbed A k u) (b*u) a
      Interior C (c*u) ∧ Interior D (c*u) ∧
      (gaussian C).PosSemidef ∧ (gaussian C).trace = 1 ∧
      (gaussian D).PosSemidef ∧ (gaussian D).trace = 1 ∧
      ∀ E, prob (gaussian D) E - prob (gaussian C) E =
        4*(b*u)^n*(-1:ℝ)^(n-E.card) := by
  obtain ⟨c,ε,hc,hε,hwin⟩ := small_window hn A k b hb hk
  refine ⟨c,ε,hc,hε,?_⟩
  intro u hu hεu a
  have rows := original_rows (perturbed A k u) (b*u) (mul_pos hb hu).le
  have flip := rows.flip a (finRotate n a) (rotate_fixed_free (by omega) a).symm
  have h₀ : Interior (original (perturbed A k u) (b*u)) (c*u) :=
    rows.interior (mul_pos hc hu) (hwin u hu hεu)
  have h₁ : Interior (changed (perturbed A k u) (b*u) a) (c*u) :=
    flip.interior (mul_pos hc hu) (hwin u hu hεu)
  exact ⟨h₀,h₁,h₀.density.1,h₀.density.2.1,h₁.density.1,h₁.density.2.1,
    gaussian_contrast hn a h₀ h₁⟩

#print axioms entry_bound
#print axioms dominant_psd
#print axioms interior_of_rows
#print axioms Interior.definite
#print axioms Interior.density
#print axioms original_rows
#print axioms RowBounds.flip
#print axioms RowBounds.interior
#print axioms small_window
#print axioms gaussian_contrast
#print axioms physical_pair
end OccupationCycle
end
