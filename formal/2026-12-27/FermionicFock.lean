import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
Finite-mode fermionic occupation measurements.
Companion to Ali Reza Motavalli, Fermionic Gaussian entanglement from a single
occupation basis. Formal development assisted by OpenAI Codex.
-/

noncomputable section

namespace FermionicFock
open Matrix Finset
open scoped ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def detOfBlock (C : Matrix ι ι ℂ) (p : ι → Prop) [DecidablePred p] : ℂ :=
  (C.toSquareBlockProp p).det

/-- Principal determinant on a subset of modes. -/
def minorDet (C : Matrix ι ι ℂ) (T : Finset ι) : ℂ :=
  detOfBlock C (· ∈ T)

/-- Keep the selected rows of C and replace all other rows by identity rows. -/
def padded (C : Matrix ι ι ℂ) (T : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i ∈ T then C i j else (1 : Matrix ι ι ℂ) i j

theorem padded_det (C : Matrix ι ι ℂ) (T : Finset ι) :
    (padded C T).det = minorDet C T := by
  have h₁ : (padded C T).toSquareBlockProp (· ∈ T) =
      C.toSquareBlockProp (· ∈ T) := by
    ext i j
    simp [toSquareBlockProp, toBlock, padded, i.property]
  have h₂ : (padded C T).toSquareBlockProp (· ∉ T) = 1 := by
    ext i j
    simp [toSquareBlockProp, toBlock, padded, i.property, Matrix.one_apply,
      Subtype.ext_iff]
  rw [Matrix.twoBlockTriangular_det _ (· ∈ T), h₁, h₂, Matrix.det_one, mul_one]
  · rfl
  · intro i hi j hj
    have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [padded, hi, Matrix.one_apply, hij]

/-- Site weights on occupied modes, then vacant modes. -/
def weight (u v : ι → ℂ) (E : Finset ι) : ℂ :=
  (∏ i ∈ E, u i) * ∏ i ∈ Eᶜ, v i

theorem weight_prod (u v : ι → ℂ) (E : Finset ι) :
    weight u v E = ∏ i, if i ∈ E then u i else v i := by
  rw [← Finset.prod_mul_prod_compl E]
  unfold weight
  congr 1
  · exact prod_congr rfl fun i hi => (ite_eq_left hi).symm
  · exact prod_congr rfl fun i hi => (ite_eq_right (mem_compl.mp hi)).symm

/-- The row version of the Leibniz formula. -/
theorem det_by_rows (M : Matrix ι ι ℂ) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

/-- Choose rows of C on E and rows of D on its complement. -/
def rowChoice (C D : Matrix ι ι ℂ) (E : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i ∈ E then C i j else D i j

theorem expand_rows (C D : Matrix ι ι ℂ) (w v : ι → ℂ) :
    (diagonal v * D + diagonal w * C).det =
      ∑ T : Finset ι, weight w v T * (rowChoice C D T).det := by
  have h (σ : Equiv.Perm ι) :
      (∏ i, (diagonal v * D + diagonal w * C) i (σ i)) =
      ∑ T : Finset ι, weight w v T * ∏ i, rowChoice C D T i (σ i) := by
    calc
      _ = ∏ i, (w i * C i (σ i) + v i * D i (σ i)) := by
        refine prod_congr rfl fun i _ => ?_
        simp only [Matrix.add_apply, Matrix.diagonal_mul, add_comm]
      _ = _ := by
        rw [Fintype.prod_add]
        refine sum_congr rfl fun T _ => ?_
        rw [weight_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl T]
        congr 1
        · exact prod_congr rfl fun i hi => by simp [rowChoice, hi]
        · exact prod_congr rfl fun i hi => by simp [rowChoice, mem_compl.mp hi]
  rw [det_by_rows]
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [det_by_rows, Finset.mul_sum]
  exact sum_congr rfl fun σ _ => mul_left_comm _ _ _

/-- Multivariate principal-minor expansion, without invertibility assumptions. -/
theorem expand_det (C : Matrix ι ι ℂ) (w v : ι → ℂ) :
    (diagonal v + diagonal w * C).det =
      ∑ T : Finset ι, weight w v T * minorDet C T := by
  have h := expand_rows C 1 w v
  rw [mul_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun T _ => congrArg (weight w v T * ·) (padded_det C T)

#print axioms expand_rows
#print axioms padded_det
#print axioms weight_prod
#print axioms det_by_rows
#print axioms expand_det


/-- The orthonormal occupation basis, indexed by sets of filled modes. -/
abbrev Fock (ι : Type*) := Matrix (Finset ι) (Finset ι) ℂ

def paritySign (i : ι) (E : Finset ι) : ℂ :=
  (-1 : ℂ) ^ (E.filter (· < i)).card

/-- Fermionic annihilation in increasing order of sites. Columns are inputs. -/
def annihilator (i : ι) : Fock ι :=
  Matrix.of fun D E =>
    if i ∈ E then (if D = E.erase i then paritySign i E else 0) else 0

def annihilate : List ι → Fock ι
  | [] => 1
  | i :: l => annihilate l * annihilator i

def covariance (ρ : Fock ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (ρ * ((annihilator j)ᴴ * annihilator i)).trace

/-- The balanced part of number-conserving Wick factorization.
The permutation allows all equal-length pairs of repetition-free mode lists. -/
def Wick (ρ : Fock ι) : Prop :=
  ∀ l : List ι, l.Nodup → ∀ σ : Equiv.Perm ι,
    (ρ * ((annihilate (l.map σ))ᴴ * annihilate l)).trace =
      minorDet ((covariance ρ).submatrix id σ) l.toFinset

def Occupation (T : Finset ι) : Fock ι :=
  diagonal (fun E => if T ⊆ E then 1 else 0)

omit [Fintype ι] in
theorem sign_norm (i : ι) (E : Finset ι) :
    star (paritySign i E) * paritySign i E = 1 := by
  simp [paritySign, ← mul_pow]

theorem sandwich (i : ι) (f : Finset ι → ℂ) :
    (annihilator i)ᴴ * (diagonal f * annihilator i) =
      diagonal (fun E => if i ∈ E then f (E.erase i) else 0) := by
  ext E F
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_mul, annihilator, Matrix.of_apply]
  by_cases hi : i ∈ E
  · rw [Finset.sum_eq_single (E.erase i)]
    · by_cases he : E = F
      · subst F
        simp [hi, ← mul_assoc, mul_right_comm]
        rw [show (starRingEnd ℂ) (paritySign i E) * paritySign i E = 1 from sign_norm i E,
          one_mul]
      · by_cases hj : i ∈ F
        · have hh : E.erase i ≠ F.erase i := by
            intro h
            exact he ((insert_erase hi).symm.trans ((congrArg (insert i) h).trans
              (insert_erase hj)))
          simp [hi, hj, hh, he]
        · simp [hj, he]
    · intro D _ hD
      simp [hi, hD]
    · simp
  · simp [hi, Matrix.diagonal_apply]

/-- An actual Fock-space product of field operators is precisely the
projection onto basis vectors containing all the specified sites. -/
theorem occupation_projector (l : List ι) (hl : l.Nodup) :
    (annihilate l)ᴴ * annihilate l = Occupation l.toFinset := by
  induction l with
  | nil =>
    simp [annihilate, Occupation, Matrix.diagonal_one]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [annihilate, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (annihilate l)ᴴ, ih hl, Occupation, sandwich, Occupation, List.toFinset_cons]
    congr 1
    funext E
    have h : l.toFinset ⊆ E.erase i ↔ l.toFinset ⊆ E := by
      refine ⟨fun he => he.trans (erase_subset i E), fun he j hj => ?_⟩
      exact mem_erase.mpr ⟨fun hji => hi (List.mem_toFinset.mp (hji ▸ hj)), he hj⟩
    by_cases hE : i ∈ E <;> simp [hE, h, Finset.insert_subset_iff]

/-- Born probability of the rank-one occupation basis outcome E. -/
def prob (ρ : Fock ι) (E : Finset ι) : ℝ := (ρ E E).re

omit [Fintype ι] [LinearOrder ι] in
theorem prob_nonneg (ρ : Fock ι) (hρ : ρ.PosSemidef) (E : Finset ι) :
    0 ≤ prob ρ E := (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := E))).1

omit [Fintype ι] [LinearOrder ι] in
theorem prob_cast (ρ : Fock ι) (hρ : ρ.PosSemidef) (E : Finset ι) :
    (prob ρ E : ℂ) = ρ E E := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := E))).2

theorem prob_sum (ρ : Fock ι) (hρ : ρ.trace = 1) :
    ∑ E, prob ρ E = 1 := by
  have h (S : Finset (Finset ι)) :
      ∑ E ∈ S, prob ρ E = (∑ E ∈ S, ρ E E).re := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert E S hE ih => rw [sum_insert hE, sum_insert hE, ih]; rfl
  rw [h]
  exact congrArg Complex.re hρ

/-- Conversion from normal-ordered Wick moments to classical inclusion probabilities. -/
theorem inclusion (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ) (T : Finset ι) :
    (∑ E : Finset ι, (prob ρ E : ℂ) * (if T ⊆ E then 1 else 0)) =
    minorDet (covariance ρ) T := by
  have h := hw T.toList T.nodup_toList (Equiv.refl ι)
  simp only [Equiv.coe_refl, List.map_id, occupation_projector T.toList T.nodup_toList,
    Finset.toList_toFinset, Matrix.submatrix_id_id] at h
  rw [← h, Occupation, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, prob_cast ρ hρ]

#print axioms sign_norm
#print axioms sandwich
#print axioms occupation_projector
#print axioms prob_nonneg
#print axioms prob_cast
#print axioms prob_sum
#print axioms inclusion


/-- Expansion of one outcome's weight in its subset indicators. -/
theorem weight_expansion (u v : ι → ℂ) (E : Finset ι) :
    weight u v E = ∑ T : Finset ι, weight (u - v) v T *
      (if T ⊆ E then 1 else 0) := by
  rw [weight_prod]
  let f := fun i => if i ∈ E then (u - v) i else 0
  have h (i : ι) : (if i ∈ E then u i else v i) = f i + v i := by
    by_cases hi : i ∈ E <;> simp [hi, f]
  simp_rw [h]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold weight
  by_cases he : T ⊆ E
  · rw [ite_eq_left he, mul_one]
    exact congrArg (· * ∏ i ∈ Tᶜ, v i) (prod_congr rfl fun i hi => ite_eq_left (he hi))
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp he
    have h0 : ∏ j ∈ T, f j = 0 := prod_eq_zero hi (ite_eq_right hn)
    rw [h0, zero_mul, ite_eq_right (fun hT => hn (hT hi)), mul_zero]

/-- Division-free two-weight counting identity. Supports zero occupied or
vacant weights and singular covariance matrices. -/
theorem weighted_count (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ) (u v : ι → ℂ) :
    ∑ E : Finset ι, (prob ρ E : ℂ) * weight u v E =
    (diagonal v + diagonal (u - v) * covariance ρ).det := by
  rw [expand_det]
  simp_rw [weight_expansion u v, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← inclusion ρ hρ hw, Finset.mul_sum]
  exact sum_congr rfl fun E _ => mul_left_comm _ _ _

/-- Multivariate occupation statistics, specializing to Eq. (fcs). -/
theorem full_count (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ) (z : ι → ℂ) :
    ∑ E : Finset ι, (prob ρ E : ℂ) * ∏ i ∈ E, z i =
    (1 - covariance ρ + diagonal z * covariance ρ).det := by
  have h := weighted_count ρ hρ hw z (fun _ => 1)
  simp only [weight, Finset.prod_const_one, mul_one] at h
  rw [h]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Pi.sub_apply,
    Matrix.diagonal_one]
  ring

#print axioms weight_expansion
#print axioms weighted_count
#print axioms full_count


/-- Projection onto a set of modes. -/
def siteProj (A : Finset ι) : Matrix ι ι ℂ :=
  diagonal (fun i => if i ∈ A then 1 else 0)

/-- Particles in A. -/
def particles (A E : Finset ι) : ℕ := (E ∩ A).card

/-- Vacancies in B, expressed as the number of modes minus the particle count. -/
def holes (B E : Finset ι) : ℕ := B.card - particles B E

def charge (A E : Finset ι) : ℕ := particles A E + holes Aᶜ E

theorem particle_hole_weight (A E : Finset ι) (z y : ℂ) :
    weight (fun i => if i ∈ A then z else 1) (fun i => if i ∈ Aᶜ then y else 1) E =
    z ^ particles A E * y ^ holes Aᶜ E := by
  have h : Eᶜ ∩ Aᶜ = Aᶜ \ E := by
    ext i
    simp only [mem_inter, mem_compl, mem_sdiff, and_comm]
  simp only [weight, Finset.prod_ite_mem, Finset.prod_const, h, Finset.card_sdiff,
    particles, holes]

theorem signed_from_weights (C : Matrix ι ι ℂ) (p : Finset ι → ℂ)
    (hw : ∀ u v : ι → ℂ, ∑ E, p E * weight u v E =
      (diagonal v + diagonal (u - v) * C).det)
    (A : Finset ι) (z : ℂ) :
    (∑ E : Finset ι, p E *
      ((-1 : ℂ) ^ holes Aᶜ E * z ^ charge A E)) =
    ((siteProj Aᶜ - siteProj A) * (C - siteProj A) -
      z • (siteProj Aᶜ - C)).det := by
  have h := hw (fun i => if i ∈ A then z else 1)
    (fun i => if i ∈ Aᶜ then -z else 1)
  have hwgt (E : Finset ι) :
      weight (fun i => if i ∈ A then z else 1) (fun i => if i ∈ Aᶜ then -z else 1) E =
        (-1 : ℂ) ^ holes Aᶜ E * z ^ charge A E := by
    rw [particle_hole_weight, charge, pow_add, ← neg_one_mul z, mul_pow]
    ring
  simp_rw [hwgt] at h
  rw [h]
  congr 1
  simp only [siteProj, sub_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Pi.sub_apply, smul_eq_mul, mem_compl]
  by_cases hij : i = j
  · subst j
    by_cases ha : i ∈ A <;> simp [ha] <;> ring
  · by_cases ha : i ∈ A <;> simp [ha, hij] <;> ring

/-- Eq. (signed) to Eq. (pencil), with no division by z. -/
theorem signed_count (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ)
    (A : Finset ι) (z : ℂ) :
    (∑ E : Finset ι, (prob ρ E : ℂ) *
      ((-1 : ℂ) ^ holes Aᶜ E * z ^ charge A E)) =
    ((siteProj Aᶜ - siteProj A) * (covariance ρ - siteProj A) -
      z • (siteProj Aᶜ - covariance ρ)).det := by
  exact signed_from_weights _ _ (weighted_count ρ hρ hw) A z

#print axioms signed_from_weights

/-- Unsigned charge identity in Eq. (pair), taking z = t² in the paper. -/
theorem unsigned_count (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ)
    (A : Finset ι) (z : ℂ) :
    (∑ E : Finset ι, (prob ρ E : ℂ) * z ^ charge A E) =
    ((siteProj Aᶜ - siteProj A) *
      ((covariance ρ - siteProj A) + z • (siteProj Aᶜ - covariance ρ))).det := by
  have h := weighted_count ρ hρ hw (fun i => if i ∈ A then z else 1)
    (fun i => if i ∈ Aᶜ then z else 1)
  simp_rw [particle_hole_weight, ← pow_add] at h
  unfold charge
  rw [h]
  congr 1
  simp only [siteProj, sub_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Pi.sub_apply, smul_eq_mul, mem_compl]
  by_cases hij : i = j
  · subst j
    by_cases ha : i ∈ A <;> simp [ha] <;> ring
  · by_cases ha : i ∈ A <;> simp [ha, hij] <;> ring

#print axioms particle_hole_weight
#print axioms signed_count
#print axioms unsigned_count


theorem charge_zero (E F : Finset ι) : charge Eᶜ F = 0 ↔ F = E := by
  unfold charge holes particles
  rw [compl_compl, ← Finset.card_sdiff, ← Finset.sdiff_eq_inter_compl,
    Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subset.antisymm h.1 h.2, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩

theorem exact_cell (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ) (E : Finset ι) :
    (prob ρ E : ℂ) = (-1 : ℂ) ^ (Fintype.card ι - E.card) *
    (covariance ρ - siteProj Eᶜ).det := by
  have h := unsigned_count ρ hρ hw Eᶜ 0
  rw [Finset.sum_eq_single E, compl_compl, zero_smul, add_zero,
    Matrix.det_mul, (charge_zero E E).mpr rfl, pow_zero, mul_one] at h
  · rw [h]
    congr 1
    have hd : siteProj E - siteProj Eᶜ =
        diagonal (fun i => if i ∈ Eᶜ then (-1 : ℂ) else 1) := by
      unfold siteProj
      rw [Matrix.diagonal_sub]
      congr 1
      funext i
      by_cases hi : i ∈ E <;> simp [hi]
    rw [hd, Matrix.det_diagonal, Fintype.prod_ite_mem, Finset.prod_const,
      Finset.card_compl]
  · intro F _ hF
    rw [zero_pow (mt (charge_zero E F).mp hF), mul_zero]
  · simp

/-- The inclusion-exclusion coefficients for a single exact outcome. -/
theorem cell_weight (E T : Finset ι) :
    weight (fun i => if i ∈ Eᶜ then -1 else 1)
      (fun i => if i ∈ Eᶜ then 1 else 0) T =
    if E ⊆ T then (-1 : ℂ) ^ (T.card - E.card) else 0 := by
  unfold weight
  by_cases he : E ⊆ T
  · rw [ite_eq_left he, Finset.prod_ite_mem, Finset.prod_const,
      ← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_of_subset he]
    have h : ∏ i ∈ Tᶜ, (if i ∈ Eᶜ then (1 : ℂ) else 0) = 1 := by
      refine prod_eq_one fun i hi => ?_
      exact ite_eq_left (mem_compl.mpr fun hE => mem_compl.mp hi (he hE))
    rw [h, mul_one]
  · rw [ite_eq_right he]
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp he
    rw [prod_eq_zero (mem_compl.mpr hn) (show (if i ∈ Eᶜ then (1 : ℂ) else 0) = 0
      by simp [hi]), mul_zero]

theorem inclusion_exclusion (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ) (E : Finset ι) :
    (prob ρ E : ℂ) = ∑ T : Finset ι, if E ⊆ T then
        (-1 : ℂ) ^ (T.card - E.card) * minorDet (covariance ρ) T else 0 := by
  have h := unsigned_count ρ hρ hw Eᶜ 0
  rw [Finset.sum_eq_single E, compl_compl, zero_smul, add_zero,
    (charge_zero E E).mpr rfl, pow_zero, mul_one] at h
  · rw [h]
    have hm : (siteProj E - siteProj Eᶜ) * (covariance ρ - siteProj Eᶜ) =
        siteProj Eᶜ + diagonal (fun i => if i ∈ Eᶜ then -1 else 1) * covariance ρ := by
      simp only [siteProj, sub_mul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply, mem_compl]
      by_cases hi : i ∈ E <;> simp [hi]
      ring
    rw [hm, siteProj, expand_det]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [cell_weight]
    split <;> simp
  · intro F _ hF
    rw [zero_pow (mt (charge_zero E F).mp hF), mul_zero]
  · simp

#print axioms charge_zero
#print axioms exact_cell
#print axioms cell_weight
#print axioms inclusion_exclusion


/-- The exterior lift in ordered occupation coordinates. Matrix entries between
different particle sectors vanish. Within each sector they are ordered minors. -/
def exteriorLift (L : Matrix ι ι ℂ) : Fock ι :=
  Matrix.of fun D E =>
    if h : D.card = E.card then
      (L.submatrix (D.orderEmbOfFin h) (E.orderEmbOfFin rfl)).det
    else 0

theorem exterior_diagonal (L : Matrix ι ι ℂ) (E : Finset ι) :
    exteriorLift L E E = minorDet L E := by
  rw [exteriorLift, Matrix.of_apply, dite_eq_left rfl]
  have h (p : ι → Prop) [DecidablePred p] (e : Fin E.card ≃ {i // p i}) :
      (L.submatrix (fun i => (e i).val) (fun i => (e i).val)).det = detOfBlock L p :=
    Matrix.det_submatrix_equiv_self e (L.toSquareBlockProp p)
  exact h (· ∈ E) (E.orderIsoOfFin rfl).toEquiv

/-- Finite exterior trace identity in the occupation basis. -/
theorem exterior_trace (L : Matrix ι ι ℂ) :
    (exteriorLift L).trace = (1 + L).det := by
  have h := expand_det L (fun _ => 1) (fun _ => 1)
  simpa [Matrix.trace, exterior_diagonal, weight] using h.symm

/-- Matrix in Eq. (gauss) on the domain of invertibility of I-C. -/
def gaussian (C : Matrix ι ι ℂ) : Fock ι :=
  (1 - C).det • exteriorLift (C * (1 - C)⁻¹)

/-- Independent exterior-lift derivation of the occupation generating law.
No Wick assumption is used in this direction. -/
theorem gaussian_weighted (C : Matrix ι ι ℂ) (hC : IsUnit (1 - C).det) (u v : ι → ℂ) :
    ∑ E : Finset ι, gaussian C E E * weight u v E =
    (diagonal v + diagonal (u - v) * C).det := by
  calc
    _ = (diagonal v + diagonal u * (C * (1 - C)⁻¹)).det * (1 - C).det := by
      rw [expand_det, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [gaussian, Matrix.smul_apply, exterior_diagonal, smul_eq_mul]
      ring
    _ = _ := by
      rw [← Matrix.det_mul, add_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right,
        mul_sub, mul_one, sub_add_eq_add_sub, add_sub_assoc]
      · congr 1
        rw [← sub_mul, Matrix.diagonal_sub]
        rfl
      · exact hC

theorem gaussian_normalized (C : Matrix ι ι ℂ) (hC : IsUnit (1 - C).det) :
    (gaussian C).trace = 1 := by
  simpa [weight, Matrix.trace] using gaussian_weighted C hC (fun _ => 1) (fun _ => 1)

#print axioms exterior_diagonal
#print axioms exterior_trace
#print axioms gaussian_weighted
#print axioms gaussian_normalized


/-- For a positive contraction with invertible I-C, the one-body matrix in
the exterior lift is positive semidefinite. -/
theorem odds_psd (C : Matrix ι ι ℂ) (hc : C.PosSemidef)
    (hh : (1 - C).PosSemidef) (hi : IsUnit (1 - C).det) :
    (C * (1 - C)⁻¹).PosSemidef := by
  have hp := hh.inv.mul_mul_conjTranspose_same C
  rw [hc.isHermitian.eq] at hp
  have he := Matrix.nonsing_inv_mul_cancel_right (1 - C) C hi
  rw [mul_sub, mul_one] at he
  exact (sub_eq_iff_eq_add.mp he).symm ▸ hc.add hp

/-- Nonnegative occupation cells via the principal minors of the exterior lift.
This is a statement on the diagonal, not a spectral assertion on the entire lift. -/
theorem gaussian_cell_nonneg (C : Matrix ι ι ℂ) (hc : C.PosSemidef)
    (hh : (1 - C).PosSemidef) (hi : IsUnit (1 - C).det) (E : Finset ι) :
    0 ≤ gaussian C E E := by
  rw [gaussian, Matrix.smul_apply, smul_eq_mul, exterior_diagonal]
  apply mul_nonneg hh.det_nonneg
  have h (p : ι → Prop) [DecidablePred p] : 0 ≤ detOfBlock (C * (1 - C)⁻¹) p :=
    ((odds_psd C hc hh hi).submatrix (fun i : {i // p i} => i.val)).det_nonneg
  exact h (· ∈ E)

/-- The exterior-lift diagonals are genuine probabilities with the stated
counting determinant, without postulating Wick factorization. -/
theorem gaussian_law (C : Matrix ι ι ℂ) (hc : C.PosSemidef) (hh : (1 - C).PosDef) :
    (∀ E, 0 ≤ prob (gaussian C) E) ∧
    (∑ E, prob (gaussian C) E = 1) ∧
    ∀ u v : ι → ℂ, (∑ E, (prob (gaussian C) E : ℂ) * weight u v E) =
      (diagonal v + diagonal (u - v) * C).det := by
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp hh.isUnit
  have hp := gaussian_cell_nonneg C hc hh.posSemidef hi
  refine ⟨fun E => (Complex.nonneg_iff.mp (hp E)).1, prob_sum _ (gaussian_normalized C hi), ?_⟩
  intro u v
  rw [← gaussian_weighted C hi u v]
  refine sum_congr rfl fun E _ => ?_
  have h : (prob (gaussian C) E : ℂ) = gaussian C E E :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hp E)).2
  rw [h]

#print axioms odds_psd
#print axioms gaussian_cell_nonneg
#print axioms gaussian_law


/-- Derive diagonal Wick moments for the concrete exterior Gaussian operator,
including the complex normalized case. -/
theorem gaussian_occupation (C : Matrix ι ι ℂ) (hi : IsUnit (1 - C).det)
    (l : List ι) (hl : l.Nodup) :
    (gaussian C * ((annihilate l)ᴴ * annihilate l)).trace = minorDet C l.toFinset := by
  let T := l.toFinset
  let v := fun i => if i ∈ T then (0 : ℂ) else 1
  let u := fun _ : ι => (1 : ℂ)
  have hg := gaussian_weighted C hi u v
  have hm : diagonal v + diagonal (u - v) * C = padded C T := by
    ext i j
    by_cases hi : i ∈ T <;>
      simp [padded, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply, hi, v, u]
  have hw (E : Finset ι) : weight u v E = if T ⊆ E then 1 else 0 := by
    simp only [weight, u, Finset.prod_const_one, one_mul]
    by_cases he : T ⊆ E
    · rw [ite_eq_left he]
      exact Finset.prod_eq_one fun i hi => ite_eq_right (fun h => mem_compl.mp hi (he h))
    · rw [ite_eq_right he]
      obtain ⟨i, ht, hn⟩ := Finset.not_subset.mp he
      exact Finset.prod_eq_zero (mem_compl.mpr hn) (ite_eq_left ht)
  rw [hm, padded_det] at hg
  simp_rw [hw] at hg
  rw [occupation_projector l hl, Occupation, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  exact hg

#print axioms gaussian_occupation


/-- The row-choice formula extends the interior occupation probabilities to
boundary covariance matrices by an explicit finite determinant. -/
def cell (C : Matrix ι ι ℂ) (E : Finset ι) : ℂ := (rowChoice C (1 - C) E).det

theorem gaussian_cell (C : Matrix ι ι ℂ) (hi : IsUnit (1 - C).det) (E : Finset ι) :
    gaussian C E E = cell C E := by
  rw [gaussian, Matrix.smul_apply, smul_eq_mul, exterior_diagonal, ← padded_det, mul_comm,
    ← Matrix.det_mul, cell]
  congr 1
  ext i j
  rw [rowChoice, Matrix.of_apply]
  by_cases he : i ∈ E
  · rw [ite_eq_left he]
    calc
      _ = ((C * (1 - C)⁻¹) * (1 - C)) i j := by
        simp only [Matrix.mul_apply, padded, Matrix.of_apply, he, ite_true]
      _ = _ := by rw [Matrix.nonsing_inv_mul_cancel_right _ C hi]
  · rw [ite_eq_right he]
    calc
      _ = ((1 : Matrix ι ι ℂ) * (1 - C)) i j := by
        simp only [Matrix.mul_apply, padded, Matrix.of_apply, he, ite_false]
      _ = _ := by rw [one_mul]

theorem cell_weighted (C : Matrix ι ι ℂ) (u v : ι → ℂ) :
    ∑ E, cell C E * weight u v E =
      (diagonal v + diagonal (u - v) * C).det := by
  have h := expand_rows C (1 - C) u v
  rw [mul_sub, mul_one, sub_add_eq_add_sub, add_sub_assoc, ← sub_mul,
    Matrix.diagonal_sub] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun E _ => mul_comm _ _

theorem cell_sum (C : Matrix ι ι ℂ) : ∑ E, cell C E = 1 := by
  simpa [weight] using cell_weighted C (fun _ => 1) (fun _ => 1)

theorem cell_signed (C : Matrix ι ι ℂ) (A : Finset ι) (z : ℂ) :
    (∑ E : Finset ι, cell C E * ((-1 : ℂ) ^ holes Aᶜ E * z ^ charge A E)) =
    ((siteProj Aᶜ - siteProj A) * (C - siteProj A) - z • (siteProj Aᶜ - C)).det :=
  signed_from_weights C _ (cell_weighted C) A z

#print axioms gaussian_cell
#print axioms cell_weighted
#print axioms cell_sum
#print axioms cell_signed


open Filter Topology

theorem cell_continuous (E : Finset ι) :
    Continuous (fun C : Matrix ι ι ℂ => cell C E) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  by_cases hi : i ∈ E
  · simp only [rowChoice, Matrix.of_apply, hi, ite_true]
    exact continuous_apply_apply i j
  · simp only [rowChoice, Matrix.of_apply, hi, ite_false, Matrix.sub_apply]
    exact continuous_const.sub (continuous_apply_apply i j)

/-- Boundary probabilities are nonnegative for every positive contraction.
Approximate C from below and take a limit only of finite determinants. -/
theorem cell_nonneg (C : Matrix ι ι ℂ) (hc : C.PosSemidef)
    (hh : (1 - C).PosSemidef) (E : Finset ι) : 0 ≤ cell C E := by
  let f := fun t : ℝ => (1 - t) • C
  have hf : Continuous f := (continuous_const.sub continuous_id).smul continuous_const
  have hz : f 0 = C := by simp [f]
  have ht := ((cell_continuous E).comp hf).continuousWithinAt
    (x := (0 : ℝ)) (s := Set.Ioi 0)
  change Tendsto (fun t => cell (f t) E) (𝓝[>] (0 : ℝ)) (𝓝 (cell (f 0) E)) at ht
  rw [hz] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t h
  have hco : (f t).PosSemidef := hc.smul (sub_nonneg.mpr h.2.le)
  have hho : (1 - f t).PosDef := by
    have hpos := (Matrix.PosDef.one (n := ι) (R := ℂ)).smul h.1
    have hsum := hpos.add_posSemidef (hh.smul (sub_nonneg.mpr h.2.le))
    rw [smul_sub, ← add_sub_assoc, ← add_smul, add_sub_cancel, one_smul] at hsum
    exact hsum
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp hho.isUnit
  rw [← gaussian_cell (f t) hi]
  exact gaussian_cell_nonneg _ hco hho.posSemidef hi E

/-- Probability law and signed polynomial from the covariance alone, including
singular endpoints. The probabilities agree with the concrete exterior-lift
diagonal wherever the latter is defined (gaussian_cell). -/
theorem contraction_law (C : Matrix ι ι ℂ) (hc : C.PosSemidef)
    (hh : (1 - C).PosSemidef) :
    (∀ E, 0 ≤ cell C E) ∧ (∑ E, cell C E = 1) ∧
    ∀ A : Finset ι, ∀ z : ℂ,
      (∑ E : Finset ι, cell C E * ((-1 : ℂ) ^ holes Aᶜ E * z ^ charge A E)) =
      ((siteProj Aᶜ - siteProj A) * (C - siteProj A) - z • (siteProj Aᶜ - C)).det :=
  ⟨cell_nonneg C hc hh, cell_sum C, cell_signed C⟩

#print axioms cell_continuous
#print axioms cell_nonneg
#print axioms contraction_law


/-- Every Wick state's actual Born cells agree with the determinant law.
No spectral interior assumption. -/
theorem born_eq_cell (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ) (E : Finset ι) :
    (prob ρ E : ℂ) = cell (covariance ρ) E := by
  have he : (siteProj E - siteProj Eᶜ) * (covariance ρ - siteProj Eᶜ) =
      rowChoice (covariance ρ) (1 - covariance ρ) E := by
    simp only [siteProj, sub_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Matrix.one_apply, mem_compl, rowChoice, Matrix.of_apply]
    by_cases hi : i ∈ E <;> simp [hi]
  have h := unsigned_count ρ hρ hw Eᶜ 0
  rw [Finset.sum_eq_single E, compl_compl, zero_smul, add_zero,
    (charge_zero E E).mpr rfl, pow_zero, mul_one, he] at h
  · exact h
  · intro F _ hF
    rw [zero_pow (mt (charge_zero E F).mp hF), mul_zero]
  · simp

/-- Agreement between the independently constructed Gaussian exterior
diagonal and the diagonal of any state with the same Wick covariance. -/
theorem born_eq_gaussian (ρ : Fock ι) (hρ : ρ.PosSemidef) (hw : Wick ρ)
    (hi : IsUnit (1 - covariance ρ).det) (E : Finset ι) :
    (prob ρ E : ℂ) = gaussian (covariance ρ) E E := by
  rw [born_eq_cell ρ hρ hw, gaussian_cell _ hi]

#print axioms born_eq_cell
#print axioms born_eq_gaussian

end FermionicFock
