import CycleContrast

/-! Principal minors and complete occupation contrasts for a single edge reversal.
Formal development assisted by Astra (OpenAI Codex). -/
noncomputable section
namespace OccupationCycle
open Matrix TinyGaussian FermionicFock Finset
open scoped ComplexOrder
variable {n : ℕ}

def toC (M : Matrix (Fin n) (Fin n) ℝ) := (algebraMap ℝ ℂ).mapMatrix M

def original (d : Fin n → ℝ) (t : ℝ) := toC (cycleLoaded d t)
def changed (d : Fin n → ℝ) (t : ℝ) (a : Fin n) :=
  toC (flipEdge (cycleLoaded d t) a (finRotate n a))

theorem padded_real (M : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    minorDet (toC M) S =
      ((rows (fun i => if i ∈ S then 1 else 0)
        (fun i => if i ∈ S then 0 else 1) M).det : ℂ) := by
  rw [← padded_det]
  change _ = (algebraMap ℝ ℂ) (Matrix.det (n := Fin n) _)
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (if i ∈ S then (M i j : ℂ) else (1 : Matrix (Fin n) (Fin n) ℂ) i j) =
    ((if i ∈ S then (1:ℝ) else 0)*M i j + (if i=j then (if i ∈ S then 0 else 1) else 0) : ℝ)
  by_cases he : i=j <;> try subst j
  all_goals by_cases hi : i ∈ S <;> simp_all

theorem proper (hn : 3 ≤ n) (d : Fin n → ℝ) (t : ℝ) (a : Fin n)
    (S : Finset (Fin n)) (hs : S ≠ univ) :
    minorDet (changed d t a) S = minorDet (original d t) S := by
  have hh : ∃ i : Fin n, i ∉ S := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  obtain ⟨i,hi⟩ := hh
  have h := det_contrast hn d (fun i => if i ∈ S then 1 else 0)
    (fun i => if i ∈ S then 0 else 1) t a
  rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),mul_zero,sub_eq_zero] at h
  rw [changed,original,padded_real,padded_real,h]

theorem cell_real (M : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    cell (toC M) S =
      ((rows (fun i => if i ∈ S then 1 else -1)
        (fun i => if i ∈ S then 0 else 1) M).det : ℂ) := by
  unfold cell
  change _ = (algebraMap ℝ ℂ) (Matrix.det (n := Fin n) _)
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (if i ∈ S then (M i j : ℂ) else (1 : Matrix (Fin n) (Fin n) ℂ) i j - M i j) =
    ((if i ∈ S then (1:ℝ) else -1)*M i j + (if i=j then (if i ∈ S then 0 else 1) else 0) : ℝ)
  by_cases he : i=j <;> try subst j
  all_goals by_cases hi : i ∈ S <;> simp_all <;> ring

theorem cell_contrast (hn : 3 ≤ n) (d : Fin n → ℝ) (t : ℝ) (a : Fin n)
    (S : Finset (Fin n)) :
    cell (changed d t a) S - cell (original d t) S =
      4*(t:ℂ)^n * (-1:ℂ)^(n-S.card) := by
  have h := det_contrast hn d (fun i => if i ∈ S then 1 else -1)
    (fun i => if i ∈ S then 0 else 1) t a
  have he : (∏ i, if i ∈ S then (1:ℝ) else -1) = (-1:ℝ)^(n-S.card) := by
    simp_rw [show ∀ i, (if i ∈ S then (1:ℝ) else -1) =
      (if i ∈ Sᶜ then -1 else 1) from fun i => by by_cases hi : i ∈ S <;> simp [hi]]
    rw [prod_ite_mem,prod_const,Finset.univ_inter,Finset.card_compl,Fintype.card_fin]
  rw [he] at h
  rw [changed,original,cell_real,cell_real,← Complex.ofReal_sub,h]
  push_cast
  rfl

theorem born_contrast (hn : 3 ≤ n) (d : Fin n → ℝ) (t : ℝ) (a : Fin n)
    (ρ σ : Fock (Fin n)) (hr : ρ.PosSemidef) (hs : σ.PosSemidef)
    (wr : Wick ρ) (ws : Wick σ) (cr : covariance ρ = changed d t a)
    (cs : covariance σ = original d t) (S : Finset (Fin n)) :
    prob ρ S - prob σ S = 4*t^n*(-1:ℝ)^(n-S.card) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, born_eq_cell ρ hr wr,born_eq_cell σ hs ws,cr,cs,cell_contrast hn]
  push_cast
  rfl

#print axioms padded_real
#print axioms proper
#print axioms cell_real
#print axioms cell_contrast
#print axioms born_contrast
end OccupationCycle
end
