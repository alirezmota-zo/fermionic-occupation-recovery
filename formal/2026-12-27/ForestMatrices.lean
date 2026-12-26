import ForestGauge
import Mathlib.Tactic.Ring

/-! # Matrix consequences of the sign gauge
Diagonal conjugation and principal minors for symmetric matrices on a
forest. A bipartite forest admits at most one perfect matching.
Formalization assisted by Astra (OpenAI Codex). -/

noncomputable section
namespace OccupationForest
open SimpleGraph Matrix
open scoped Sym2
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem gauge_det (A : Matrix V V ℝ) (s : V → ℝ) (hs : ∀ i, s i * s i = 1) :
    (diagonal s * A * diagonal s).det = A.det := by
  rw [det_mul,det_mul,det_diagonal,mul_right_comm,← Finset.prod_mul_distrib]
  simp [hs]

theorem forest_conjugation {G : SimpleGraph V} (hG : G.IsAcyclic)
    (A B : Matrix V V ℝ) (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (hd : ∀ i, B i i = A i i) (hm : ∀ i j, |B i j| = |A i j|)
    (hs : ∀ i j, i ≠ j → A i j ≠ 0 → G.Adj i j) :
    ∃ g : V → ℝ, (∀ i, g i * g i = 1) ∧ B = diagonal g * A * diagonal g := by
  classical
  let w : Sym2 V → ℝ :=
    Sym2.lift ⟨fun i j => if B i j = A i j then 1 else -1, by
      intro i j
      dsimp only
      rw [ha i j,hb i j]⟩
  have hw (e : Sym2 V) (_ : e ∈ G.edgeSet) : w e * w e = 1 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [w,Sym2.lift_mk]
      split <;> simp
  obtain ⟨g,hg,hwg⟩ := (forest_iff_signings G).mp hG w hw
  refine ⟨g,hg,?_⟩
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_right_comm]
  by_cases hij : i = j
  · subst j
    rw [hg,one_mul,hd]
  by_cases hz : A i j = 0
  · have h := hm i j
    rw [hz,abs_zero,abs_eq_zero] at h
    rw [hz,h,mul_zero]
  rw [hwg i j (hs i j hij hz)]
  simp only [w,Sym2.lift_mk]
  split
  · rename_i h
    rw [one_mul,h]
  · rename_i h
    rw [neg_one_mul]
    exact (abs_eq_abs.mp (hm i j)).resolve_left h

theorem forest_det {G : SimpleGraph V} (hG : G.IsAcyclic)
    (A B : Matrix V V ℝ) (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (hd : ∀ i, B i i = A i i) (hm : ∀ i j, |B i j| = |A i j|)
    (hs : ∀ i j, i ≠ j → A i j ≠ 0 → G.Adj i j) :
    B.det = A.det := by
  obtain ⟨g,hg,h⟩ := forest_conjugation hG A B ha hb hd hm hs
  rw [h, gauge_det A g hg]

/-- Two perfect matchings of a bipartite forest would detect different
products of edge signs when one edge in their difference is reversed. -/
theorem unique_matching {G : SimpleGraph (V ⊕ V)} (hG : G.IsAcyclic)
    (p q : Equiv.Perm V)
    (hp : ∀ i, G.Adj (.inl (p i)) (.inr i))
    (hq : ∀ i, G.Adj (.inl (q i)) (.inr i)) :
    p = q := by
  classical
  ext i
  by_contra h
  let e : Sym2 (V ⊕ V) := s(Sum.inl (p i),Sum.inr i)
  let w := fun f : Sym2 (V ⊕ V) => if f = e then (-1:ℝ) else 1
  obtain ⟨g,_,hw⟩ := (forest_iff_signings G).mp hG w
    (by intro _ _; unfold w; split <;> simp)
  have pr (r : Equiv.Perm V) (hr : ∀ j, G.Adj (.inl (r j)) (.inr j)) :
      (∏ j, w s(Sum.inl (r j),Sum.inr j)) =
      (∏ j : V, g (.inl j)) * ∏ j : V, g (.inr j) := by
    simp_rw [fun j => (hw _ _ (hr j)).symm]
    rw [Finset.prod_mul_distrib,Equiv.prod_comp r (fun j => g (.inl j))]
  have hv := (pr p hp).trans (pr q hq).symm
  have hp' (j : V) : w s(Sum.inl (p j),Sum.inr j) = if j = i then -1 else 1 := by
    by_cases hj : j = i <;> simp [w,e,hj]
  have hq' (j : V) : w s(Sum.inl (q j),Sum.inr j) = 1 := by
    by_cases hj : j = i <;> simp [w,e,hj,Ne.symm h]
  simp_rw [hp',hq'] at hv
  simp at hv
  linarith

/-- Identical entry magnitudes on a common bipartite forest give identical
absolute determinants, including when no perfect matching exists. -/
theorem forest_bipartite_det {G : SimpleGraph (V ⊕ V)} (hG : G.IsAcyclic)
    (A B : Matrix V V ℝ) (hm : ∀ i j, |B i j| = |A i j|)
    (hs : ∀ i j, A i j ≠ 0 → G.Adj (.inl i) (.inr j)) :
    |B.det| = |A.det| := by
  classical
  let P (p : Equiv.Perm V) := ∀ i, G.Adj (.inl (p i)) (.inr i)
  obtain ⟨p,hp⟩ : ∃ p, ∀ q, P q → q = p := by
    by_cases h : ∃ p, P p
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun q hq => unique_matching hG q p hq hp⟩
    · exact ⟨1,fun q hq => (h ⟨q,hq⟩).elim⟩
  have formula (M : Matrix V V ℝ) (he : ∀ i j, |M i j| = |A i j|) :
      |M.det| = |((Equiv.Perm.sign p : ℤ) : ℝ)| * ∏ i, |A (p i) i| := by
    rw [det_apply',Finset.sum_eq_single p]
    · rw [abs_mul, Finset.abs_prod]
      simp_rw [he]
    · intro q _ hq
      have hzero : ∏ i, M (q i) i = 0 := by
        by_contra hn
        apply hq
        apply hp
        intro i
        apply hs
        intro hz
        have hz' := he (q i) i
        rw [hz,abs_zero,abs_eq_zero] at hz'
        exact hn (Finset.prod_eq_zero (Finset.mem_univ i) hz')
      rw [hzero,mul_zero]
    · simp
  exact (formula B hm).trans (formula A (fun _ _ => rfl)).symm

#print axioms forest_bipartite_det
#print axioms gauge_det
#print axioms forest_conjugation
#print axioms forest_det
#print axioms unique_matching
end OccupationForest
end
