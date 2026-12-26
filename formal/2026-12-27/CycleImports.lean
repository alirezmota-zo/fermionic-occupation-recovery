import FermionicFock
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Push

/-! Permutation and determinant lemmas adapted from Ali Reza Motavalli's
pure-gaussian-marginal-reconstruction at d0ff01425e07007185694c210da2a86722d6e4a5.
This file collects TinyCycleClassification, CayleyCycleDet and the rotation
lemmas of CayleyFinCycle. Imports are restricted to the dependencies used here.
Formal adaptation assisted by Astra (OpenAI Codex). -/
namespace ScalarInverse
open Function
noncomputable section
variable {S : Type*}

/-- On a simple cyclic successor graph, a non-backtracking forward step
forces every orbit site to move forward. Here both the successor bijection
and its single orbit are explicit hypotheses; the proof is exact. -/
theorem forward_cycle_forced (c : Equiv.Perm S) (f : S→S) (hinj : Injective f)
    (hfixed : ∀ x,c x≠x) (h2 : ∀ x,c (c x)≠x)
    (hadj : ∀ x,f x=x ∨ f x=c x ∨ f x=c.symm x)
    (x : S) (hf : f x=c x) (hback : f (c x)≠x)
    (hreach : ∀ y,∃ n : ℕ,(c : S→S)^[n] x=y) : f= c := by
  have hnext : f (c x)=c (c x) := by
    rcases hadj (c x) with h|h|h
    · exact False.elim (hfixed x ((hinj (hf.trans h.symm)).symm))
    · exact h
    · exact False.elim (hback (h.trans (c.symm_apply_apply x)))
  have hstep (y:S) (h0 : f y=c y) (h1 : f (c y)=c (c y)) : f (c (c y))=c (c (c y)) := by
    rcases hadj (c (c y)) with h|h|h
    · exact False.elim (hfixed (c y) ((hinj (h1.trans h.symm)).symm))
    · exact h
    · have hh : f (c (c y))=c y := h.trans (c.symm_apply_apply (c y))
      exact False.elim (h2 y (hinj (hh.trans h0.symm)))
  have hi : ∀ n : ℕ, f ((c:S→S)^[n] x)=c ((c:S→S)^[n] x) ∧
      f (c ((c:S→S)^[n] x))=c (c ((c:S→S)^[n] x)) := by
    intro n
    induction n with
    | zero => exact ⟨hf,hnext⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨ih.2,hstep _ ih.1 ih.2⟩
  funext y
  obtain ⟨n,rfl⟩ := hreach y
  exact (hi n).1

/-- Every adjacent permutation on a simple cyclic graph consists solely
of fixed points and disjoint backtracks, or is the full oriented cycle
in one of the two directions. -/
theorem cycle_saturated_trichotomy (c : Equiv.Perm S) (f : S → S) (hinj : Injective f)
    (hfixed : ∀ x,c x≠x) (h2 : ∀ x,c (c x)≠x)
    (hadj : ∀ x,f x=x ∨ f x=c x ∨ f x=c.symm x)
    (hreach : ∀ x y,∃ n : ℕ,(c : S→S)^[n] x=y)
    (hrevr : ∀ x y,∃ n : ℕ,(c.symm : S→S)^[n] x=y) :
    (∀ x,f (f x)=x) ∨ f=c ∨ f=c.symm := by
  by_cases h : ∀ x,f (f x)=x
  · exact Or.inl h
  · push Not at h
    obtain ⟨x,hx⟩ := h
    rcases hadj x with hfx|hfx|hfx
    · exact False.elim (hx (by rw [hfx,hfx]))
    · exact Or.inr (Or.inl (forward_cycle_forced c f hinj hfixed h2 hadj x hfx (by simpa [hfx] using hx) (hreach x)))
    · have hfixed' : ∀ x,c.symm x≠x := by
        intro y h; exact hfixed y (by simpa using congrArg c h.symm)
      have h2' : ∀ x,c.symm (c.symm x)≠x := by
        intro y h
        have h' := congrArg (fun z=>c (c z)) h
        exact h2 y (by simpa using h'.symm)
      have hadj' : ∀ y,f y=y ∨ f y=c.symm y ∨ f y=c.symm.symm y := by
        intro y; simpa [or_comm] using hadj y
      exact Or.inr (Or.inr (forward_cycle_forced c.symm f hinj hfixed' h2' hadj' x hfx (by simpa [hfx] using hx) (hrevr x)))

#print axioms forward_cycle_forced
#print axioms cycle_saturated_trichotomy
end
end ScalarInverse

namespace TinyGaussian
open Matrix Finset Function
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def flipEdge (M : Matrix I I ℝ) (a b : I) : Matrix I I ℝ :=
  fun i j => if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then -M i j else M i j

def flipArrows (p : Equiv.Perm I) (a b : I) : Finset I :=
  univ.filter fun i => (p i=a ∧ i=b) ∨ (p i=b ∧ i=a)

theorem flip_product (M : Matrix I I ℝ) (a b : I) (p : Equiv.Perm I) :
    (∏ i, flipEdge M a b (p i) i) =
      (-1:ℝ)^(flipArrows p a b).card * ∏ i,M (p i) i := by
  calc
    _ = ∏ i, ((if (p i=a ∧ i=b) ∨ (p i=b ∧ i=a) then (-1:ℝ) else 1) * M (p i) i) := by
      apply prod_congr rfl
      intro i _
      simp [flipEdge]
    _ = _ := by
      rw [prod_mul_distrib, ←prod_filter, prod_const]
      rfl

theorem involutive_flip_card (p : Equiv.Perm I) (a b : I) (hab : a≠b)
    (hp : ∀ i,p (p i)=i) :
    (flipArrows p a b).card=0 ∨ (flipArrows p a b).card=2 := by
  by_cases h : p a=b
  · have hb : p b=a := by rw [←h,hp]
    have he : flipArrows p a b={a,b} := by
      ext i
      simp only [flipArrows,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro (⟨_,hi⟩|⟨_,hi⟩)
        · exact Or.inr hi
        · exact Or.inl hi
      · rintro (rfl|rfl)
        · exact Or.inr ⟨h,rfl⟩
        · exact Or.inl ⟨hb,rfl⟩
    right
    rw [he,card_insert_of_notMem (by simp [hab]),card_singleton]
  · have hb : p b≠a := fun he=>h (by rw [←he,hp])
    have he : flipArrows p a b=∅ := by
      ext i
      simp only [flipArrows,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro (⟨hp,hi⟩|⟨hp,hi⟩)
      · exact hb (by simpa [hi] using hp)
      · exact h (by simpa [hi] using hp)
    left
    simp [he]

theorem forward_flip_card (c : Equiv.Perm I) (a : I)
    (h2 : c (c a)≠a) :
    (flipArrows c a (c a)).card=1 := by
  have he : flipArrows c a (c a)={a} := by
    ext i
    simp only [flipArrows,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro (⟨h,hi⟩|⟨_,hi⟩)
      · exact False.elim (h2 (by simpa [hi] using h))
      · exact hi
    · rintro rfl
      exact Or.inr ⟨rfl,rfl⟩
  simp [he]

theorem reverse_flip_card (c : Equiv.Perm I) (a : I)
    (h2 : c (c a)≠a) :
    (flipArrows c.symm a (c a)).card=1 := by
  have he : flipArrows c.symm a (c a)={c a} := by
    ext i
    simp only [flipArrows,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro (⟨_,hi⟩|⟨h,hi⟩)
      · exact hi
      · exact False.elim (h2 (by simpa [hi] using (congrArg c h).symm))
    · rintro rfl
      exact Or.inl ⟨c.symm_apply_apply a,rfl⟩
  simp [he]

/-- All diagonal/backtrack terms cancel in an actual scalar determinant edge
reflection, while only the two oriented full cycle terms change sign. -/
theorem cycle_det_flip (M : Matrix I I ℝ) (c : Equiv.Perm I) (a : I)
    (hfixed : ∀ x,c x≠x) (h2 : ∀ x,c (c x)≠x)
    (hreach : ∀ x y,∃ n : ℕ,(c : I→I)^[n] x=y)
    (hrevr : ∀ x y,∃ n : ℕ,(c.symm : I→I)^[n] x=y)
    (hgraph : ∀ i j,M j i≠0 → j=i ∨ j=c i ∨ j=c.symm i) :
    (flipEdge M a (c a)).det-M.det =
      -2 * ((Equiv.Perm.sign c • ∏ i,M (c i) i) +
        (Equiv.Perm.sign c.symm • ∏ i,M (c.symm i) i)) := by
  classical
  have hne : c ≠ c.symm := by
    intro h
    exact h2 a (by rw [show c (c a)=c.symm (c a) from congrArg (fun p:Equiv.Perm I=>p (c a)) h];simp)
  have ht (p : Equiv.Perm I) :
      Equiv.Perm.sign p • (∏ i,flipEdge M a (c a) (p i) i) -
        Equiv.Perm.sign p • (∏ i,M (p i) i) =
      (if p=c ∨ p=c.symm then -2*(Equiv.Perm.sign p • ∏ i,M (p i) i) else 0) := by
    rw [flip_product]
    by_cases hpc : p=c
    · subst p
      simp only [forward_flip_card c a (h2 a),pow_one,neg_one_mul,smul_neg,
        true_or,ite_eq_left True.intro]
      ring
    · by_cases hpr : p=c.symm
      · subst p
        simp only [reverse_flip_card c a (h2 a),pow_one,neg_one_mul,smul_neg,
          or_true,ite_eq_left True.intro]
        ring
      · rw [ite_eq_right (not_or.mpr ⟨hpc,hpr⟩)]
        by_cases hn : (∏ i,M (p i) i)=0
        · rw [hn,mul_zero,smul_zero,sub_self]
        · have hadj : ∀ i,p i=i ∨ p i=c i ∨ p i=c.symm i := by
            intro i
            apply hgraph
            intro hz
            exact hn (prod_eq_zero (mem_univ i) hz)
          rcases ScalarInverse.cycle_saturated_trichotomy c p p.injective hfixed h2 hadj hreach hrevr with hi|hc|hr
          · rcases involutive_flip_card p a (c a) (Ne.symm (hfixed a)) hi with h|h
            · simp [h]
            · norm_num [h]
          · exact False.elim (hpc (Equiv.ext fun i => congrFun hc i))
          · exact False.elim (hpr (Equiv.ext fun i => congrFun hr i))
  rw [Matrix.det_apply,Matrix.det_apply,←sum_sub_distrib]
  simp_rw [ht]
  rw [←sum_filter]
  have he : (univ.filter fun p:Equiv.Perm I=>p=c ∨ p=c.symm)={c,c.symm} := by
    ext p
    simp
  rw [he,sum_insert (by simp [hne]),sum_singleton]
  ring

#print axioms cycle_det_flip
end
end TinyGaussian

namespace TinyGaussian
open Matrix Finset Function Equiv.Perm
noncomputable section

theorem rotate_fixed_free {n : ℕ} (hn : 2≤n) (x:Fin n) :
    finRotate n x ≠ x := by
  have hs : x ∈ Equiv.Perm.support (finRotate n) := by rw [support_finRotate_of_le hn]; simp
  exact Equiv.Perm.mem_support.mp hs

theorem rotate_no_backtrack {n : ℕ} (hn : 3≤n) (x:Fin n) :
    finRotate n (finRotate n x) ≠ x := by
  have hc := isCycle_finRotate_of_le (show 2≤n by omega)
  have hs := rotate_fixed_free (show 2≤n by omega) x
  intro h
  have H := hc.eq_swap_of_apply_apply_eq_self hs h
  have Hs := congrArg Equiv.Perm.support H
  rw [support_finRotate_of_le (show 2≤n by omega)] at Hs
  have hcard := congrArg Finset.card Hs
  rw [card_univ,Fintype.card_fin,card_support_swap hs.symm] at hcard
  omega

theorem rotate_reaches {n : ℕ} (hn : 2≤n) (x y:Fin n) :
    ∃ k : ℕ,(finRotate n : Fin n→Fin n)^[k] x=y := by
  obtain ⟨k,hk⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq
    (rotate_fixed_free hn x) (rotate_fixed_free hn y)
  refine ⟨k,?_⟩
  rw [←Equiv.Perm.coe_pow]
  exact hk

theorem rotate_reverse_reaches {n : ℕ} (hn : 2≤n) (x y:Fin n) :
    ∃ k : ℕ,((finRotate n).symm : Fin n→Fin n)^[k] x=y := by
  have hfree (a:Fin n) : (finRotate n).symm a≠a := by
    intro h
    apply rotate_fixed_free hn a
    calc
      finRotate n a = finRotate n ((finRotate n).symm a) := congrArg (finRotate n) h.symm
      _ = a := (finRotate n).apply_symm_apply a
  have hc : IsCycle (finRotate n).symm := (isCycle_finRotate_of_le hn).inv
  obtain ⟨k,hk⟩:=hc.exists_pow_eq (hfree x) (hfree y)
  refine ⟨k,?_⟩
  rw [←Equiv.Perm.coe_pow]
  exact hk

/-- Arbitrary diagonal plus a uniformly weighted scalar cycle. -/
def cycleLoaded {n:ℕ} (d : Fin n→ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i=j then d i else
    if i=finRotate n j ∨ i=(finRotate n).symm j then -t else 0


end
end TinyGaussian

#print axioms TinyGaussian.flip_product
#print axioms TinyGaussian.involutive_flip_card
#print axioms TinyGaussian.forward_flip_card
#print axioms TinyGaussian.reverse_flip_card
#print axioms TinyGaussian.rotate_fixed_free
#print axioms TinyGaussian.rotate_no_backtrack
#print axioms TinyGaussian.rotate_reaches
#print axioms TinyGaussian.rotate_reverse_reaches
