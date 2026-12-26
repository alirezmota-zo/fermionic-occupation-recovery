import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Diagonal sign gauges on finite forests
In a forest each edge is a bridge. Multiply the corresponding single-edge
gauges to obtain every signing. Conversely, if all signings can be
implemented, then each edge is a bridge. The matrix applications concern the signed-cycle argument
in the occupation manuscript. Formalization assisted by Astra (OpenAI Codex). -/

noncomputable section
namespace OccupationForest
open SimpleGraph Matrix
open scoped Sym2
variable {V : Type*} {G : SimpleGraph V}

theorem reachable_invariant {α : Type*} (f : V → α)
    (hf : ∀ i j, G.Adj i j → f i = f j)
    {a b : V} (h : G.Reachable a b) : f a = f b := by
  rw [reachable_eq_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hf _ _ h)

/-- A function on the vertices separating the endpoints of an edge, constant
on all other edges, certifies that the edge is a bridge. -/
theorem bridge_by_cut {α : Type*} (f : V → α) {i j : V}
    (hne : f i ≠ f j)
    (h : ∀ a b, G.Adj a b → s(a,b) ≠ s(i,j) → f a = f b) :
    G.IsBridge s(i,j) := by
  refine isBridge_iff.mpr fun hp => hne (reachable_invariant f ?_ hp)
  intro a b hab
  exact h a b (deleteEdges_adj.mp hab).1 (deleteEdges_adj.mp hab).2

def Gauge (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∃ g : V → ℝ, (∀ i, g i * g i = 1) ∧ ∀ i j, G.Adj i j → g i * g j = w s(i,j)

open scoped Classical in
theorem single_edge_gauge (hG : G.IsAcyclic) (w : Sym2 V → ℝ)
    (hw : ∀ e, e ∈ G.edgeSet → w e * w e = 1) (e : Sym2 V) :
    Gauge G (fun q => if q = e then w e else 1) := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    by_cases hij : G.Adj i j
    · have hn := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG hij)
      let H := G.deleteEdges {s(i,j)}
      let g := fun a => if H.Reachable i a then w s(i,j) else 1
      have hs (a : V) : g a * g a = 1 := by
        unfold g
        split
        · exact hw _ hij
        · exact one_mul _
      refine ⟨g,hs,?_⟩
      intro a b hab
      dsimp only
      by_cases he : s(a,b) = s(i,j)
      · have h₁ : g i = w s(i,j) := ite_eq_left (Reachable.refl _)
        have h₂ : g j = 1 := ite_eq_right hn
        rw [ite_eq_left he]
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [h₁,h₂]
      · have hr : H.Reachable a b := (deleteEdges_adj.mpr ⟨hab,he⟩).reachable
        have hi : H.Reachable i a ↔ H.Reachable i b :=
          ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
        have hg : g a = g b := by simp only [g,hi]
        rw [ite_eq_right he,hg,hs]
    · refine ⟨fun _ => 1,fun _ => one_mul _,?_⟩
      intro a b hab
      have he : s(a,b) ≠ s(i,j) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hij hab
        · exact hij hab.symm
      simp [he]

/-- An arbitrary edge signing has a vertex gauge exactly on forests. -/
theorem forest_iff_signings [Fintype V] (G : SimpleGraph V) :
    G.IsAcyclic ↔ ∀ w : Sym2 V → ℝ, (∀ e, e ∈ G.edgeSet → w e * w e = 1) → Gauge G w := by
  classical
  constructor
  · intro hG w hw
    have h := single_edge_gauge hG w hw
    unfold Gauge at h
    choose g hs hg using h
    refine ⟨fun a => ∏ e, g e a,?_,?_⟩
    · intro a
      rw [← Finset.prod_mul_distrib]
      simp [hs]
    · intro a b hab
      rw [← Finset.prod_mul_distrib]
      simp_rw [fun e => hg e a b hab]
      simp
  · intro h
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro i j hij
    let w := fun e : Sym2 V => if e = s(i,j) then (-1:ℝ) else 1
    obtain ⟨g,hs,hg⟩ := h w (by intro e _; unfold w; split <;> simp)
    refine bridge_by_cut g ?_ ?_
    · intro he
      have hv := hg i j hij
      simp [w,he,hs] at hv
      linarith
    · intro a b hab he
      have hv := hg a b hab
      rw [show w s(a,b) = 1 from ite_eq_right he] at hv
      calc
        g a = g a * (g b * g b) := by rw [hs,mul_one]
        _ = g b := by rw [← mul_assoc,hv,one_mul]

/-- Consecutive ranks provide an explicit acyclicity certificate. -/
theorem rank_forest (r : V → ℕ) (hr : Function.Injective r)
    (he : ∀ a b, G.Adj a b → r a + 1 = r b ∨ r b + 1 = r a) : G.IsAcyclic := by
  have bridge (i j : V) (hij : r i + 1 = r j) : G.IsBridge s(i,j) := by
    refine bridge_by_cut (fun a => r a ≤ r i) ?_ ?_
    · intro hh
      have hh' : r j ≤ r i := hh.mp le_rfl
      omega
    · intro a b hab hne
      have hstep := he a b hab
      apply propext
      constructor
      · intro ha
        by_contra hb
        exact hne (Sym2.eq_iff.mpr (Or.inl ⟨hr (by omega), hr (by omega)⟩))
      · intro hb
        by_contra ha
        exact hne (Sym2.eq_iff.mpr (Or.inr ⟨hr (by omega), hr (by omega)⟩))
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro i j hij
  rcases he i j hij with h|h
  · exact bridge i j h
  · rw [show s(i,j) = s(j,i) from Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)]
    exact bridge j i h

#print axioms rank_forest
#print axioms reachable_invariant
#print axioms bridge_by_cut
#print axioms single_edge_gauge
#print axioms forest_iff_signings
end OccupationForest
end
