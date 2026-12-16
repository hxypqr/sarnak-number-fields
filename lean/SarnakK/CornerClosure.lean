module

public import SarnakK.CornerReadout
public import SarnakK.HeckeBridgePhase

/-!
# Closure of the uniform corner criterion
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

variable {S U : Set (G → ℂ)}

theorem CornerFamily.mono (h : CornerFamily S n) (hsub : U ⊆ S) : CornerFamily U n := by
  intro u hu hp
  obtain ⟨m,hm,h⟩ := h u hu hp
  exact ⟨m,hm,fun i g hg => h i g (hsub hg)⟩

theorem CornerFamily.union (h : CornerFamily S n) (h' : CornerFamily U n) :
    CornerFamily (S ∪ U) n := by
  intro u hu hp
  obtain ⟨m,hm,ht⟩ := h u hu hp
  obtain ⟨m',hm',ht'⟩ := h' u hu hp
  refine ⟨_,hm.maximum hm',?_⟩
  intro i g hg
  rcases hg with h|h
  · exact (ht i g h).raise (le_max_left _ _)
  exact (ht' i g h).raise (le_max_right _ _)

theorem corner_constant (c : ℂ) (hc : ‖c‖ ≤ 1) (n : ℕ) :
    CornerFamily (G := G) {fun _ => c} n := by
  intro u hu hp
  refine ⟨_,Hecke.TowerBound.const 1,?_⟩
  rintro i g rfl
  exact ⟨fun _ => 0,fun _ => c,fun _ => hc,fun _ _ _ => by simp⟩

theorem corner_iUnion {ι : Type} {T : Finset ι} {W : ι → Set (G → ℂ)}
    (h : ∀ i ∈ T, ∃ k : ℕ, ∀ n ≥ k, CornerFamily (W i) n) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ n ≥ k, CornerFamily (⋃ i ∈ T, W i) n := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨2,le_rfl,?_⟩
    intro n _
    apply (corner_constant 0 (by simp) n).mono
    simp
  | @insert i T hi ih =>
    obtain ⟨a,ha⟩ := h i (mem_insert_self ..)
    obtain ⟨b,hb,hb'⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨max a b,hb.trans (le_max_right _ _),?_⟩
    intro n hn
    rw [Finset.set_biUnion_insert]
    exact (ha n ((le_max_left _ _).trans hn)).union (hb' n ((le_max_right _ _).trans hn))

theorem CornerTable.phase {g : G → ℂ} {m : ℕ} {δ : ℝ} {c : ℂ} (hc : ‖c‖ = 1)
    (h : CornerTable g n m δ) : CornerTable (fun x => c*g x) n m δ := by
  obtain ⟨π,v,hv,ht⟩ := h
  refine ⟨π,fun x => c*v x,fun x => by simpa [norm_mul,hc] using hv x,?_⟩
  intro x t he
  rw [← mul_sub,norm_mul,hc,one_mul]
  exact ht x t he

open NumberField PrimeTransfer Hecke
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem CornerFamily.phase {S : Set (𝓞 K → ℂ)} (h : CornerFamily S n) :
    CornerFamily (phaseHull S) n := by
  intro u hu hp
  obtain ⟨m,hm,ht⟩ := h u hu hp
  refine ⟨m,hm,?_⟩
  rintro i g ⟨c,hc,f,hf,hg⟩
  rw [show g = fun x => c*f x from funext hg]
  exact (ht i f hf).phase hc

end SarnakK.DifferenceLaw
