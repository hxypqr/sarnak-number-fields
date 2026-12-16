module

public import SarnakK.GramSelection
public import SarnakK.RaisingBridgeCost
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Selecting one pair of bands for all real tests

The four-family selection inequality is applied before choosing any
of the tests. Real coordinates embed isometrically into the complex
space, and each tested difference may itself be a signed finite
combination from the selected family.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open PrimeTransfer
open scoped Classical

variable {β α : Type} [Fintype β]
local notation "RealSpace" => EuclideanSpace ℝ β

def complexRow (x : RealSpace) : EuclideanSpace ℂ β := WithLp.toLp 2 fun i => (x i : ℂ)

theorem complexRow_norm (x : RealSpace) :
    ‖complexRow x‖^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(x i : ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem complexRow_pair (x y : RealSpace) :
    ‖inner ℂ (complexRow x) (complexRow y)‖ = |inner ℝ x y| := by
  have he : inner ℂ (complexRow x) (complexRow y) = (inner ℝ x y : ℂ) := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℂ (x i : ℂ) (y i : ℂ) = (inner ℝ (x i) (y i) : ℂ)
    rw [RCLike.inner_apply,RCLike.inner_apply,Complex.conj_ofReal,conj_trivial,
      Complex.ofReal_mul]
  rw [he,Complex.norm_real,Real.norm_eq_abs]

def GramBounds (s : Finset α) (A : Fin 4 → α → Set (EuclideanSpace ℝ β))
    (X : RealSpace) (τ : ℝ) : Prop :=
  ∃ (w : α → ℝ) (V : Fin 4 → α → ℝ) (C δ K M F : ℝ),
    0 ≤ C ∧ 0 ≤ δ ∧ 0 ≤ K ∧ 0 ≤ τ ∧
    (∀ i ∈ s, 0 ≤ w i) ∧ (∀ a, ∀ i ∈ s, 0 ≤ V a i) ∧
    (∀ a, ∀ i ∈ s, w i ≤ K * V a i) ∧ (∀ a, ∑ i ∈ s, V a i ≤ M) ∧
    ‖X‖^2 ≤ F ∧ (∀ a i, (A a i).Nonempty) ∧
    (∀ a, ∀ i ∈ s, ∀ x ∈ A a i, V a i * ‖x‖^2 ≤ C) ∧
    (∀ a, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ x ∈ A a i, ∀ y ∈ A a j, |inner ℝ x y| ≤ δ) ∧
    4 * (K * ((C + δ * M) * F)) < (∑ i ∈ s, w i) * τ^2

theorem GramBounds.select {s : Finset α} {A : Fin 4 → α → Set (EuclideanSpace ℝ β)}
    {X : RealSpace} {τ : ℝ} (h : GramBounds s A X τ) :
    ∃ i ∈ s, ∀ a, ∀ x ∈ A a i, |inner ℝ X x| ≤ τ := by
  obtain ⟨w,V,C,δ,K,M,F,hC,hδ,hK,hτ,hw,hV,hcomp,hM,hF,hne,hd,ho,hbudget⟩ := h
  obtain ⟨i,hi,hs⟩ := four_family_gram_selection (E := fun _ => EuclideanSpace ℂ β)
    s w V (fun _ => complexRow X) (fun a i => complexRow '' A a i)
    hC hδ hK hτ hw hV hcomp hM (fun _ => (complexRow_norm X).trans_le hF)
    (fun a i => (hne a i).image _) (by
      rintro a i hi _ ⟨x,hx,rfl⟩
      rw [complexRow_norm]
      exact hd a i hi x hx) (by
      rintro a i hi j hj hij _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [complexRow_pair]
      exact ho a i hi j hj hij x hx y hy) hbudget
  refine ⟨i,hi,fun a x hx => ?_⟩
  have hb := hs a (complexRow x) (Set.mem_image_of_mem _ hx)
  rw [complexRow_pair,real_inner_comm] at hb
  exact hb

theorem GramBounds.select_cost {s : Finset α}
    {A : Fin 4 → α → Set (EuclideanSpace ℝ β)} {X : RealSpace} {ε c : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (h : GramBounds s A X ((ε/2)/c)) :
    ∃ i ∈ s, ∀ a, ∀ x, WaveCost (A a i) c x → |inner ℝ X x| ≤ ε/2 := by
  obtain ⟨i,hi,hm⟩ := h.select
  refine ⟨i,hi,fun a x hx => ?_⟩
  refine (hx.testing (fun y => inner ℝ X y) (div_pos (half_pos hε) hc).le
    (inner_zero_right _) (fun r y => real_inner_smul_right _ _ _)
    (fun _ _ => inner_sub_right _ _ _) (hm a)).trans_eq ?_
  exact mul_div_cancel₀ _ hc.ne'

end SarnakK.WeightedDescent
