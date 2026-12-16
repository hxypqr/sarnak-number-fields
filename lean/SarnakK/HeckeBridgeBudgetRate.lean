module

public import SarnakK.HeckeBridgeSupplyRate
public import SarnakK.TowerCutoffs
public import SarnakK.HeckeBridgeSelection

/-!
# The cost of band selection along a changing sequence of windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

theorem explicit_band_budget (A : BallSupply K) {C F τ c R : ℝ} {N m : ℕ}
    (_hC : 0 < C) (hF : 0 < F) (hτ : 0 < τ) (hc : 0 < c) (hR : 0 < R)
    (hm : 16*C*F / (c*τ^2) < (m:ℝ))
    (hN : ∀ k, N ≤ k → ∀ ℓ : ℕ, 2*ℓ ≤ k → ∀ j ∈ ({k,k-ℓ} : Finset ℕ),
      (A.T (2^j)).Nonempty ∧ c / ((k:ℝ)+1) ≤ realMass (A.T (2^j)) ∧
      realMass (A.T (2^j)) ≤ R / ((k:ℝ)+1) ∧ realMass (A.T (2^j)) ≤ 1) :
    A.BandBudget C F τ (τ^2 / (8*(R/c)*F)) (2^m) (N+1) := by
  let δ := τ^2 / (8*(R/c)*F)
  intro n b ℓ hn hb hℓ j hj s U
  let w (i : ℕ) := c / ((i : ℝ)+1)
  let W := ∑ i ∈ s, w i
  have hw (i : ℕ) : 0 < w i := by unfold w; positivity
  have hsum : c*((m : ℝ)/2) ≤ W := by
    have hs : Finset.Ico n (2^m*n) ⊆ s := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans_le hb⟩
    calc
      _ ≤ c * ∑ i ∈ Finset.Ico n (2^m*n), 1 / ((i : ℝ)+1) :=
        mul_le_mul_of_nonneg_left (dyadic_harmonic_Ico (by omega : 0 < n) m) hc.le
      _ = ∑ i ∈ Finset.Ico n (2^m*n), w i := by
        simp only [Finset.mul_sum,w,← mul_div_assoc,mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (hw i).le)
  refine ⟨w,(R/c)*W,fun i _ => (hw i).le,?_,?_,?_⟩
  · intro a i hi
    have hni := (Finset.mem_Ico.mp hi).1
    obtain ⟨_,hl,_,hu⟩ := hN i (by omega) ℓ (hℓ.trans hni) _ (hj a i hi)
    exact ⟨(hw i).trans_le hl,hu,hl⟩
  · intro a
    unfold W
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hni := (Finset.mem_Ico.mp hi).1
    refine (hN i (by omega) ℓ (hℓ.trans hni) _ (hj a i hi)).2.2.1.trans_eq ?_
    unfold w
    field_simp
  · have h₁ : 4*C*F < W*τ^2/2 := by
      linarith only [(div_lt_iff₀ (by positivity : 0 < c*τ^2)).mp hm,
        mul_le_mul_of_nonneg_right hsum (sq_nonneg τ)]
    have h₂ : 4*(δ*((R/c)*W)*F) = W*τ^2/2 := by
      unfold δ
      field_simp; ring
    change 4 * (1 * ((C + δ * (R/c*W)) * F)) < W*τ^2
    linarith only [h₁,h₂]

structure BandRate (H : ℕ → BallSupply K) (C F : ℝ) (τ δ : ℕ → ℝ)
    (D N : ℕ → ℕ) : Prop where
  wide : ∀ m, 1 < D m
  pos : ∀ m, 0 < δ m
  width : TowerBound D
  start : TowerBound N
  accuracy : RealTowerBound (fun m => (δ m)⁻¹)
  budget : ∀ m, (H m).BandBudget C F (τ m) (δ m) (D m) (N m)

variable {H : ℕ → BallSupply K} {A : BallSupply K}

theorem BallSupply.ControlledSupply.band_rate (h : BallSupply.ControlledSupply H)
    (hr : ∀ m, (H m).r ≤ A.r) {C F : ℝ} (hC : 0 < C) (hF : 0 < F)
    {τ : ℕ → ℝ} (hτ : ∀ m, 0 < τ m) (ht : RealTowerBound (fun m => (τ m)⁻¹)) :
    ∃ δ D N, BandRate H C F τ δ D N := by
  obtain ⟨c,R,hc,hR,hb,N,hN,hn⟩ := h.shifted hr
  let u (m : ℕ) := 16*C*F / (c m*(τ m)^2)
  let k (m : ℕ) := ⌈u m⌉₊+1
  have hk (m) : u m < (k m:ℝ) := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil (u m)).trans_lt (lt_add_one _)
  have ht' := ht.inv_power (fun m => (hτ m).le) 2
  have hu : RealTowerBound u :=
    (RealTowerBound.const _).div (hb.inv_product ht' (fun _ => by positivity))
      (fun m => by have := hc m; positivity)
  have hx := (RealTowerBound.const 8).mul ((RealTowerBound.const R).div hb
    (fun m => (hc m).le)) (fun m => by have := hc m; positivity)
  refine ⟨fun m => (τ m)^2/(8*(R/c m)*F),fun m => 2^(k m),fun m => N m+1,?_⟩
  refine ⟨fun m => one_lt_pow₀ (by decide) (Nat.succ_ne_zero _),
    fun m => by have := hτ m; have := hc m; positivity,
    (hu.ceil.add (.const 1)).exp,hN.add (.const 1),?_,
    fun m => explicit_band_budget (H m) hC hF (hτ m) (hc m) hR (hk m) (hn m)⟩
  exact ht'.inv_quotient (hx.mul (.const F) (fun _ => hF.le))
    (fun m => by have := hc m; positivity)

end SarnakK.Hecke
