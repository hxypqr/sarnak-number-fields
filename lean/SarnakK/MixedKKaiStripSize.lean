module

public import SarnakK.MixedKKaiGrowing
public import SarnakK.MixedKKaiWidth
public import SarnakK.KaiKStripResidue

/-!
# Large strip sums constrain the multiplicative directions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def stripTest (e : Coordinates K) (N : ℕ) (T : IdlK) (a b : 𝓞 K) (j : ℕ)
    (H : ℝ) (F : 𝓞 K → 𝓞 K → ℂ) :=
  ∑ u ∈ gramStrip e N a b T j (centredBox e H),
    F (quot T.absNorm (a*u)) (quot T.absNorm (b*u))

def LargeStrip (e : Coordinates K) (N : ℕ) (I T : IdlK) (a b : 𝓞 K) (C δ : ℝ)
    (F : 𝓞 K → 𝓞 K → ℂ) :=
  ∃ j, δ * (width N I)^dK < ‖stripTest e N T a b j (C*width N I) F‖

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

variable {F : 𝓞 K → 𝓞 K → ℂ} {C δ : ℝ}

theorem largeStrip_of_size {z : ℂ} (hi : I ≠ 0) (hd : 0 ≤ δ)
    (hz : δ < ‖z‖ * weight I / boxSize e N) : δ * (width N I)^dK < ‖z‖ := by
  apply lt_of_mul_lt_mul_right _ (positive_weight hi).le
  rw [mul_assoc,width_volume N hi]
  exact (mul_le_mul_of_nonneg_left (boxSize_lower e N) hd).trans_lt
    ((lt_div_iff₀ (boxSize_pos e N)).mp hz)

theorem strip_card (hF : ∀ x y, ‖F x y‖ ≤ 1)
    (hs : LargeStrip e N I T a b C δ F) :
    ∃ S ⊆ centredBox e (C*width N I), δ * (width N I)^dK < (S.card:ℝ) ∧
      ∀ u ∈ S, valid T u ∧ quot T.absNorm (a*u) ∈ centredBox e N ∧
        quot T.absNorm (b*u) ∈ centredBox e N := by
  obtain ⟨j,hj⟩ := hs
  let S := gramStrip e N a b T j (centredBox e (C*width N I))
  refine ⟨S,Finset.filter_subset _ _,hj.trans_le ?_,fun u hu => ?_⟩
  · unfold stripTest
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun u _ => hF _ _)).trans ?_)
    simp [S]
  obtain ⟨_,hv,hx,hy⟩ := Finset.mem_filter.mp hu
  exact ⟨hv.1,hx,hy⟩

theorem strip_product {x : 𝓞 K} (h : valid T u) (hx : x ∈ T) (φ : K →+* ℂ) :
    ‖φ (x:K)‖ * ‖φ (u:K)‖ =
      (T.absNorm:ℝ)*‖φ (quot T.absNorm (x*u):K)‖ := by
  have he := quot_mul (show (T.absNorm:𝓞 K) ∣ x*u by
    rw [mul_comm]
    exact (valid_iff _ _).mp h x hx)
  rw [← norm_mul,← map_mul]
  simp only [RingOfIntegers.coe_eq_algebraMap,← map_mul]
  conv_lhs => rw [← he]
  rw [map_mul,map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast]

theorem strip_location (e : Coordinates K) (hC : 0 ≤ C) (hl : 0 < L)
    {v w : ℝ} (hv : 0 < v) (hv' : v < 1) (hvw : v < w) :
    ∀ᶠ N : ℕ in atTop, ∀ {I T : IdlK} {S : Finset (𝓞 K)}, I ≠ 0 →
      (N:ℝ)^(1/4:ℝ) ≤ width N I → (T.absNorm:ℝ) ≤ L →
      S ⊆ centredBox e (C*width N I) → saving N v * (width N I)^dK < S.card →
      ∀ x ∈ T, (∀ u ∈ S, valid T u ∧ quot T.absNorm (x*u) ∈ centredBox e N) →
        x ∈ centredBox e (idealRadius I / saving N w) := by
  obtain ⟨M,hM,hm⟩ := centred_embedding_cap e
  obtain ⟨D,hD,hd⟩ := coordinates_cap e
  let A := 4*slabCost e C*L*M
  have hA : 0 < A := by have := slabCost_pos e hC; unfold A; positivity
  filter_upwards [saving_growing hv' (show (0:ℝ) < 1/4 by norm_num) (2*slabCost e C),
    saving_const hv hvw (D*A),eventually_ge_atTop 1] with N hg h₀ hn I T S hi hR ht hs hc x hx hu
  have hI := idealRadius_pos hi
  have hvN := saving_pos N v
  have hwN := saving_pos N w
  have hR₁ : 1 ≤ width N I := (Real.one_le_rpow
    (show (1:ℝ) ≤ N by exact_mod_cast hn) (by norm_num : (0:ℝ) ≤ 1/4)).trans hR
  have hR₂ := hg.trans (mul_le_mul_of_nonneg_left hR hvN.le)
  have hφ (φ : K →+* ℂ) : ‖φ (x:K)‖ ≤ A*idealRadius I/saving N v := by
    obtain ⟨u,hu',h₁⟩ := slab_large hR₁ hC hvN hR₂ hs hc φ
    obtain ⟨h₂,h₃⟩ := hu u hu'
    have hh : ‖φ (x:K)‖ * ‖φ (u:K)‖ ≤ L * (M*N) := by
      rw [strip_product h₂ hx]
      exact mul_le_mul ht (hm _ (by positivity) _ h₃ φ) (norm_nonneg _) hl.le
    have h₄ := mul_le_mul_of_nonneg_left h₁.le (norm_nonneg (φ (x:K)))
    have h₅ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*slabCost e C by
      have := slabCost_pos e hC; positivity)
    have h₆ : ‖φ (x:K)‖ * (saving N v * width N I) ≤ A*N := by
      refine h₄.trans ?_
      unfold A
      convert h₅ using 1 <;> ring
    rw [le_div_iff₀ hvN]
    apply le_of_mul_le_mul_right _ (width_pos hn hi)
    refine (le_of_eq (mul_assoc ..)).trans (h₆.trans_eq ?_)
    rw [width,mul_assoc A (idealRadius I),mul_div_cancel₀ _ hI.ne']
  have hm' := hd (show 0 ≤ A*idealRadius I/saving N v by positivity) x hφ
  rw [mem_centredBox]
  intro i
  refine ((mem_centredBox _ _ _).mp hm' i).trans (Nat.floor_mono ?_)
  rw [← mul_div_assoc,div_le_div_iff₀ hvN hwN]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left h₀ hI.le).trans_eq (by ring))

end SarnakK.PrimeClasses.Kai.Vaughan
