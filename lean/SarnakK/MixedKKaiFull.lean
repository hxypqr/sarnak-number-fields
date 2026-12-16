module

public import SarnakK.MixedKKaiPlain
public import SarnakK.MixedKKaiOrder

/-!
# Fixed-basis full-box savings suffice for the prime estimates in all bases

One extra logarithmic power absorbs the constants from the coarse
partition and the change in cube normalization. At order one we first
pass to the order-two norm.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


theorem raw_cost {V C N L : ℝ} (hV : 0 < V) (hN : 0 < N)
    (hL : 1 ≤ L) (hc : C/V ≤ L) (k A t d : ℕ) :
    C * (N^d * (L^k)^t / L^((k+A)*t+1)) ≤ ((L^A)⁻¹)^t * (V*N^d) := by
  have h := (div_le_iff₀ hV).mp hc
  have hl := zero_lt_one.trans_le hL
  rw [Nat.add_mul,pow_succ,pow_add,pow_mul,pow_mul,inv_pow]
  field_simp
  linarith

variable (e b : Coordinates K) {c : ℕ} (hc : 0 < c)
    (hencl : ∀ N : ℕ, centredBox e N ⊆ centredBox b (↑(c*N):ℝ))
    (Q : ℕ → ℕ) (hQ : ∀ᶠ N : ℕ in atTop, Q N ≤ N)
    (hU : ∀ r : ℕ, 1 ≤ r → ∀ A : ℕ, ∀ᶠ N : ℕ in atTop,
      boxUniformity (centredBox b (↑(c*N):ℝ)) r
        (fun x => principalMangoldt x - primeModel K (Q N) x) ≤
        (Real.log (N:ℝ)^A)⁻¹)

include hc hencl hQ hU in
theorem transport_high
    {m : ℕ} (hm : 2 ≤ m) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, boxUniformity (centredBox e N) m (fun x => principalMangoldt x - primeModel K (Q N) x) ≤
      (Real.log (N:ℝ)^A)⁻¹ := by
  obtain ⟨k,hk⟩ := ambient_size b hc Q hQ
  let p := (k+A)*2^m+1
  let D := dK*(m+1)
  let V := halfVolume dK m
  let C := coarseCost dK m c
  have hV : 0 < V := halfVolume_pos _ _
  have hr : 1 ≤ 2^m-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  filter_upwards [hk,cubes_lower e m,cutoff_room p,cutoff_le,
    logN_tendsto.eventually (eventually_ge_atTop (C/V)),
    logN_tendsto.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,
    hU _ hr (p*(dK*2+1))] with N hf hl hd hq hc' hL hN hu
  have h₁ : 1 ≤ Real.log (N:ℝ) := hL
  have h₂ : Real.log (N:ℝ)^p ≤ N := hd.1.trans (by exact_mod_cast hq)
  rw [pow_mul] at hu
  have h₃ := coarse_bound hm e b hc (hencl N) (fun x => principalMangoldt x - primeModel K (Q N) x)
    (one_le_pow₀ h₁) hf (one_le_pow₀ h₁) h₂ hu
  have hn : 0 < (N:ℝ) := by positivity
  have ht : 0 < ((cubesIn (centredBox e N) m).card:ℝ) :=
    (show 0 < V*(N:ℝ)^D by positivity).trans_le hl
  have hp := zero_lt_one.trans_le h₁
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^m ≠ 0) (by positivity)
  rw [boxUniformity_pow _ (by omega : 0 < m),div_le_iff₀ ht]
  exact h₃.trans ((raw_cost hV hn h₁ hc' k A (2^m) D).trans
    (mul_le_mul_of_nonneg_left hl (by positivity)))

include hc hencl hQ hU in
theorem transport_box :
    BoxSaving e (fun N => primeModel K (Q N)) := by
  intro r hr A _
  rcases eq_or_lt_of_le hr with hr'|hr'
  · subst r
    obtain ⟨W,hW,h₀⟩ := order_one e
    refine ⟨W,hW,?_⟩
    filter_upwards [h₀,transport_high e b hc hencl Q hQ hU (le_refl 2) A] with N h₁ h₂
    rw [div_eq_mul_inv]
    exact (h₁ (fun x => principalMangoldt x - primeModel K (Q N) x)).trans (mul_le_mul_of_nonneg_left h₂ hW.le)
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [transport_high e b hc hencl Q hQ hU hr' A] with N hN
  rw [one_div]
  exact hN

theorem FullSaving.cramer {b : Coordinates K} (h : FullSaving b) (e : Coordinates K) :
    CramerSaving e := by
  obtain ⟨c,hc,hencl⟩ := convex_enclosure e b
  exact transport_box e b hc (fun N => (hencl N).1) cutoff cutoff_le
    (fun _ hr A => h.ambient hr hc A)

theorem FullSaving.quantitative {b : Coordinates K} (h : FullSaving b) (e : Coordinates K) :
    QuantitativeKai e :=
  (h.cramer e).quantitative

end SarnakK.PrimeClasses.Kai
