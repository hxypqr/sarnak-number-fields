module

public import SarnakK.PlaneKWTop
public import SarnakK.PlaneKWAbsorb
public import SarnakK.PlaneKWAssemble

/-!
# Weighted Weyl induction by successive homogeneous layers
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {s : ℕ} {e : Coordinates K}

theorem leading_approximation (h : Estimate e s) :
    ∃ k : ℕ, ∀ᶠ D : ℕ in atTop, ∀ {L : ℕ} {P : MvPolynomial J ℝ} {w : 𝓞 K → ℂ},
      D^k ≤ L → P.totalDegree ≤ s+1 → Slow e (s+1) L D w →
      (D:ℝ)⁻¹ < ‖mean e L (signal e P w)‖ →
      Near (s+1) L (D^k) (assemble (block (s+1) P)) := by
  obtain ⟨p,hp⟩ := top_of_estimate h
  let n := Fintype.card (Powers J (s+1))
  refine ⟨p*(n+1)+1,?_⟩
  filter_upwards [hp,eventually_ge_atTop (n+1)] with D htop hd
  intro L P w hl hP hw hb
  have hd' : 1 ≤ D := by omega
  have hpl : D^p ≤ L := (Nat.pow_le_pow_right hd'
    ((Nat.le_mul_of_pos_right p (by omega : 0 < n+1)).trans (Nat.le_succ _))).trans hl
  refine (near_assemble (one_le_pow₀ hd') (block (s+1) P) (htop hpl hP hw hb)).raise ?_
  rw [pow_succ' D (p*(n+1)),pow_mul]
  exact Nat.mul_le_mul_right _ hd

theorem absorb_price {D k : ℕ} {C₀ : ℝ} (hd : 2 ≤ D) (hc : C₀ ≤ D) :
    D*D^k ≤ D^(k+2) ∧ (D:ℝ)+C₀*((D^k:ℕ):ℝ) ≤ ((D^(k+2):ℕ):ℝ) := by
  have hD : (2:ℝ) ≤ D := by exact_mod_cast hd
  have h₁ : 1 ≤ (D:ℝ)^k := one_le_pow₀ (by linarith)
  constructor
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.cast_pow,Nat.cast_pow]
  calc
    _ ≤ (D:ℝ)*D^k + (D:ℝ)*D^k :=
      add_le_add (le_mul_of_one_le_right (by positivity) h₁)
        (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = 2*((D:ℝ)*D^k) := (two_mul _).symm
    _ ≤ (D:ℝ)*(D*D^k) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by rw [pow_succ' _ (k+1),pow_succ' _ k]

theorem estimate_succ (h : Estimate e s) : Estimate e (s+1) := by
  obtain ⟨k,htop⟩ := leading_approximation h
  obtain ⟨p,hi⟩ := h
  obtain ⟨C₀,_,hslow⟩ := slow_absorb e s
  let n := k+(k+2)*p+1
  refine ⟨n,?_⟩
  filter_upwards [htop,eventually_ge_atTop 2,(tendsto_pow_atTop
    (by omega : k+2 ≠ 0)).eventually hi,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C₀)] with D ht hd hlow hc
  intro L P w hl hp hw hb
  have hd' : 1 ≤ D := by omega
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  have ht' := ht ((Nat.pow_le_pow_right hd' (by unfold n; omega : k ≤ n)).trans hl) hp hw hb
  let U := assemble (block (s+1) P)
  have hu : U.totalDegree ≤ s+1 := (assemble_homogeneous _).totalDegree_le
  obtain ⟨h₁,h₂⟩ := absorb_price (k:=k) hd hc
  have hw' := hslow hl' h₁ h₂ hu ht' hw
  have he : signal e (P-U) (signal e U w) = signal e P w := by
    funext x
    rw [signal,signal,signal,map_sub,mul_assoc,← wave_add,add_sub_cancel]
  have hb' : (((D^(k+2):ℕ):ℝ))⁻¹ < ‖mean e L (signal e (P-U) (signal e U w))‖ := by
    rw [he]
    exact lt_of_le_of_lt (inv_anti₀ (by positivity)
      (Nat.cast_le.mpr (Nat.le_self_pow (by omega : k+2 ≠ 0) D))) hb
  have hl'' : (D^(k+2))^p ≤ L := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hd' (by unfold n; omega)).trans hl
  obtain ⟨N,Q,hN,hN',hQ,hg⟩ := hlow hl'' (lower_degree hp) hw' hb'
  have hg' : Near (s+1) L ((D^(k+2))^p) (P-U) := ⟨N,Q,hN,hN',hQ.trans (by omega),hg⟩
  have hh : Near (s+1) L (2*D^k*(D^(k+2))^p) (U+(P-U)) := ht'.add hg'
  rw [add_sub_cancel] at hh
  apply hh.raise
  unfold n
  rw [pow_succ' D (k+(k+2)*p),pow_add D k ((k+2)*p),pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)

theorem weighted_weyl (e : Coordinates K) (s : ℕ) : Estimate e s := by
  induction s with
  | zero =>
    refine ⟨0,Eventually.of_forall ?_⟩
    intro D L P w _ hp _ _
    rw [pow_zero]
    exact near_constant hp L
  | succ s ih => exact estimate_succ ih

end SarnakK.PrimeTransfer.MarkGraph.Weyl
