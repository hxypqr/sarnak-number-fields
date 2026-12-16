module

public import SarnakK.PrefixBridgeCover
public import SarnakK.RowBridgeLink
public import SarnakK.SeedBalance
public import SarnakK.UpperBox

/-!
# Uniform row links at both the composite and prime levels

The lower dictionary can be fixed before choosing the top scale.
A common enlargement D handles both the time window and the site
set. The ratio between the two normalized laws then depends only
on D and the degree of the number field.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory CellLaw Metric Hecke PrimeTransfer
open scoped Classical

theorem prefix_link_ratio {z H U R x J V B D : ℝ}
    (hz : 0 ≤ z) (hh : 0 ≤ H) (hu : 0 < U) (hr : 0 < R)
    (hx : 0 ≤ x) (hj : 0 ≤ J) (hv : 0 < V) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hm : x ≤ 2*z) (hk : J ≤ B*H) (hs : z*H ≤ V) (hl : z*R ≤ D*U) :
    U⁻¹ * (x^2 * J / V) ≤ (D*4*B) * R⁻¹ := by
  rw [← div_eq_inv_mul,← div_eq_mul_inv,div_le_div_iff₀ hu hr,div_mul_eq_mul_div,div_le_iff₀ hv]
  calc
    _ ≤ (2*z)^2 * (B*H) * R := by gcongr
    _ = (4*B)*(z*R)*(z*H) := by ring
    _ ≤ (4*B)*(D*U)*V := by gcongr
    _ = _ := by ring

theorem prefix_row_scale {d : ℕ} (hd : 0 < d) {N r : ℝ}
    (hn : 0 < N) (hr : 0 < r) (h : N^d / 2 ≤ r^d) : N ≤ 2*r := by
  have hl : (2:ℝ) ≤ 2^d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ d from hd)
  refine (pow_le_pow_iff_left₀ hn.le (by positivity) hd.ne').mp ?_
  rw [mul_pow]
  exact (show N^d ≤ 2*r^d by linarith).trans (mul_le_mul_of_nonneg_right hl (by positivity))

theorem prefix_row_sizes {d : ℕ} (hd : 0 < d) {C D k N Q n H r : ℝ}
    (hc : 0 ≤ C) (hd' : 6*C ≤ D) (hk : 0 ≤ k) (hn : 0 < N) (hq : 0 ≤ Q)
    (hn' : 0 ≤ n) (hr : 0 < r) (hm : N^d / 2 ≤ r^d)
    (hl : H ≤ Q^d) (hs : n^d ≤ 2^d * (N^d * H)) :
    C*n ≤ r*(D*Q) ∧ C*(3*N*k) ≤ r*(D*k) := by
  have hN := prefix_row_scale hd hn hr hm
  have h₁ : n ≤ 2*(N*Q) := by
    refine (pow_le_pow_iff_left₀ hn' (by positivity) hd.ne').mp ?_
    rw [mul_pow,mul_pow]
    exact hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity))
  constructor
  · calc
      _ ≤ C * (2*(2*r*Q)) := by gcongr; exact h₁.trans (by gcongr)
      _ = r*(4*C*Q) := by ring
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ C*(3*(2*r)*k) := by gcongr
      _ = r*(6*C*k) := by ring
      _ ≤ _ := by gcongr

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem prefix_lower_count (e : Coordinates K) {D Q H : ℝ}
    (hd : 1 ≤ D) (hq : 1 ≤ Q) (hh : Q^dK ≤ 2^dK * H) :
    (Fintype.card ↥(centredBox e (D*Q)) : ℝ) ≤ (6*D)^dK * H := by
  rw [Fintype.card_coe,centredBox_card]
  push_cast
  have h₁ := one_le_mul_of_one_le_of_one_le hd hq
  have h₂ := Nat.floor_le (zero_le_one.trans h₁)
  calc
    _ ≤ (3*D*Q)^dK := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (3*D)^dK * Q^dK := mul_pow _ _ _
    _ ≤ (3*D)^dK * (2^dK * H) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow]; ring_nf

def prefixRowPrice (d D : ℕ) : ℝ := (D : ℝ)^d * 4 * (6*D : ℝ)^d

theorem prefix_time_ratio {d : ℕ} {S : ℝ} (hS : 0 ≤ S) (D N k : ℕ) :
    (N : ℝ)^d * ((2*S)^d * ((D*k : ℕ) : ℝ)^d) ≤
      (D : ℝ)^d * ((2*S)^d * ((3*N*k : ℕ) : ℝ)^d) := by
  push_cast
  rw [← mul_pow,← mul_pow,← mul_pow,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith only [show 0 ≤ (D : ℝ)*N*k*S by positivity]

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    (L : UpperBox e Ω R U A) {N k D Q n : ℕ} {H C : ℝ} {m : Ideal (𝓞 K)}
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem UpperBox.prefix_link_weight (hR : Tendsto R (U : Filter ℕ) atTop)
    (hN : 0 < N) (hk : 0 < k) (hd : 0 < D) (hh : 1 ≤ H)
    (hq : H ≤ (Q : ℝ)^dK) (hQ : (Q : ℝ)^dK ≤ 2^dK * H)
    (hs : (N : ℝ)^dK * H ≤ (n : ℝ)^dK)
    (hm : (Ideal.absNorm m : ℝ) ≤ 2 * (N : ℝ)^dK) :
    ((L.law (3*N*k) : Measure Y).real Set.univ)⁻¹ *
      ((Ideal.absNorm m : ℝ)^2 * Fintype.card ↥(centredBox e ((D : ℝ)*Q)) /
        Fintype.card ↥(cube e n)) ≤
    prefixRowPrice dK D * ((L.law (D*k) : Measure Y).real Set.univ)⁻¹ := by
  have h₁ : 0 < 3*N*k := by positivity
  have h₂ : 0 < D*k := by positivity
  have h₃ : 1 ≤ (Q : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (Nat.cast_nonneg _) (show 0 < dK from Module.finrank_pos).ne').mp ?_
    rw [one_pow]
    exact hh.trans hq
  have h₄ : 0 < L.B := L.pos
  have h₅ : 0 < (n : ℝ)^dK :=
    (mul_pos (by positivity : 0 < (N : ℝ)^dK) (zero_lt_one.trans_le hh)).trans_le hs
  have hD : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D from hd)
  rw [Fintype.card_coe (cube e n),card_cube,Nat.cast_pow,L.mass hR h₁,L.mass hR h₂]
  exact prefix_link_ratio (by positivity) (zero_le_one.trans hh) (by positivity) (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h₅ (by positivity) (by positivity) hm
    (prefix_lower_count e hD h₃ hQ) hs (prefix_time_ratio L.pos.le D N k)

set_option maxHeartbeats 1500000 in
theorem UpperBox.prefix_row_link (hR : Tendsto R (U : Filter ℕ) atTop)
    (hN : 0 < N) (hk : 0 < k) (hd : 0 < D) (hh : 1 ≤ H)
    (hq : H ≤ (Q : ℝ)^dK) (hQ : (Q : ℝ)^dK ≤ 2^dK * H)
    (hs : (N : ℝ)^dK * H ≤ (n : ℝ)^dK) (hs' : (n : ℝ)^dK ≤ 2^dK * ((N : ℝ)^dK * H))
    (hc : 0 < C) (hD : 6*C ≤ D)
    (hbal : ∀ x : 𝓞 K, x ≠ 0 → ∃ (η : (𝓞 K)ˣ) (r : ℝ),
      0 < r ∧ r ^ dK = (Ideal.absNorm (Ideal.span {x}) : ℝ) ∧
      ‖timeMul e ((η : 𝓞 K)*x)‖ ≤ C*r ∧
      ∀ v, r * ‖v‖ ≤ C * ‖timeMul e ((η : 𝓞 K)*x) v‖)
    (hgen : ∃ x : 𝓞 K, Ideal.span {x} = m)
    (hl : (N : ℝ)^dK / 2 ≤ Ideal.absNorm m)
    (hu : (Ideal.absNorm m : ℝ) ≤ 2*(N : ℝ)^dK) :
    Nonempty (RowLink e
      (closedBall (0 : V) (L.B * ((3*N*k : ℕ) : ℝ)))
      (closedBall (0 : V) (L.B * ((D*k : ℕ) : ℝ)))
      (L.law (3*N*k) : Measure Y) (L.law (D*k) : Measure Y)
      (Subtype.val : ↥(cube e n) → 𝓞 K)
      (Subtype.val : ↥(centredBox e ((D : ℝ)*Q)) → 𝓞 K) (prefixRowPrice dK D) m) := by
  obtain ⟨x,hx⟩ := hgen
  have hp : 0 < (Ideal.absNorm m : ℝ) := lt_of_lt_of_le (by positivity) hl
  have hx' : x ≠ 0 := by
    intro h
    rw [← hx,h,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.absNorm_bot,Nat.cast_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨η,r,hr,hr',_,h⟩ := hbal x hx'
  rw [hx] at hr'
  have ha : (η : 𝓞 K) * x ≠ 0 := mul_ne_zero η.ne_zero hx'
  have hg := (Ideal.span_singleton_mul_left_unit η.isUnit x).trans hx
  obtain ⟨hsite,htime⟩ := prefix_row_sizes Module.finrank_pos hc.le hD
    (Nat.cast_nonneg k) (Nat.cast_pos.mpr hN) (Nat.cast_nonneg Q) (Nat.cast_nonneg n)
    hr (hr' ▸ hl) hq hs'
  obtain ⟨f⟩ := prefix_row_enclosed ha hg (Subtype.val : ↥(cube e n) → 𝓞 K)
    hr hc.le (by positivity) h (prefix_cube_diameter e) hsite
  refine ⟨⟨_,f,prefix_link_inside hr hc.le h ?_,
    L.prefix_link_weight hR hN hk hd hh hq hQ hs hu⟩⟩
  push_cast
  linarith only [mul_le_mul_of_nonneg_left htime L.pos.le]

end SarnakK.OrdinaryLaw
