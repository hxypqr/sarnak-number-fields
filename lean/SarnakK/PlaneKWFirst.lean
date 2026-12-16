module

public import SarnakK.PlaneKWLinear

/-!
# Top-coefficient estimates and the degree-one base case
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

open ColourMatrix

def TopEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ p : ℕ, ∀ᶠ D : ℕ in atTop, ∀ {L : ℕ} {P : MvPolynomial J ℝ} {w : 𝓞 K → ℂ},
    D^p ≤ L → P.totalDegree ≤ s → Slow e s L D w →
    (D:ℝ)⁻¹ < ‖mean e L (signal e P w)‖ →
    ∀ m : Powers J s, Hit L s (D^p) (P.coeff m.val)

theorem power_coordinate {ι : Type} {s : ℕ} (m : Powers ι (s+1)) :
    ∃ i : ι, ∃ b : Powers ι s, b.val + Finsupp.single i 1 = m.val := by
  have hp : m.val ≠ 0 := by
    rw [Ne,← Finsupp.degree_eq_zero_iff,m.property]
    omega
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hp
  have h₀ := degree_erase hi
  rw [m.property] at h₀
  refine ⟨i,⟨_,Nat.succ.inj h₀⟩,tsub_add_cancel_of_le ?_⟩
  exact Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))

theorem linear_price {a b : ℝ} {D q L k : ℕ}
    (hd : 4 ≤ D) (hk : k ≤ D) (hq : q ≤ D) (hl : 0 < L)
    (ha : 0 ≤ a) (hb : (D:ℝ)⁻¹ < b)
    (h : b*a ≤ (D:ℝ)/L*q+2*k*q/(L:ℝ)) : a*L ≤ ((D^4:ℕ):ℝ) := by
  have hd' : (4:ℝ) ≤ D := by exact_mod_cast hd
  have hD : 0 < (D:ℝ) := by linarith
  have h₁ := (inv_mul_le_iff₀ hD).mp ((mul_le_mul_of_nonneg_right hb.le ha).trans h)
  have h₂ : (q:ℝ) ≤ D := by exact_mod_cast hq
  have h₃ : (k:ℝ) ≤ D := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg L)).trans ?_
  rw [Nat.cast_pow,div_mul_eq_mul_div,← add_div,← mul_div_assoc,div_mul_cancel₀ _
    (Nat.cast_ne_zero.mpr hl.ne')]
  calc
    _ ≤ (D:ℝ)*((D:ℝ)*D+2*D*D) := by gcongr
    _ = (D:ℝ)^3*3 := by ring
    _ ≤ _ := by rw [pow_succ _ 3]; gcongr; linarith

theorem linear_top (e : Coordinates K) : TopEstimate e 1 := by
  refine ⟨4,?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop dK] with D hd hk
  intro L P w hl hp hw hb m
  obtain ⟨i,b,he⟩ := power_coordinate m
  rw [(Finsupp.degree_eq_zero_iff b.val).mp b.property,zero_add] at he
  obtain ⟨q,hq,hq',h⟩ := hw.lip
  have hD : D ≤ D^4 := Nat.le_self_pow (by decide) _
  have hqL := hq'.trans (hD.trans hl)
  have hL := hq.trans_le hqL
  have hu (x) (hx : x ∈ cube e L) :
      ‖w (x+offset e i q)-w x‖ ≤ (D:ℝ)/L*q := by
    have hx' := cube_raw e hx
    have ho := offset_norm e i q
    have hh : (q:ℝ) ≤ L := Nat.cast_le.mpr hqL
    have he' : reduceLabel K q (x+offset e i q) = reduceLabel K q x := by
      apply Ideal.Quotient.eq.mpr
      rw [add_sub_cancel_left]
      exact Ideal.mem_span_singleton.mpr (by rw [offset,nsmul_eq_mul]; exact dvd_mul_right _ _)
    have h' := h (x+offset e i q) x (by
      rw [map_add]
      exact (norm_add_le _ _).trans (by push_cast; linarith)) (by push_cast; linarith) he'
    rw [map_add,add_sub_cancel_left] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left ho (by positivity))
  obtain ⟨n,hn⟩ := near_integer ((q:ℝ)*P.coeff (Finsupp.single i 1))
  refine ⟨q,hq,hq'.trans hD,n,?_⟩
  rw [← he,pow_one]
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    (linear_price hd hk hq' hL (norm_nonneg _) hb (linear_error e i hL hqL hp hw hu))

end SarnakK.PrimeTransfer.MarkGraph.Weyl
