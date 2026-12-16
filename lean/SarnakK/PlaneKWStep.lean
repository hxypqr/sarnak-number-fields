module

public import SarnakK.PlaneKWFirst

/-!
# Coefficient hits from the lower-degree weighted Weyl theorem
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {s h L D : ℕ} {e : Coordinates K}

theorem offset_shift (e : Coordinates K) (i : J) (a : ℕ) (P : MvPolynomial J ℝ)
    (x : 𝓞 K) :
    eval (rawTime e x) (shift i a P) = eval (rawTime e (x+offset e i a)) P := by
  rw [shift_eval,map_add,offset_raw,add_comm (rawTime e x)]
  refine congrArg (fun v : J → ℝ => eval (v + rawTime e x) P) ?_
  funext j
  simp [Pi.single_apply]

theorem difference_signal (e : Coordinates K) (i : J) (a b : ℕ)
    (P : MvPolynomial J ℝ) (w : 𝓞 K → ℂ) :
    signal e (shift i a P-shift i b P)
      (fun x => w (x+offset e i a)*conj (w (x+offset e i b))) =
      fun x => signal e P w (x+offset e i a)*conj (signal e P w (x+offset e i b)) := by
  funext x
  simp only [signal,map_sub,offset_shift,wave_sub,map_mul]
  ring

theorem short_offset (hd : 1 ≤ D) (hh : h*D^8 ≤ L) {a : ℕ} (ha : a ≤ D^4) :
    a*h ≤ L := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (ha.trans (Nat.pow_le_pow_right hd (by decide)))).trans hh

theorem difference_price {p C₀ : ℕ} (hc : C₀ ≤ D) (hs : s+1 ≤ D) :
    (C₀*(D^4)^p)*(D^4*(s+1)) ≤ D^(4*p+6) := by
  calc
    _ ≤ (D*(D^4)^p)*(D^4*D) := by gcongr
    _ = _ := by rw [pow_add D _ 6,pow_mul]; ring

set_option maxHeartbeats 1800000 in
theorem step_hits (he : Estimate e s) :
    ∃ p : ℕ, ∀ᶠ D : ℕ in atTop,
      ∀ {L : ℕ} {P : MvPolynomial J ℝ} {w : 𝓞 K → ℂ},
      D^p ≤ L → P.totalDegree ≤ s+1 → Slow e (s+1) L D w →
      (D:ℝ)⁻¹ < ‖mean e L (signal e P w)‖ →
      ∀ m : Powers J (s+1), ∀ h : ℕ, h*D^8 ≤ L →
        Hit L s (D^p) ((h:ℝ)*P.coeff m.val) := by
  obtain ⟨p,hi⟩ := he
  obtain ⟨C₀,_,hcoeff⟩ := near_coeff J s
  refine ⟨4*p+6,?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop dK,eventually_ge_atTop C₀,
    eventually_ge_atTop (s+1),(tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually hi] with D hd hk hc hs hi'
  intro L P w hl hp hw hb m h hh
  obtain ⟨i,b,hb'⟩ := power_coordinate m
  have hd' : 1 ≤ D := by omega
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  obtain ⟨a,ha,c,hc',hpair⟩ := correlate e i hl' hd hk (hw.unit P) hb hh
  rw [← difference_signal] at hpair
  have ha' := (offset_norm e i (a*h)).trans (Nat.cast_le.mpr (short_offset hd' hh ha.le))
  have hc'' := (offset_norm e i (c*h)).trans (Nat.cast_le.mpr
    (short_offset hd' hh (hc'.le.trans ha.le)))
  have hd₀ : 2*D ≤ D^4 :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ D)).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right hd' (by decide))
  have hs' := subtract_shift_degree hp i ((a*h:ℕ):ℝ) ((c*h:ℕ):ℝ)
  have hnear := hi' (by rw [← pow_mul]; exact (Nat.pow_le_pow_right hd' (by omega)).trans hl)
    hs' (hw.pair ha' hc'' hd₀) hpair
  have hh' := hcoeff hl' hs' hnear b
  have hz : ((a*h:ℕ):ℝ) - ((c*h:ℕ):ℝ) = ((a-c:ℕ):ℝ)*h := by
    rw [Nat.cast_sub hc'.le,Nat.cast_mul,Nat.cast_mul,sub_mul]
  let r := (a-c)*(b.val i+1)
  have hr : 0 < r := Nat.mul_pos (Nat.sub_pos_of_lt hc') (by omega)
  have hr' : r ≤ D^4*(s+1) := Nat.mul_le_mul ((Nat.sub_le a c).trans ha.le)
    (Nat.add_le_add_right ((Finsupp.le_degree i b.val).trans b.property.le) 1)
  rw [subtract_shift_top hp _ _ _ _ b.property,hb',hz] at hh'
  have hid : ((a-c:ℕ):ℝ)*h*P.coeff m.val*(b.val i+1:ℝ) = (r:ℝ)*((h:ℝ)*P.coeff m.val) := by
    unfold r
    push_cast
    ring
  rw [hid] at hh'
  exact (hh'.multiple hr hr').raise (difference_price hc hs)

end SarnakK.PrimeTransfer.MarkGraph.Weyl
