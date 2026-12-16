module

public import SarnakK.PlaneKWWeight
public import SarnakK.RaisingBridgeEnlarge

/-!
# Moving one rationally approximated layer into the weight
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

open ColourMatrix ArchPeriod

theorem error_lip (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {P : MvPolynomial ι ℝ} {L B : ℝ},
      P.totalDegree ≤ s → 0 < L → 0 ≤ B → (∀ x, ‖x‖ ≤ L → |eval x P| ≤ B) →
      ∀ x y, ‖x‖ ≤ ((s:ℝ)+1)*L → ‖y‖ ≤ ((s:ℝ)+1)*L →
        |eval x P - eval y P| ≤ C₀*B/L * ‖x-y‖ := by
  obtain ⟨A,ha,h₁⟩ := polynomial_enlarge ι s
  obtain ⟨C₀,hc,h₂⟩ := polynomial_lip ι s
  let r := (s:ℝ)+1
  have hr : 1 ≤ r := by unfold r; simp
  have hr₀ := zero_lt_one.trans_le hr
  refine ⟨C₀*A*r^s,by positivity,?_⟩
  intro P L B hd hl hb h x y hx hy
  have hh := h₁ P hd 0 L B hl hb (by simpa only [Metric.mem_closedBall,dist_zero_right])
    r hr
  have h' := h₂ P hd 0 (r*L) (A*B*r^s) (by positivity) (by positivity) hh
    x (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx)
    y (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy)
  refine h'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [show C₀*(A*B*r^s) = C₀*A*r^s*B by ring]
  exact div_le_div_of_nonneg_left (by positivity) hl (le_mul_of_one_le_left hl.le hr)

theorem rational_split (e : Coordinates K) (P : MvPolynomial J ℝ) (Q : MvPolynomial J ℤ)
    {N : ℕ} (hn : 0 < N) (x : 𝓞 K) :
    wave (eval (rawTime e x) P) = rationalWave e Q N x *
      wave (eval (rawTime e x) (C (N:ℝ)*P-realPoly Q) / N) := by
  have he : rationalWave e Q N x = wave ((eval (e x) Q:ℝ)/N) := rfl
  rw [he,← wave_add,map_sub,map_mul,eval_C,realPoly_eval,
    show eval₂Hom (Int.castRingHom ℝ) (rawTime e x) Q = (eval (e x) Q:ℝ) from
      cast_eval Q (e x),← add_div,add_sub_cancel,mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr hn.ne')]

theorem slow_absorb (e : Coordinates K) (s : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {L D B D' : ℕ} {P : MvPolynomial J ℝ} {w : 𝓞 K → ℂ},
      0 < L → D*B ≤ D' → (D:ℝ)+C₀*B ≤ D' → P.totalDegree ≤ s+1 →
      Near (s+1) L B P → Slow e (s+1) L D w → Slow e s L D' (signal e P w) := by
  obtain ⟨A,ha,h⟩ := error_lip J (s+1)
  refine ⟨2*Real.pi*A,by positivity,?_⟩
  intro L D B D' P w hl hm hd hp hq hw
  obtain ⟨q,hq₀,hq',hlip⟩ := hw.lip
  obtain ⟨N,Q,hn,hn',hdq,hr⟩ := hq
  let R := C (N:ℝ)*P-realPoly Q
  have hrd : R.totalDegree ≤ s+1 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact hp))
    ((realPoly_degree _).trans hdq))
  have hr' := h hrd (Nat.cast_pos.mpr hl) (Nat.cast_nonneg B)
    (fun x hx => by simp only [R,map_sub,map_mul,eval_C]; exact hr x hx)
  refine ⟨hw.unit P,q*N,by positivity,(Nat.mul_le_mul hq' hn').trans hm,?_⟩
  intro x y hx hy hxy
  have hup : ((s:ℝ)+1)*L ≤ (((s+1:ℕ):ℝ)+1)*L := by gcongr; simp
  have hx' := hx.trans hup
  have hy' := hy.trans hup
  have hw' := hlip x y hx' hy' (label_dvd (dvd_mul_right q N) hxy)
  have he : rationalWave e Q N x = rationalWave e Q N y := by
    rw [rationalWave_key e Q hn,rationalWave_key e Q hn,
      polyResidue_period e Q hn x y (label_dvd (dvd_mul_left N q) hxy)]
  refine (product_lip (hw.bound x) (wave_norm _).le).trans ((add_le_add hw'
    (show _ ≤ 2*Real.pi*A*B/L * ‖rawTime e x-rawTime e y‖ from ?_)).trans ?_)
  · rw [rational_split e P Q hn x,rational_split e P Q hn y,he,← mul_sub,norm_mul,
      rationalWave,Circle.norm_coe,one_mul]
    refine (wave_lip _ _).trans ?_
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ _)]
    refine (mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _)
      (by exact_mod_cast hn : 1 ≤ (N:ℝ))).trans (hr' _ _ hx' hy')) (by positivity)).trans_eq ?_
    ring
  rw [← add_mul,← add_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by positivity)) (norm_nonneg _)

end SarnakK.PrimeTransfer.MarkGraph.Weyl
