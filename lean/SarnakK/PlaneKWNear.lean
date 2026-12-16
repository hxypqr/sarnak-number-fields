module

public import SarnakK.PlaneKWHits
public import SarnakK.RowSignRational
public import SarnakK.RowSignUnit

/-!
# Rational polynomial approximation and its top coefficients
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {ι : Type} [Fintype ι] {s L A B : ℕ} {P Q : MvPolynomial ι ℝ}

def Near (s L A : ℕ) (P : MvPolynomial ι ℝ) : Prop :=
  ∃ (N : ℕ) (Q : MvPolynomial ι ℤ), 0 < N ∧ N ≤ A ∧ Q.totalDegree ≤ s ∧
    ∀ x : ι → ℝ, ‖x‖ ≤ L → |(N:ℝ)*eval x P - eval x (realPoly Q)| ≤ A

theorem Near.raise (h : Near s L A P) (hab : A ≤ B) : Near s L B P := by
  obtain ⟨N,Q,hN,hN',hd,hq⟩ := h
  exact ⟨N,Q,hN,hN'.trans hab,hd,fun x hx => (hq x hx).trans (Nat.cast_le.mpr hab)⟩

theorem Near.add (hp : Near s L A P) (hq : Near s L B Q) : Near s L (2*A*B) (P+Q) := by
  obtain ⟨m,p,hm,hm',hd,h₁⟩ := hp
  obtain ⟨n,q,hn,hn',hd',h₂⟩ := hq
  refine ⟨m*n,C (n:ℤ)*p+C (m:ℤ)*q,by positivity,?_,
    (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans ?_)
      ((totalDegree_mul ..).trans ?_)),?_⟩
  · exact Nat.mul_le_mul (hm'.trans (by omega)) hn'
  · simpa only [totalDegree_C,zero_add] using hd
  · simpa only [totalDegree_C,zero_add] using hd'
  intro x hx
  have he : ((m*n:ℕ):ℝ) * eval x (P+Q) - eval x (realPoly (C (n:ℤ)*p+C (m:ℤ)*q)) =
      (n:ℝ)*(m*eval x P-eval x (realPoly p)) + m*(n*eval x Q-eval x (realPoly q)) := by
    simp only [map_add,map_mul,realPoly,map_C,eval_C,Nat.cast_mul]
    change _ - ((n:ℝ) * _ + (m:ℝ) * _) = _
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _),
    abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ _)]
  refine (add_le_add (mul_le_mul (Nat.cast_le.mpr hn') (h₁ _ hx) (abs_nonneg _) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr hm') (h₂ _ hx) (abs_nonneg _) (by positivity))).trans_eq ?_
  push_cast
  ring

theorem near_constant (hp : P.totalDegree ≤ 0) (L : ℕ) : Near 0 L 1 P := by
  let y := P.coeff 0
  refine ⟨1,C ⌊y⌋,by decide,le_rfl,by rw [totalDegree_C],?_⟩
  intro x _
  have he : eval x P = y := by
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp),eval_C]
  rw [he,realPoly,map_C,eval_C,Nat.cast_one,one_mul]
  change |y-⌊y⌋| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
  linarith [Int.lt_floor_add_one y]

theorem near_coeff (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {P : MvPolynomial ι ℝ} {L A : ℕ}, 0 < L →
      P.totalDegree ≤ s → Near s L A P → ∀ m : Powers ι s, Hit L s (C*A) (P.coeff m.val) := by
  obtain ⟨C₀,hc,h⟩ := polynomial_top_bound ι s
  obtain ⟨C,hC⟩ := exists_nat_gt C₀
  have hc' : 0 < C := Nat.cast_pos.mp (hc.trans hC)
  refine ⟨C,hc',?_⟩
  intro P L A hl hp hn m
  obtain ⟨N,Q,hN,hN',hd,hq⟩ := hn
  let R := MvPolynomial.C (N:ℝ)*P-realPoly Q
  have hr : R.totalDegree ≤ s := (totalDegree_sub ..).trans
    (max_le ((totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using hp)) ((realPoly_degree Q).trans hd))
  have h' (x : ι → ℝ) (hx : x ∈ Metric.closedBall 0 (L:ℝ)) : |eval x R| ≤ A := by
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    rw [show R = MvPolynomial.C (N:ℝ)*P-realPoly Q from rfl,map_sub,map_mul,eval_C]
    exact hq x hx
  have hh := h R hr 0 L A (by positivity) (by positivity) h' m.val m.property
  refine ⟨N,hN,hN'.trans (Nat.le_mul_of_pos_left _ hc'),Q.coeff m.val,?_⟩
  rw [show R = MvPolynomial.C (N:ℝ)*P-realPoly Q from rfl,coeff_sub,coeff_C_mul,realPoly,coeff_map] at hh
  rw [Nat.cast_mul]
  exact hh.trans (mul_le_mul_of_nonneg_right hC.le (by positivity))

end SarnakK.PrimeTransfer.MarkGraph.Weyl
