module

public import SarnakK.DetectKFlowBound

/-! # Congruence control along a rational one-parameter subgroup -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


def PeriodicPath (X : PolynomialSpace e) (B : ℕ) (γ : 𝓞 K → X.G) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ RationalPath X.coord q γ

theorem PeriodicPath.mono (h : PeriodicPath X B g) (hb : B ≤ P) : PeriodicPath X P g := by
  obtain ⟨q,hq,hq',hh⟩ := h
  exact ⟨q,hq,hq'.trans hb,hh⟩

theorem PeriodicPath.positive (h : PeriodicPath X B g) :
    PositiveRational e X.coord B g := by
  obtain ⟨q,hq,hq',hh⟩ := h
  exact ⟨q,hq,hq',fun x _ i => denom_of_cong (hh (m := 1) (a := x) rfl i)⟩

theorem PeriodicPath.one (X : PolynomialSpace e) (hz : X.coord 1 = 0) (hb : 0 < B) :
    PeriodicPath X B 1 := by
  refine ⟨1,one_pos,hb,?_⟩
  intro m x y _ i
  simp only [Pi.one_apply,hz,Pi.zero_apply]
  exact Cong.zero

theorem PeriodicPath.product (h : Control A B) {u v : 𝓞 K → X.G}
    (hu : PeriodicPath X B u) (hv : PeriodicPath X B v) :
    PeriodicPath X (B^(1+2*s)) (u*v) := by
  obtain ⟨p,hp,hp',hp''⟩ := hu
  obtain ⟨q,hq,hq',hq''⟩ := hv
  obtain ⟨D,hD,hL⟩ := h.laws
  refine ⟨productCost D s p q,productCost_pos hL.pos hp hq,?_,hp''.product hq'' hL⟩
  rw [pow_add,pow_one,pow_mul,pow_two]
  exact Nat.mul_le_mul hD (Nat.pow_le_pow_left (Nat.mul_le_mul hp' hq') _)

theorem divide_rational {u : 𝓞 K → ℝ} {q : ℕ} {n : ℤ}
    (hu : Weyl.Rational q u) (hn : n ≠ 0) :
    Weyl.Rational (q*n.natAbs) (fun t => u t/n) := by
  intro m x y he
  obtain ⟨z,hz⟩ := CentralData.signed_denom hn 1
  rw [Int.cast_one] at hz
  simpa only [mul_one_div] using (hu he).mul (Cong.same hz)

theorem Control.flow_rational (h : Control A B) {x : X.G} (hx : ShortVector B (X.coord x))
    {u : 𝓞 K → ℝ} {q : ℕ} (hu : Weyl.Rational q u) (hq : 0 < q) (hq' : q ≤ B) :
    PeriodicPath X (B^(speedCost s+s)) (fun t => A.flow x (u t)) := by
  obtain ⟨p,hp,hp',hh⟩ := h.coefficients hx
  refine ⟨p*q^s,by positivity,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul hp' (Nat.pow_le_pow_left hq' _)
  intro m a b he i
  dsimp only
  rw [A.flow_coord,A.flow_coord,eval_range ((A.power_degree x i).trans (A.bound _)),
    eval_range ((A.power_degree x i).trans (A.bound _))]
  apply Cong.sum
  intro j hj
  have h' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (Cong.same (hh i j h').2.choose_spec).mul
    (((hu he).pow j).enlarge (pow_dvd_pow q h'))

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
