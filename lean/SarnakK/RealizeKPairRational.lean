module

public import SarnakK.RealizeKPairFactor
public import SarnakK.RaisingBridgeKernelScale

/-!
# Polynomial denominator after restoring a lattice endpoint

Interpolation uses the actual denominator returned by the central
estimate. Multiplication uses the product of the finitely many
coefficient denominators. Neither operation needs a factorial
depending on the variable height. Both coordinates use one modulus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D b q m : ℕ} {j : Fin p.dim}
    {a z x y : M.G}

theorem mul_height (h : NilSize M s D) (i : Fin p.dim) :
    Height (mulDen M) s (M.law.mulPoly i) := by
  refine ⟨(h.mul i).degree,?_⟩
  intro u hu
  let c := (M.law.mulPoly i).coeff u
  obtain ⟨n,hn⟩ := mulDen_dvd M i u hu
  refine ⟨(n:ℤ)*c.num,?_⟩
  have hh : (c.den:ℝ) * algebraMap ℚ ℝ c = c.num := by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ ℝ) c.den_mul_eq_num
  rw [hn,Nat.cast_mul,mul_comm (_:ℝ) (n:ℝ),mul_assoc,Int.cast_mul,Int.cast_natCast]
  exact congrArg (fun t : ℝ => (n:ℝ)*t) hh

theorem mul_integral (h : NilSize M s D) (hz : z ∈ M.lattice)
    (hxy : Related M.law.coord m q x y) :
    Related M.law.coord m (mulDen M * q^s) (x*z) (y*z) := by
  have hz' : Related M.law.coord m q z z := by
    intro i
    obtain ⟨u,hu⟩ := (h.integral _).mp hz i
    exact Cong.same (a := (q:ℤ)*u) (by rw [hu,Int.cast_mul,Int.cast_natCast])
  intro i
  rw [M.law.mulLaw,M.law.mulLaw]
  exact (mul_height h i).eval (Cong.pair hxy hz')

theorem pair_right (h : NilSize M s D) {z x y : M.G × M.G}
    (hz : z ∈ M.lattice.prod M.lattice)
    (hxy : Related (square e M s).coord m q x y) :
    Related (square e M s).coord m (mulDen M * q^s) (x*z) (y*z) := by
  rintro (i|i)
  · exact mul_integral h hz.1 (x := x.1) (y := y.1) (m := m) (q := q)
      (fun j => hxy (Sum.inl j)) i
  exact mul_integral h hz.2 (x := x.2) (y := y.2) (m := m) (q := q)
    (fun j => hxy (Sum.inr j)) i

theorem pair_rays (h : NilSize M s D)
    {g : 𝓞 K → M.G × M.G} (hg : g ∈ (square e M s).paths) :
    RayDegree (square e M s).coord (s*s) g := by
  intro i
  have hb : (square e M s).degree i ≤ s*s := by
    rcases i with i|i <;> exact Nat.mul_le_mul_left _ (h.weight i)
  exact (((square e M s).graded _).mp hg i |>.raise hb).rays

def rationalPower (r s b : ℕ) := denExponent r s + (b + s*s + s*s)*s

theorem grid_bound (hf : (s*s).factorial ≤ D) (hq : q ≤ D^b) :
    Interpolation.gridCost (Interpolation.gridCost q 1 (s*s)) 1 (s*s) ≤ D^(b+s*s+s*s) := by
  unfold Interpolation.gridCost
  rw [one_mul,pow_add,pow_add D b]
  exact Nat.mul_le_mul (Nat.mul_le_mul hq (Nat.pow_le_pow_left hf _)) (Nat.pow_le_pow_left hf _)

theorem restore_rational (h : NilSize M s D) (hd : 0 < D) (hf : (s*s).factorial ≤ D)
    {z : M.G × M.G} (hz : z ∈ M.lattice.prod M.lattice)
    {γ : 𝓞 K → M.G × M.G} (hg : γ ∈ (square e M s).paths)
    (hq : PositiveRational e (square e M s).coord (D^b) γ) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ D^(rationalPower p.dim s b) ∧
      RationalPath (square e M s).coord Q (fun t => γ t*z) := by
  obtain ⟨q,hq,hq',hγ⟩ := hq
  let w := Interpolation.gridCost (Interpolation.gridCost q 1 (s*s)) 1 (s*s)
  have hw : 0 < w := Interpolation.gridCost_pos (Interpolation.gridCost_pos hq Nat.one_pos) Nat.one_pos
  refine ⟨mulDen M * w^s,Nat.mul_pos (mulDen_pos _) (pow_pos hw _),?_,?_⟩
  · rw [rationalPower,pow_add,pow_mul]
    exact Nat.mul_le_mul (mulDen_bound h hd) (Nat.pow_le_pow_left (grid_bound hf hq') s)
  intro m x y hxy
  refine pair_right (e := e) h hz (x := γ x) (y := γ y) (q := w) ?_
  intro i
  have hr := pair_rays h hg i
  exact ray_cong hr (positive_values (e := e) hr (fun t ht => hγ t ht i)) hxy

end SarnakK.PrimeTransfer.MarkWave.NilPair
