module

public import SarnakK.MarkWaveNilPair
public import SarnakK.RaisingBridgeChainSize

/-!
# Product observables translated to a bounded fundamental domain

The first factor alone supplies the nonzero vertical character.
The Lipschitz loss is polynomial in the height at fixed degree, even
though the lattice part of the initial group element is unrestricted.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Vertical AddCircle
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}
    {F H : Space p.dim → ℂ} {m : ℤ}

def pairPower (s : ℕ) := 4*(s+2)+2

theorem pairPower_pos (s : ℕ) : 0 < pairPower s := by unfold pairPower; omega

theorem cost {r : ℕ} (hd : 2 ≤ D) (hs : s+1 ≤ D) (hr : (s+1)^(r+r) ≤ D) :
    2 * (D * conjugateCost r s D) ≤ D^pairPower s := by
  have h := law_cost_small hd hs hr
  refine (Nat.mul_le_mul hd (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.pow_le_pow_left h s)) h))).trans_eq ?_
  unfold pairPower
  rw [← pow_mul,← pow_add,← pow_add,← pow_succ',← pow_succ']
  congr 1
  ring

def read (M : Realization p) (F : Space p.dim → ℂ) (a x : M.G) :=
  F (M.law.coord (a*x))

def test (M : Realization p) (F H : Space p.dim → ℂ) (a x : M.G × M.G) :=
  read M F a.1 x.1 * conj (read M H a.2 x.2)

def Character (M : Realization p) (j : Fin p.dim) (m : ℤ) (F : Space p.dim → ℂ) :=
  ∀ x t, F (M.law.coord (x*M.law.axis j t)) =
    fourier m (t : AddCircle (1:ℝ)) * F (M.law.coord x)

theorem read_lip (h : NilSize M s D) (hd : 2 ≤ D)
    (hF : p.chart.Observable p.L F) {a : M.G} (ha : ‖M.law.coord a‖ ≤ 1) (x y : M.G) :
    ‖read M F a x - read M F a y‖ ≤
      ((D * conjugateCost p.dim s D : ℕ):ℝ) * ‖M.law.coord (x*y⁻¹)‖ := by
  unfold read
  by_cases hu : ‖M.law.coord (x*y⁻¹)‖ ≤ 1
  · have he := hF.lip (M.law.coord (a*x)) (M.law.coord (a*y))
    rw [h.displacement,mul_inv_rev,← mul_assoc,mul_assoc a x] at he
    rw [Nat.cast_mul,mul_assoc]
    exact he.trans (mul_le_mul h.lip (law_conjugation h le_rfl ha hu)
      (norm_nonneg _) (Nat.cast_nonneg _))
  have h₁ : 2 ≤ D * conjugateCost p.dim s D :=
    hd.trans (Nat.le_mul_of_pos_right _ (conjugateCost_pos _ _ _))
  refine (norm_sub_le _ _).trans ((add_le_add (hF.unit _) (hF.unit _)).trans ?_)
  exact le_trans (by norm_num; exact_mod_cast h₁)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_of_not_ge hu))

theorem test_unit (hF : p.chart.Observable p.L F) (hH : p.chart.Observable p.L H)
    (a x : M.G × M.G) : ‖test M F H a x‖ ≤ 1 := by
  rw [test,norm_mul,Complex.norm_conj]
  exact (mul_le_mul (hF.unit _) (hH.unit _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem test_lattice (hF : p.chart.Observable p.L F) (hH : p.chart.Observable p.L H)
    (a x z : M.G × M.G) (hz : z ∈ M.lattice.prod M.lattice) :
    test M F H a (x*z) = test M F H a x := by
  simp only [test,read,Prod.fst_mul,Prod.snd_mul,← mul_assoc,M.invariant hF hz.1,
    M.invariant hH hz.2]

theorem test_character (h : NilSize M s D) (hj : ∀ i, i ≤ j) (hf : Character M j m F)
    (a x : M.G × M.G) (t : ℝ) :
    test M F H a ((M.law.axis j t,1)*x) =
      fourier m (t : AddCircle (1:ℝ)) * test M F H a x := by
  have hc := GradedGroup.axis_comm h.identity (fun i => h.sorted (hj i)) t x.1
  simp only [test,read,Prod.fst_mul,Prod.snd_mul,one_mul,hc,← mul_assoc]
  rw [hf (a.1*x.1) t]

theorem product_error {x y u v : ℂ} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖x*conj u-y*conj v‖ ≤ ‖x-y‖ + ‖u-v‖ := by
  rw [show x*conj u-y*conj v = (x-y)*conj v + x*conj (u-v) by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hv)
    (mul_le_of_le_one_left (norm_nonneg _) hx)

abbrev square (e : Coordinates K) (M : Realization p) (s : ℕ) :=
  (space e M s).product (space e M s)

theorem test_lip (e : Coordinates K) (h : NilSize M s D) (hd : 2 ≤ D)
    (hs : s+1 ≤ D) (hr : (s+1)^(p.dim+p.dim) ≤ D)
    (hF : p.chart.Observable p.L F) (hH : p.chart.Observable p.L H)
    {a : M.G × M.G} (ha : ‖M.law.coord a.1‖ ≤ 1) (hb : ‖M.law.coord a.2‖ ≤ 1)
    (x y : M.G × M.G) :
    ‖test M F H a x - test M F H a y‖ ≤
      ((D^pairPower s : ℕ):ℝ) * ‖(square e M s).coord (x*y⁻¹)‖ := by
  refine (product_error (x := read M F a.1 x.1) (y := read M F a.1 y.1)
    (u := read M H a.2 x.2) (v := read M H a.2 y.2) (hF.unit _) (hH.unit _)).trans ?_
  have l := (space e M s).pair_first (x*y⁻¹)
  have r := (space e M s).pair_second (x*y⁻¹)
  refine (add_le_add ((read_lip h hd hF ha _ _).trans
      (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)))
    ((read_lip h hd hH hb _ _).trans
      (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)))).trans ?_
  rw [← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cost hd hs hr) (norm_nonneg _)

end SarnakK.PrimeTransfer.MarkWave.NilPair
