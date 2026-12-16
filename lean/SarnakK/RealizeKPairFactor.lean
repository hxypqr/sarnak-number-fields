module

public import SarnakK.RealizeKPairSignal

/-!
# Polynomial pair factorization on a significant subcube

The power is fixed before the group, correlation data and cube
are given. There is no upper bound on the prime dilates, the
translation, or the coefficients of either input orbit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Vertical AddCircle MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D B L : ℕ} {j : Fin p.dim}
    {F H : Space p.dim → ℂ} {m : ℤ}
local notation "dK" => Module.finrank ℚ K

def Normalized (e : Coordinates K) (h : NilSize M s D) (j : Fin p.dim) (hj : ∀ i, i ≤ j)
    (L B : ℕ) (g : 𝓞 K → M.G × M.G) : Prop :=
  ∃ a z, BoundedOrigin M (g 0) a z ∧
    PolynomialSpace.factors (data e h j hj).pair L B (center g a z)

def PairEstimate (e : Coordinates K) (r s v : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ D L : ℕ, 11 ≤ D → s+1 ≤ D → (s+1)^(r+r) ≤ D → D^b ≤ L →
    ∀ {p : Presentation} {M : Realization p} (h : NilSize M s D), p.dim ≤ r →
    ∀ {F H : Space p.dim → ℂ}, p.chart.Observable p.L F → p.chart.Observable p.L H →
    ∀ (j : Fin p.dim) (hj : ∀ i, i ≤ j), ∀ {m : ℤ}, Character M j m F → m ≠ 0 → m.natAbs ≤ D →
    ∀ g : 𝓞 K → M.G × M.G, g ∈ (square e M s).paths →
      ((D^v:ℕ):ℝ)⁻¹ ≤ ‖cubeMean e L (raw M F H) g‖ →
      Normalized e h j hj L (D^b) g

theorem pair_estimate (hc : CentralEstimate e (s*s)) (r v : ℕ) : PairEstimate e r s v := by
  obtain ⟨d,_,hd,ht⟩ := hc
  let t := pairPower s + v
  have ht' : 0 < t := (pairPower_pos s).trans_le (Nat.le_add_right _ _)
  refine ⟨t * d (2*r),Nat.mul_pos ht' (hd _),?_⟩
  intro D L hD hs hr hL p M h hp F H hF hH j hj m hf hm hm' g hg hmean
  have hD' : 0 < D := by omega
  have hb : D ≤ D^t := Nat.le_self_pow ht'.ne' _
  have hcost : D^pairPower s ≤ D^t := Nat.pow_le_pow_right hD' (Nat.le_add_right _ _)
  have hcard : (s+1)^(p.dim+p.dim) ≤ D :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add hp hp)).trans hr
  have hmean' : ((D^t:ℕ):ℝ)⁻¹ ≤ ‖cubeMean e L (raw M F H) g‖ := by
    refine le_trans ?_ hmean
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (Nat.pow_le_pow_right hD' (Nat.le_add_left _ _)))
  obtain ⟨a,z,ha,hg'⟩ := signal h (by omega) hs hcard hb hcost hF hH hj hf hm hm' hg hmean'
  have hdim : Fintype.card (square e M s).I ≤ 2*r := by
    rw [square,PolynomialSpace.pair_dim]
    change 2 * Fintype.card (Fin p.dim) ≤ 2*r
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_left 2 hp
  rw [pow_mul] at hL ⊢
  exact ⟨a,z,ha,ht (2*r) _ L (hD.trans hb) hL _ hdim _ _ _ hg'⟩

def dilated (e : Coordinates K) (M : Realization p)
    (g k : Fin p.dim → MvPolynomial (Fin dK) ℝ) (x y a b : 𝓞 K) (t : 𝓞 K) :=
  (orbit e M g (site x a t),orbit e M k (site y b t))

theorem dilated_path {g k : Fin p.dim → MvPolynomial (Fin dK) ℝ}
    (hg : ∀ i, (g i).totalDegree ≤ s) (hk : ∀ i, (k i).totalDegree ≤ s)
    (x y a b : 𝓞 K) : dilated e M g k x y a b ∈ (square e M s).paths :=
  ⟨(space e M s).affine (orbit_mem hg) x a,(space e M s).affine (orbit_mem hk) y b⟩

theorem raw_dilated (M : Realization p) (F H : Space p.dim → ℂ)
    (g k : Fin p.dim → MvPolynomial (Fin dK) ℝ) (x y a b t : 𝓞 K) :
    raw M F H (dilated e M g k x y a b t) =
      F (coords g (rawTime e (site x a t))) * conj (H (coords k (rawTime e (site y b t)))) := by
  simp only [raw,dilated,orbit,Equiv.apply_symm_apply]

end SarnakK.PrimeTransfer.MarkWave.NilPair
