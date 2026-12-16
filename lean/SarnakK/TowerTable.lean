module

public import SarnakK.TowerBalance
public import SarnakK.RaisingBridgeParameters

/-!
# Uniform list length and entropy budgets over moving cuts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open Real

variable {k : ℕ → ℕ} {B c Z S E : ℝ} {J H ε η : ℕ → ℝ}

set_option maxHeartbeats 2500000 in
theorem table_parameters_rate (e : Coordinates K) (hk : TowerBound k) (M : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hc : 0 ≤ c) (hZ : 0 < Z)
    (hJ : ∀ a, 0 ≤ J a) (hE : 0 ≤ E) (hH : ∀ a, 0 ≤ H a)
    (he : ∀ a, 0 < ε a) (hη : ∀ a, 0 < η a)
    (hJ' : RealTowerBound J) (hH' : RealTowerBound H)
    (he' : RealTowerBound (fun a => (ε a)⁻¹)) (hη' : RealTowerBound (fun a => (η a)⁻¹)) :
    TowerEventually (fun a i => ∀ {h : ℕ} {P : Finset (𝓞 K)}
      {T : Type} [Fintype T] [Nonempty T] {s Y : ℝ},
      0 < h → ((i:ℝ)+1)^7 ≤ h → log h ≤ B*((i:ℝ)+1) →
      Fintype.card T ≤ h^(k a) → P.Nonempty → (∀ p ∈ P, Prime (Ideal.span {p})) →
      P ⊆ annulus K 2 (2^i : ℕ) →
      2/(P.card : ℝ) ≤ J a*((i:ℝ)+1)/((2^i : ℕ) : ℝ)^dK →
      ((2^i : ℕ) : ℝ)^(2*dK+1) ≤ Y → 0 ≤ s → s ≤ S →
      ∃ (m : ℕ) (θ B₀ : ℝ), 0 < m ∧ 0 < θ ∧
        32 * log (4 * (cube e h).card) ≤ (m : ℝ) * η a^2 ∧ H a ≤ B₀ ∧
        (∀ d : ↥P, OrdinaryLaw.mass d.val * H a ≤ B₀) ∧
        samplingBudget s (E/Y) B₀ (H a) R
          ((4*((2^i : ℕ) : ℝ)/h)^dK+c) (2^dK+c) Z (2/(P.card : ℝ)) θ
          (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin m → T) d) P.card (ε a)) := by
  let L := 32 * (4 + (dK:ℝ)*B)
  let l (a) := ⌈L/(η a)^2⌉₊+1
  have hl : TowerBound l := ((RealTowerBound.const L).div
    (hη'.inv_power (fun a => (hη a).le) 2) (fun _ => sq_nonneg _)).ceil.add (.const 1)
  let A := ((tiles e (M+1)).card : ℝ)
  let F (a) := (dK:ℝ) + (dK*B + A*(1 + (l a:ℝ)*k a*B))
  have hF (a) : 0 ≤ F a := by unfold F A; positivity
  have h₀ := (hl.real.mul hk.real (fun _ => Nat.cast_nonneg _)).mul (.const B) (fun _ => hB)
  have hF' : RealTowerBound F := (RealTowerBound.const dK).add
    ((RealTowerBound.const (dK*B)).add ((RealTowerBound.const A).mul
      ((RealTowerBound.const 1).add h₀) (fun a => by positivity)))
  have hw := (RealTowerBound.const ((2:ℝ)^dK)).mul hH' hH
  have hv := (RealTowerBound.const (E * max S 0)).mul
    (hw.pow (fun a => by have := hH a; positivity) 2) (fun a => sq_nonneg _)
  have hbal := sampling_balance_rate (C := 2^dK+c) (T := 4^dK+c) (le_max_right S 0)
    (by positivity) hZ (by positivity) hR hJ hF hH he hJ' hF' hH' hv he'
  apply ((TowerEventually.of_fixed (dyadic_dominates 7)).and hbal).mono
  intro a i hi h P T _ _ s Y hh hh' hlog hT hne hp hsub hcard hY hs hs'
  obtain ⟨hn,hsamp⟩ := hi
  have h₁ : L/η a^2 < (l a:ℝ) := by
    unfold l
    rw [Nat.cast_add,Nat.cast_one]
    exact lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one
  obtain ⟨hl₀,hlen⟩ := list_length_at e hB (hη a) h₁
  have hcost := (table_cost_explicit e M (k a) (l a) hB).2 hh hlog hT hne hp hsub
  let x := (i:ℝ)+1
  let n := ((2^i : ℕ) : ℝ)
  have hd : 0 < dK := Module.finrank_pos
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn' : 1 ≤ n := (one_le_pow₀ hx).trans hn
  have hn₀ : 0 < n := zero_lt_one.trans_le hn'
  have hN : x^7 ≤ n^dK := hn.trans (le_self_pow₀ hn' hd.ne')
  have hx' := zero_lt_one.trans_le hx
  have hss := hs'.trans (le_max_left S 0)
  refine ⟨l a*(i+1),x^4/n^dK,(2*n)^dK*H a,by positivity,by positivity,
    hlen i h hh hlog,?_,?_,?_⟩
  · exact le_mul_of_one_le_left (hH a) (one_le_pow₀ (by linarith only [hn'] : 1 ≤ 2*n))
  · intro d
    exact mul_le_mul_of_nonneg_right (annular_mass (by norm_num) hn₀ (hsub d.property)).2 (hH a)
  exact hsamp hN (by positivity) (overlap_at_scale hd hx hn hh' hc)
    hcost (by positivity) hcard hs hss (variation_at_scale hx hn hY hE hs hss)

end SarnakK.PrimeTransfer
