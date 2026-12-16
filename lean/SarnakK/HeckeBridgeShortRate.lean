module

public import SarnakK.HeckeBridgeReturnGeometry
public import SarnakK.HeckeBridgeSupplyCells
public import SarnakK.TowerRegion

/-!
# A uniform lift and two pullbacks at each short length
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {A : BallSupply K} {e : Coordinates K} {L b : ℝ} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 2400000 in
theorem short_return_rate (model : CutModel e S) (apx : TowerCellCutApproximation A e S)
    (hL : 1 < L) (hb : 0 < b) :
    ∃ c R : ℝ, 1 ≤ c ∧ 0 < R ∧
    ∀ {H : ℕ → BallSupply K}, (∀ m, (H m).r ≤ A.r) → BallSupply.ControlledSupply H →
    ∀ {k : ℕ → ℕ} {u G ε : ℕ → ℝ}, TowerBound k → (∀ m, 0 < u m) → RealTowerBound u →
      (∀ m, c*u m*R ≤ G m) → (∀ m, 0 < ε m) → RealTowerBound (fun m => (ε m)⁻¹) →
      TowerEventually (fun m i => ∀ {h : ℕ} {Y W a : ℝ}, ShortScale K i h Y →
        ReturnRoom e L a b Y → a ≤ 2 → (∀ n, (H m).T n ⊆ annulus K a n) →
        1 < W → a^3*(a^3*W) ≤ 3*L →
        ShortReturn e S (H m) (k m) i h W a Y (u m) c (G m) (ε m)) := by
  have h₆ : 1 < 6*L := by linarith
  obtain ⟨c₁,R,hc₁,hR,hlift⟩ := model.region_raise_rate A h₆ hb
  obtain ⟨c₂,hc₂,hpull⟩ := model.filled_pull h₆ hb
  let c := max c₁ c₂
  refine ⟨c,R,hc₁.trans (le_max_left _ _),hR,?_⟩
  intro H hsub hs k u G ε hk hu hu' hG he he'
  obtain ⟨d,hd,hd',hcell⟩ := hs.cells hsub
  have hc (m) : c₁*u m ≤ c*u m := mul_le_mul_of_nonneg_right (le_max_left _ _) (hu m).le
  have hw := (RealTowerBound.const c).mul hu' (fun m => (hu m).le)
  obtain ⟨t,ht,ht',hl⟩ := hlift hu hc hG he hd zero_le_one hu' hw he' hd'
  have hcut := hs.short_rate hsub apx (hk.add (.const (2*dK)))
    (fun _ => Nat.le_add_left _ _) ht ht'
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp hpull
  apply (((hcell.and (hl k hk)).and hcut).and
    (TowerEventually.grid K (RealTowerBound.const Z))).mono
  intro m i hi h Y W a s g ha₂ hn hW hW'
  have ha := g.margin
  have hW₁ := width_step hW ha
  have h₀ : 0 < W := zero_lt_one.trans hW
  have hu₁ : a^3*W ≤ 3*L :=
    (le_mul_of_one_le_left (zero_lt_one.trans hW₁).le (one_le_pow₀ ha.le)).trans hW'
  have hu₀ : W ≤ 3*L := (le_mul_of_one_le_left h₀.le (one_le_pow₀ ha.le)).trans hu₁
  have hh : 0 < h := lt_of_lt_of_le (by positivity) s.lower
  have hfit := hi.1.2 h s.dyadic s.lower s.upper
  refine ⟨?_,?_⟩
  · exact hi.1.1.2 s.dyadic (by exact_mod_cast s.lower) s.log s.large hi.1.1.1
      (g.filled W hW hu₀) (g.filled _ hW₁ hu₁)
      (fun p hp _ hx => g.push hW hu₀ (by positivity) hh (hn _ hp) hx) hfit
  intro n h' hpos hh' heq p hp X hX
  have hp' : p ∈ annulus K 2 n :=
    annulus_widen (zero_lt_one.trans ha) ha₂ (Nat.cast_nonneg _) (hn _ hp)
  rw [heq] at hX
  exact WaveCost.increase (le_max_right _ _)
    (hZ Y (hi.2.trans s.large) hh' (g.filled _ hW₁ hu₁)
      (g.filled _ (width_step hW₁ ha) hW') p hp' hpos
      (fun _ hx => g.pull hW₁ hu₁ hpos hh' (hn n hp) hx) X hX)

end SarnakK.Hecke
