module

public import SarnakK.SignBridgeGraphFormCode
public import SarnakK.SignBridgeGraphFinite
public import SarnakK.SignBridgeGraphSieve

/-!
# Uniform deletion of all horizontal relations on real windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open SimLift Horizontal Malcev

variable {p : Presentation} {M : Realization p} {Z T : Finset (𝓞 K)}

def FreeLabel (e : Coordinates K) (M : Realization p) (t D : ℕ)
    (x : 𝓞 K) (H : ℝ) (g : Fin p.dim → MvPolynomial (Fin dK) ℝ) (q : 𝓞 K) : Prop :=
  ∀ w : HorizontalForm M t D, ∀ d : ℕ, 0 < d → d ≤ D →
    ¬ Marked e t (fun y => w.value (M.law.coord.symm (coords g y)))
      (Metric.closedBall (rawTime e x) H) d D q

def Selectable (Z T : Finset (𝓞 K)) (E : Arcs Z T) (F : ↥Z → 𝓞 K → ℂ)
    (h Q N : ℕ) (L X B C θ : ℝ) (clear : ↥Z × ↥T → Prop) : Prop :=
  ∀ {γ : Type} (Y : Finset γ) (colour : (↥Z × ↥T) × (↥Z × ↥T) → γ),
    (∀ a ∈ E, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val →
      clear a.1 → clear a.2 → colour a ∈ Y) →
    let δ := θ/2/((8*Y.card:ℕ):ℝ)
    ∃ t ∈ Y, ∃ side : ↥Z → Bool, ∃ G ⊆ E,
      Rich Z T G F h Q N L X B C δ ∧
      (∃ W : Finset (𝓞 K), Network (I := Z) (P := T) G W (δ/C)) ∧
      ∀ a ∈ G, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val ∧
        clear a.1 ∧ clear a.2 ∧
        ((side a.1.1 = true ∧ side a.2.1 = false ∧ colour a = t) ∨
         (side a.2.1 = true ∧ side a.1.1 = false ∧ colour a.swap = t))

set_option maxHeartbeats 1700000 in
theorem screenable (e : Coordinates K) {β : ℝ} (hβ : 0 < β) (r t q : ℕ) :
    ∀ᶠ D : ℕ in atTop,
      ∀ {p : Presentation} (M : Realization p), p.dim = r →
      ∀ {h Q N H D' : ℕ} {L X B C : ℝ} {Z T : Finset (𝓞 K)} {A : BallSupply K}
        {E : Arcs Z T} {F : ↥Z → 𝓞 K → ℂ}, D ≤ D' → T ⊆ A.T Q → 0 < C →
      SieveRoom K D' (screening r t q) Q H T.card C →
      Rich Z T E F h Q N L X B C ((D':ℝ)^5)⁻¹ →
      ∀ (x : ↥Z → 𝓞 K) (g : ↥Z → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      (∀ z, ∀ w : HorizontalForm M t (D^q), ∀ d : ℕ, 0 < d → d ≤ D^q →
        ¬ Relation t (fun y => w.value (M.law.coord.symm (coords (g z) y)))
          (Metric.closedBall (rawTime e (x z)) (β*H)) d (D^q:ℕ)) →
      Selectable Z T E F h Q N L X B C ((D':ℝ)^5)⁻¹
        (fun a => FreeLabel e M t (D^q) (x a.1) (β*H) (g a.1) a.2.val) := by
  obtain ⟨A₀,h₀,hfin⟩ := finite_terminal e
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop t,
    ht.eventually (eventually_ge_atTop A₀),ht.eventually (eventually_ge_atTop β⁻¹)]
    with D hd ht' ha hb
  intro p M hr h Q N H D' L X B C Z T A E F hD hT hC hroom hrich x g hno
  have hp : 1 ≤ D' := by omega
  have hl : D ≤ D'^(screening r t q) :=
    hD.trans (le_self_pow₀ hp (by unfold screening; omega))
  have hb' : β⁻¹ ≤ (D':ℝ)^(screening r t q) := hb.trans (by exact_mod_cast hl)
  have hf : ((D^q:ℕ):ℝ) ≤ (D':ℝ)^(screening r t q) := by
    exact_mod_cast (Nat.pow_le_pow_left hD q).trans (Nat.pow_le_pow_right hp
      (by unfold screening; omega : q ≤ screening r t q))
  have hfit := (hroom.support h₀.le (ha.trans (Nat.cast_le.mpr hD)) hf (ht'.trans hl)).trans
    (show (H:ℝ)/(D':ℝ)^(screening r t q) ≤ β*H from
      by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          ((inv_le_comm₀ (by positivity) hβ).mpr hb') (Nat.cast_nonneg _))
  have hcost := hroom.discard _ ((form_budget (q := q) hr M t hd).trans
    (Nat.pow_le_pow_left hD _))
  let f (z : ↥Z) (w : HorizontalForm M t (D^q)) := fun y =>
    w.value (M.law.coord.symm (coords (g z) y))
  intro γ Y col hc δ
  have hall := hfin (γ := γ) (D := Finset.Icc 1 (D^q)) (f := f) (z := fun z => rawTime e (x z)) hrich hT (by positivity) hC
    (by positivity) hfit (fun z w d hd => hno z w d (Finset.mem_Icc.mp hd).1
      (Finset.mem_Icc.mp hd).2) hcost
  let clean (a : ↥Z × ↥T) := ∀ w, ∀ d ∈ Finset.Icc 1 (D^q),
    ¬ Marked e t (f a.1 w) (Metric.closedBall (rawTime e (x a.1)) (β*H)) d (D^q:ℕ) a.2.val
  have good (a) (ha : clean a) : FreeLabel e M t (D^q) (x a.1) (β*H) (g a.1) a.2.val :=
    fun w d h₁ h₂ => ha w d (Finset.mem_Icc.mpr ⟨h₁,h₂⟩)
  obtain ⟨u,hu,side,G,hG,hg,hw,hh⟩ :=
    hall Y col (fun a ha hn hl hr => hc a ha hn (good a.1 hl) (good a.2 hr))
  refine ⟨u,hu,side,G,hG,hg,hw,?_⟩
  intro a ha'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh a ha'
  exact ⟨h₁,good _ h₂,good _ h₃,h₄⟩

end SarnakK.PrimeTransfer.MarkGraph
