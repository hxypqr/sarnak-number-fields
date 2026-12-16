module

public import SarnakK.RealizeKPairApprox

/-!
# The graph-subgroup alternative on an edge

A vertical correlation on a translated cube produces a polynomial
horizontal approximation in one of the two factors, or an actual
rational automorphism described by the bounded graph table.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev NumberField Lifting OrdinaryLaw GraphLie Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D r b L : ℕ} {j : Fin p.dim}
local notation "dK" => Module.finrank ℚ K

def edgePower (r s b : ℕ) := scalarPower s (projectionPower r s b) b

def BadProjection (e : Coordinates K) (_h : NilSize M s D) (b L : ℕ) (g : 𝓞 K → M.G) :=
  ∃ w : HorizontalForm M s (D^projectionPower p.dim s b),
    OnCube e L (s*(s*s)) (D^edgePower p.dim s b) (fun t => w.value (g t))

def CodedGraph (e : Coordinates K) (h : NilSize M s D) (b L : ℕ)
    (g : 𝓞 K → M.G × M.G) : Prop :=
  ∃ (c : GraphCode (Fin p.dim) (D^graphPower p.dim b)) (φ : M.G ≃* M.G),
    Implements h φ (decode c) ∧ (∃ Q, HasHeight Q (D^graphPower p.dim b) ∧ Implements h φ.symm Q) ∧
    ∃ ε f γ : 𝓞 K → M.G × M.G,
      ε ∈ (square e M s).paths ∧ f ∈ (square e M s).paths ∧ γ ∈ (square e M s).paths ∧
      ‖(square e M s).coord (ε 0)‖ ≤ 1 ∧ f 0 = 1 ∧ γ 0 ∈ M.lattice.prod M.lattice ∧
      (square e M s).smoothSteps L (D^b) ε ∧
      (∃ Q : ℕ, 0 < Q ∧ Q ≤ D^b ∧ RationalPath (square e M s).coord Q γ) ∧
      (∀ t, φ (f t).2 = (f t).1) ∧ (∀ t, g t = ε t * f t * γ t) ∧
      ∀ t, (g t).1 = (ε t).1 * φ (ε t).2⁻¹ * φ (g t).2 * (φ (γ t).2⁻¹ * (γ t).1)

structure ClassReady (K : Type) [Field K] [NumberField K] (r s D : ℕ) : Prop where
  ready : Ready r s D
  lip : unitFactor r s ≤ D
  rank : Module.finrank ℚ K ≤ D
  den : fixedDen (Module.finrank ℚ K) (s*(s*s)) ≤ D

theorem class_ready (K : Type) [Field K] [NumberField K] (r s : ℕ) :
    ∀ᶠ D in atTop, ClassReady K r s D := by
  filter_upwards [eventually_ready r s,eventually_ge_atTop ⌈unitFactor r s⌉₊,
    eventually_ge_atTop (Module.finrank ℚ K),
    eventually_ge_atTop (fixedDen (Module.finrank ℚ K) (s*(s*s)))] with D h₁ h₂ h₃ h₄
  exact ⟨h₁,(Nat.le_ceil _).trans (Nat.cast_le.mpr h₂),h₃,h₄⟩

theorem Relation.classify (h : NilSize M s D) (hd : ClassReady K p.dim s D)
    (hb : 0 < b) (hL : D^b ≤ L) (hj : ∀ i, i ≤ j) (hs : SingleCenter M j)
    {g : 𝓞 K → M.G × M.G} (hr : Relation e M j s L (D^b) g) :
    BadProjection e h b L (fun t => (g t).1) ∨ BadProjection e h b L (fun t => (g t).2) ∨
      CodedGraph e h b L g := by
  obtain ⟨J,hJ,hp,ε,hε,f,hf,γ,hγ,h₁,h₂,h₃,h₄,⟨Q,hq,hq',hγ'⟩,hc,he⟩ := hr
  change 𝓞 K → M.G × M.G at ε f γ
  have hd' : (s+1)^p.dim ≤ D := (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.le_add_right p.dim p.dim)).trans hd.ready.card
  rcases (rational_plane h hp).alternative e hb hd.ready hj hs hJ with ⟨w,hw⟩|⟨w,hw⟩|⟨c,φ,hφ,hi,hi'⟩
  · left
    have hu : CharSteps e M L (D^b) (fun t => (ε t).1) :=
      fun t ht i hi => ((space e M s).pair_first (ε (t+timeBasis e i)*(ε t)⁻¹)).trans (h₄ t ht i hi)
    have hv : RationalPath M.law.coord Q (fun t => (γ t).1) :=
      fun h' i => hγ' h' (Sum.inl i)
    refine ⟨w,scalar_approx h w hd.lip hd' hd.ready.two hd.rank hd.den hL hu hγ.1 hq hq' hv ?_⟩
    intro t
    change w.value (g t).1 = w.value (ε t).1 + w.value (γ t).1
    have hx : w.value (f t).1 = 0 := hw ⟨f t,hc t⟩
    rw [he,Prod.fst_mul,Prod.fst_mul,w.value_add,w.value_add,hx,add_zero]
  · right; left
    have hu : CharSteps e M L (D^b) (fun t => (ε t).2) :=
      fun t ht i hi => ((space e M s).pair_second (ε (t+timeBasis e i)*(ε t)⁻¹)).trans (h₄ t ht i hi)
    have hv : RationalPath M.law.coord Q (fun t => (γ t).2) :=
      fun h' i => hγ' h' (Sum.inr i)
    refine ⟨w,scalar_approx h w hd.lip hd' hd.ready.two hd.rank hd.den hL hu hγ.2 hq hq' hv ?_⟩
    intro t
    change w.value (g t).2 = w.value (ε t).2 + w.value (γ t).2
    have hx : w.value (f t).2 = 0 := hw ⟨f t,hc t⟩
    rw [he,Prod.snd_mul,Prod.snd_mul,w.value_add,w.value_add,hx,add_zero]
  right; right
  exact ⟨c,φ,hi,hi',ε,f,γ,hε,hf,hγ,h₁,h₂,h₃,h₄,⟨Q,hq,hq',hγ'⟩,
    fun t => (hφ _ _).mp (hc t),he,fun t => graph_identity hφ (hc t) (he t)⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
