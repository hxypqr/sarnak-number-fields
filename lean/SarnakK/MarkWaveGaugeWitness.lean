module

public import SarnakK.MarkWaveGaugeModel
public import SarnakK.MarkWaveStartOrder

/-!
# The initial product gauge has integral lattice and bounded laws
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : GroupSignal e} {u v s D m w t : ℕ} {U : Finset Letter}

theorem SignalGauge.model_mono {a : SignalGauge X u} (h : a.toCompactGauge.Model s D)
    (hv : u ≤ v) : (a.mono hv).toCompactGauge.Model s D :=
  ⟨h.law,h.integral,h.bounded,h.local_norm⟩

theorem CompactGauge.Model.realized (e : Coordinates K) {b : Letter} {M : Realization b.data}
    (g : NilSize M t u) (h : NilSize M s D) (hL : 1 ≤ b.data.L) :
    (SignalGauge.of_size e (b := b) g).toCompactGauge.Model s D := by
  refine ⟨CoordinateLaws.realized h,h.integral,fun x => min_le_left _ _,?_⟩
  intro x hx i
  change min 1 (b.data.L * ‖M.law.coord x‖) < 1 at hx
  change ‖M.law.coord x i‖ ≤ min 1 (b.data.L * ‖M.law.coord x‖)
  have hl : b.data.L * ‖M.law.coord x‖ < 1 := (min_lt_iff.mp hx).resolve_left (lt_irrefl _)
  rw [min_eq_right hl.le]
  exact (norm_le_pi_norm _ i).trans (le_mul_of_one_le_left (norm_nonneg _) hL)

namespace Witness

variable {M : ∀ b ∈ U, Realization b.data}

theorem model (g : ∀ b hb, NilSize (M b hb) t u) (h : ∀ b hb, NilSize (M b hb) s D)
    (hL : ∀ b ∈ U, 1 ≤ b.data.L) (z : Witness e U) : (z.gauge g).toCompactGauge.Model s D := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none =>
    refine ⟨⟨rfl,fun i => Fin.elim0 i⟩,fun x => ⟨fun _ i => Fin.elim0 i,
      fun _ => Subgroup.mem_top _⟩,fun _ => zero_le_one,fun _ _ i => Fin.elim0 i⟩
  | some i =>
    exact CompactGauge.Model.realized e (b := i.val) (g _ i.property) (h _ i.property) (hL _ i.property)

theorem product_model (g : ∀ b hb, NilSize (M b hb) t u) (h : ∀ b hb, NilSize (M b hb) s D)
    (hL : ∀ b ∈ U, 1 ≤ b.data.L) (z : Fin m → Witness e U) (hm : 0 < m) (hD : 0 < D) :
    (productGauge g z hm).toCompactGauge.Model s D :=
  CompactGauge.Model.tuple (Z := fun i => asGroupPath M (z i))
    (g := fun i => gauge g (z i)) (fun i => (z i).model g h hL) hm hD

end Witness

theorem Order.gauge_model {Ψ : Presentation → ℕ → Prop} {R : Realizes Ψ}
    (H : Order R s) (h : Sized R) {b : Letter} (hb : Ψ b.data u)
    (hU : Presented Ψ U w) (hw : w ≤ v) (z : Fin m → Witness e U) (hm : 0 < m) :
    (SignalGauge.joint (h.witness b u hU hw z hm) (h.target e hb v)).Model (s^2) (entryCost b u v) := by
  have hw' : w ≤ entryCost b u v := by unfold entryCost; omega
  have h₀ : u ≤ entryCost b u v := by unfold entryCost; omega
  have h₁ : 0 < entryCost b u v := by unfold entryCost; omega
  have hs : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have hz := Witness.product_model (M := fun a ha => R a.data w (hU a ha))
    (fun a ha => h _ _ (hU a ha)) (fun a ha => (H.size _ _ (hU a ha)).1.mono hs hw')
    (fun a ha => H.lip _ _ (hU a ha)) z hm h₁
  have hy := CompactGauge.Model.realized e (b := b) (h _ _ hb)
    ((H.size _ _ hb).1.mono hs h₀) (H.lip _ _ hb)
  exact (SignalGauge.model_mono hz hw').product (SignalGauge.model_mono hy h₀) h₁

end SarnakK.PrimeTransfer.MarkWave
