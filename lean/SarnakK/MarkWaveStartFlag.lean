module

public import SarnakK.MarkWaveProductFlag
public import SarnakK.MarkWaveStart
public import SarnakK.MarkWaveProper

/-!
# Initial flag with a fixed bound on the filtration order

Only the number of coordinates and coefficient heights vary with
the desired accuracy. The witness and target degrees are bounded
by the square of the fixed initial order.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {Ψ : Presentation → ℕ → Prop} {R : Realizes Ψ}
    {s D u v w m n : ℕ} {U : Finset Letter} {b : Letter} {h : Sized R}

theorem Witness.weights {M : ∀ b ∈ U, Realization b.data}
    (hs : ∀ b hb, NilSize (M b hb) s D ∧ b.data.degree ≤ s) (z : Witness e U) :
    ∀ i, (asGroupPath M z).space.degree i ≤ s^2 := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none => exact fun i => Fin.elim0 i
  | some i =>
    intro j
    rw [sq]
    exact Nat.mul_le_mul (hs i.val i.property).2 ((hs i.val i.property).1.weight j)

theorem Witness.product_weights {M : ∀ b ∈ U, Realization b.data}
    (hs : ∀ b hb, NilSize (M b hb) s D ∧ b.data.degree ≤ s)
    (z : Fin m → Witness e U) (hm : 0 < m) :
    ∀ i, (productPath M z hm).space.degree i ≤ s^2 :=
  fun i => (z i.1).weights hs i.2

structure Order (R : Realizes Ψ) (s : ℕ) : Prop where
  size : ∀ p u (h : Ψ p u), NilSize (R p u h) s u ∧ p.degree ≤ s
  lip : ∀ p u, Ψ p u → 1 ≤ p.L
  positive : ∀ p u, Ψ p u → 0 < p.degree

namespace Order

def witnessPath (R : Realizes Ψ) (hU : Presented Ψ U w) (z : Fin m → Witness e U) (hm : 0 < m) :=
  Witness.productPath (fun a ha => R a.data w (hU a ha)) z hm

def flag (H : Order R s) (h : Sized R) (hb : Ψ b.data u)
    (hU : Presented Ψ U w) (hw : w ≤ v) (hu : ∀ a ∈ U, SmallLetter a v)
    (z : Fin m → Witness e U) (hm : 0 < m) (hm' : m ≤ v) :
    let _ : PseudoMetricSpace ((witnessPath R hU z hm).space.G × (GroupSignal.realization e b (R b.data u hb)).space.G) := (SignalGauge.joint (h.witness b u hU hw z hm) (h.target e hb v)).toGauge.metric
    Bundle.Flag e ((witnessPath R hU z hm).bundle (GroupSignal.realization e b (R b.data u hb)) b.data.dim) b.data.dim (entryCost b u v) (s^2) := by
  have h₀ : u ≤ (entryCost b u v) := by unfold entryCost; omega
  refine SignalGauge.productFlag (b := b) (M := R _ _ hb) (Z := witnessPath R hU z hm)
    (h.witness b u hU hw z hm) (h _ _ hb) h₀
    ((H.size _ _ hb).1.mono le_rfl h₀) (H.size _ _ hb).2
    (Witness.product_weights (M := fun a ha => R a.data w (hU a ha))
      (fun a ha => H.size _ _ (hU a ha)) z hm) ?_
  refine (Nat.add_le_add_right (Witness.product_dim (fun a ha => R a.data w (hU a ha)) (fun a ha => (hu a ha).dim) z hm) _).trans ?_
  have hh : m*v ≤ v^2 := by rw [sq]; exact Nat.mul_le_mul_right v hm'
  unfold entryCost
  omega

variable (H : Order R s) (h : Sized R) (hb : Ψ b.data u)
    (hU : Presented Ψ U w) (hw : w ≤ v) (hu : ∀ a ∈ U, SmallLetter a v)
    (z : Fin m → Witness e U) (hm : 0 < m) (hm' : m ≤ v)

local notation "Z" => witnessPath R hU z hm
local notation "Y" => GroupSignal.realization e b (R b.data u hb)
local notation "A" => SignalGauge.joint (h.witness b u hU hw z hm) (h.target e hb v)
local notation "C" => entryCost b u v

include H hu in
theorem representatives :
    let _ : PseudoMetricSpace ((Z).space.G × (Y).space.G) := (A).toGauge.metric
    Representatives ((Z).bundle Y b.data.dim).Γ (conjugateCost C (s^2) C) := by
  have hw' : w ≤ C := by unfold entryCost; omega
  have h₀ : u ≤ C := by unfold entryCost; omega
  have hs : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have hz := Witness.product_translates (M := fun a ha => R a.data w (hU a ha))
    (fun a ha => h _ _ (hU a ha)) (fun a ha => (H.size _ _ (hU a ha)).1.mono hs hw')
    (fun a ha => (hu a ha).dim.trans (show v ≤ C by unfold entryCost; omega))
    (fun a ha => H.lip _ _ (hU a ha)) z hm
  have hy := CompactGauge.Translates.uniform e (b := b) (h _ _ hb)
    ((H.size _ _ hb).1.mono hs h₀) (show b.data.dim ≤ C by unfold entryCost; omega) (H.lip _ _ hb)
  have hz' : (h.witness b u hU hw z hm).toCompactGauge.Translates (conjugateCost C (s^2) C) :=
    ⟨hz.bounded,hz.conjugate⟩
  have hy' : (h.target e hb v).toCompactGauge.Translates (conjugateCost C (s^2) C) :=
    ⟨hy.bounded,hy.conjugate⟩
  exact (hz'.product hy').reps (conjugateCost_pos _ _ _)

end Order
end SarnakK.PrimeTransfer.MarkWave
