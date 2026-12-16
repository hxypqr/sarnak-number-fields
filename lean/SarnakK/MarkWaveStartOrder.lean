module

public import SarnakK.MarkWaveStartFlag

/-!
# From arithmetic flags and subgroup catalogues to all range rows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {A : BallSupply K}
    {Ψ : Presentation → ℕ → Prop} {R : Realizes Ψ}
    {s : ℕ} {h : Sized R} {H : Order R s} {Q : Bundle.Tag e (s^2)}

namespace Order

def Initial (H : Order R s) (h : Sized R) (Q : Bundle.Tag e (s^2)) : Prop :=
  ∀ {b : Letter} {u v w m n : ℕ} {U : Finset Letter} (hb : Ψ b.data u)
    (hU : Presented Ψ U w) (hw : w ≤ v) (hu : ∀ a ∈ U, SmallLetter a v)
    (z : Fin m → Witness e U) (hm : 0 < m) (hm' : m ≤ v),
    let a := SignalGauge.joint (h.witness b u hU hw z hm) (h.target e hb v)
    let _ : PseudoMetricSpace ((witnessPath R hU z hm).space.G ×
      (GroupSignal.realization e b (R b.data u hb)).space.G) := a.toGauge.metric
    let _ : IsIsometricSMul ((witnessPath R hU z hm).space.G ×
      (GroupSignal.realization e b (R b.data u hb)).space.G)ᵐᵒᵖ
      ((witnessPath R hU z hm).space.G ×
      (GroupSignal.realization e b (R b.data u hb)).space.G) := a.toGauge.isometric
    Q (H.flag h hb hU hw hu z hm hm') n

theorem starts (hi : H.Initial h Q) (hc : Q.Closed) (hp : Q.Proper A) : Starts A e h := by
  intro b u hb _ v _ _
  refine ⟨Q.family,hp.descent hc,?_⟩
  intro n m U hu w hw hU z hm hm'
  let a := SignalGauge.joint (h.witness b u hU hw z hm) (h.target e hb (v n))
  let _ : PseudoMetricSpace ((witnessPath R hU z hm).space.G ×
    (GroupSignal.realization e b (R b.data u hb)).space.G) := a.toGauge.metric
  let _ : IsIsometricSMul ((witnessPath R hU z hm).space.G ×
    (GroupSignal.realization e b (R b.data u hb)).space.G)ᵐᵒᵖ
    ((witnessPath R hU z hm).space.G ×
    (GroupSignal.realization e b (R b.data u hb)).space.G) := a.toGauge.isometric
  exact ⟨b.data.dim,H.flag h hb hU hw hu z hm hm',hi hb hU hw hu z hm hm',
    H.representatives h hb hU hw hu z hm⟩

end Order
end SarnakK.PrimeTransfer.MarkWave
