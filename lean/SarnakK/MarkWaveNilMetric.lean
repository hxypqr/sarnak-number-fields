module

public import SarnakK.MarkWaveGaugeProducts
public import SarnakK.MarkWaveSignalLift
public import SarnakK.RaisingBridgeNilFamily

/-!
# Bounded geometry of an arbitrary product of nilsequence witnesses
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {U : Finset Letter} {s D n r : ℕ}

def SignalGauge.of_size (e : Coordinates K) {b : Letter} {M : Realization b.data}
    (h : NilSize M s D) : SignalGauge (GroupSignal.realization e b M) D :=
  realization e h.exactAction h.modulus

namespace Witness

variable {M : ∀ b ∈ U, Realization b.data}

def gauge (h : ∀ b hb, NilSize (M b hb) s D) (z : Witness e U) :
    SignalGauge (asGroupPath M z).toGroupSignal D := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none =>
    exact SignalGauge.phase (Z := GroupPath.constant e) (SignalGauge.constant e D) a ha
  | some i =>
    exact SignalGauge.phase (Z := GroupPath.from_uniform i.val (M i.val i.property)
      (e := e) (x := x) hx) (SignalGauge.of_size e (b := i.val) (h i.val i.property)) a ha

def productGauge (h : ∀ b hb, NilSize (M b hb) s D) (z : Fin n → Witness e U) (hn : 0 < n) :
    SignalGauge (productPath M z hn).toGroupSignal D :=
  SignalGauge.tuple (V := fun i => asGroupPath M (z i)) (fun i => gauge h (z i)) hn

theorem dim (M : ∀ b ∈ U, Realization b.data)
    (h : ∀ b ∈ U, b.data.dim ≤ r) (z : Witness e U) :
    Fintype.card (asGroupPath M z).space.I ≤ r := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none =>
    change Fintype.card (Fin 0) ≤ r
    simp
  | some i =>
    change Fintype.card (Fin i.val.data.dim) ≤ r
    simpa only [Fintype.card_fin] using (h i.val i.property)

theorem product_dim (M : ∀ b ∈ U, Realization b.data)
    (h : ∀ b ∈ U, b.data.dim ≤ r) (z : Fin n → Witness e U) (hn : 0 < n) :
    Fintype.card (productPath M z hn).space.I ≤ n*r := by
  change Fintype.card (Σ i, (asGroupPath M (z i)).space.I) ≤ _
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ => r) (fun i _ => dim M h (z i))).trans_eq ?_
  simp

theorem joint_dim (M : ∀ b ∈ U, Realization b.data)
    (h : ∀ b ∈ U, b.data.dim ≤ r) (z : Fin n → Witness e U) (hn : 0 < n)
    (b : Letter) (Y : Realization b.data) :
    Fintype.card ((productPath M z hn).space.product
      (GroupSignal.realization e b Y).space).I ≤ n*r+b.data.dim := by
  change Fintype.card ((productPath M z hn).space.I ⊕ Fin b.data.dim) ≤ _
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add_right (product_dim M h z hn) _

end Witness
end SarnakK.PrimeTransfer.MarkWave
