module

public import SarnakK.MarkWaveEntry
public import SarnakK.MarkWaveInitial
public import SarnakK.RaisingBridgeNilSize

/-!
# Uniform entry costs for a finite-list inverse theorem

The witness product has at most the square of the input parameter
many coordinates. The section and regularity estimates cost at most
one additional quadratic enlargement.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : BallSupply K} {Ψ : Presentation → ℕ → Prop} {R : Realizes Ψ}

def Sized (R : Realizes Ψ) : Prop := ∀ p u (h : Ψ p u), NilSize (R p u h) u u

theorem Sized.integral (h : Sized R) (p u) (hp : Ψ p u) :
    IntegralModel (R p u hp) := (h p u hp).model

def entryCost (b : Letter) (u v : ℕ) := v^2+b.data.dim+u+v+4

theorem entry_tower (b : Letter) (u : ℕ) {v : ℕ → ℕ} (hv : TowerBound v) :
    TowerBound (fun n => entryCost b u (v n)) :=
  ((((hv.pow 2).add (TowerBound.const b.data.dim)).add (TowerBound.const u)).add hv).add
    (TowerBound.const 4)

variable {b : Letter} {u v w : ℕ} {U : Finset Letter}

def Sized.witness (h : Sized R) (b : Letter) (u : ℕ)
    (hU : Presented Ψ U w) (hw : w ≤ v) {m : ℕ} (z : Fin m → Witness e U) (hm : 0 < m) :
    SignalGauge (Witness.productPath (fun a ha => R a.data w (hU a ha)) z hm).toGroupSignal
      (entryCost b u v) :=
  (Witness.productGauge (M := fun a ha => R a.data w (hU a ha))
    (fun a ha => h a.data w (hU a ha)) z hm).mono (by unfold entryCost; omega)

def Sized.target (h : Sized R) (e : Coordinates K) (hb : Ψ b.data u) (v : ℕ) :
    SignalGauge (GroupSignal.realization e b (R b.data u hb)) (entryCost b u v) :=
  (SignalGauge.of_size e (b := b) (h b.data u hb)).mono (by unfold entryCost; omega)

def Starts (A : BallSupply K) (e : Coordinates K) (h : Sized R) : Prop :=
  ∀ (b : Letter) (u : ℕ) (hb : Ψ b.data u), 0 < b.data.dim →
    ∀ v : ℕ → ℕ, TowerBound v → (∀ n, 0 < v n) →
    ∃ Q : Bundle.Predicate K, (Bundle.Kernel e Q).Descent A ∧
      ∀ (n m : ℕ) (U : Finset Letter), (∀ a ∈ U, SmallLetter a (v n)) →
      ∀ (w : ℕ) (hw : w ≤ v n) (hU : Presented Ψ U w) (z : Fin m → Witness e U)
        (hm : 0 < m), m ≤ v n →
      SignalGauge.Shape Q (h.witness b u hU hw z hm) (h.target e hb (v n)) b.data.dim n

theorem Starts.kernel {h : Sized R} (hs : Starts A e h) : ProductKernel A e R := by
  intro b u hb hd v hv hp
  obtain ⟨Q,hQ,hq⟩ := hs b u hb hd v hv hp
  have hc := ((entry_tower b u hv).add (TowerBound.const 1)).pow 2
  refine ⟨_,hQ,_,_,hc,TowerBound.const 0,?_,?_⟩
  · intro n
    exact (show v n ≤ entryCost b u (v n)+1 by unfold entryCost; omega).trans
      (Nat.le_self_pow (by decide) _)
  intro n i _ P _ ξ l H _ k m hk U hU w hw hu z hm hm'
  have hn : ∀ d : ↥P, d.val ≠ 0 := by
    intro d he
    exact (H.prime _ d.property).ne_zero (by rw [he]; simp)
  apply (hq n m U hU w hw hu z hm hm').holds hd hn (by unfold entryCost; omega)
    (by unfold entryCost; omega)
  refine (Witness.joint_dim _ (fun a ha => (hU a ha).dim) z hm b _).trans ?_
  have hi : m*v n ≤ v n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm'
  unfold entryCost
  omega

theorem Starts.rows {h : Sized R} (hs : Starts A e h) {T : Finset Letter}
    (hT : Presented Ψ T u)
    (hp : RangeProbeOn A e (weightedWaves e T (profile R hT)) (Presented Ψ)) :
    RangeRows A e (weightedWaves e T (profile R hT)) :=
  hs.kernel.rows hT hp

end SarnakK.PrimeTransfer.MarkWave
