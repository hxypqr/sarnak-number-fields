module

public import SarnakK.MarkWaveInduction
public import SarnakK.MarkWaveJoint

/-!
# Entering the kernel induction from the actual product trajectory

The family for the induction may depend on the fixed target and
on the entire sequence of incoming bounds. Its index is independent
of the prime cell and the witnesses.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev Lifting LiftProblem
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : BallSupply K} {Ψ : Presentation → ℕ → Prop} {R : Realizes Ψ}

def ProductKernel (A : BallSupply K) (e : Coordinates K) (R : Realizes Ψ) : Prop :=
  ∀ (b : Letter) (u : ℕ) (hb : Ψ b.data u), 0 < b.data.dim →
    ∀ v : ℕ → ℕ, TowerBound v → (∀ n, 0 < v n) →
    ∃ C : KernelClass e, C.Descent A ∧ ∃ l s : ℕ → ℕ,
      TowerBound l ∧ TowerBound s ∧ (∀ n, v n ≤ l n) ∧
      ∀ n i : ℕ, s n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
        A.Cell i ξ (v n:ℝ)⁻¹ P → SideRange i h →
        ∀ {k m : ℕ}, k ≤ v n → ∀ {U : Finset Letter}, (∀ a ∈ U, SmallLetter a (v n)) →
        ∀ w, w ≤ v n → ∀ hU : Presented Ψ U w, ∀ z : Fin m → Witness e U,
        ∀ hm : 0 < m, m ≤ v n →
        C.holds ((Witness.productPath (fun a ha => R a.data w (hU a ha)) z hm).problem
          (GroupSignal.realization e b (R b.data u hb)) b.data.dim k P (2^i*h)) n (l n)

theorem ProductKernel.bundle (h : ProductKernel A e R) : BundleRange A e R := by
  intro b u hb hd v hv hp
  obtain ⟨C,hC,l,s,hl,hs,hvl,ht⟩ := h b u hb hd v hv hp
  obtain ⟨t,ht',hc⟩ := hC.uniform b.data.dim l hl (fun n => (hp n).trans_le (hvl n))
  refine ⟨_,hs.maximum ht',?_⟩
  intro n i hi P _ ξ m H hm k a hk U hU w hw hu z hz ha
  obtain ⟨his,hit⟩ := max_le_iff.mp hi
  have hj := ht n i his H hm hk hU w hw hu z hz ha
  exact LiftComparison.weaken (hc n i hit H hm _ hj le_rfl)
    (inv_anti₀ (Nat.cast_pos.mpr (hp n)) (Nat.cast_le.mpr (hvl n)))

theorem ProductKernel.rows {T : Finset Letter} {u : ℕ}
    (h : ProductKernel A e R) (hT : Presented Ψ T u)
    (hp : RangeProbeOn A e (weightedWaves e T (profile R hT)) (Presented Ψ)) :
    RangeRows A e (weightedWaves e T (profile R hT)) :=
  h.bundle.rows hT hp

end SarnakK.PrimeTransfer.MarkWave
