module

public import SarnakK.DetectKDrop

/-! # Iterating horizontal descent at most once per dimension -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {m : ℤ} {ψ : X.G → ℂ} {D : ℕ}

theorem factors_mono (hf : factors A L B g) (hb : B ≤ P) : factors A L P g := by
  obtain ⟨H,hH,hp,ε,hε,f,hh,γ,hγ,h₁,h₂,h₃,hs,⟨q,hq,hq',hr⟩,hu,he⟩ := hf
  exact ⟨H,hH,hp.mono hb,ε,hε,f,hh,γ,hγ,h₁,h₂,h₃,fun t ht j hj =>
    (hs t ht j hj).trans (by gcongr),⟨q,hq,hq'.trans hb,hr⟩,hu,he⟩

def roundCost (s D n : ℕ) := (D+terminalCost s)^(n+1)

theorem Drop.finish (h : Drop e s r D) (hd : 0 < D)
    (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hs : CentralSignal A L g ψ m)
    (n : ℕ) (T : Stage A L B g) (hh : T.U.rank ≤ n) (hA : Control A B)
    (hb : 11 ≤ B) (hl : B^roundCost s D n ≤ L) :
    factors A L (B^roundCost s D n) g := by
  induction n generalizing B with
  | zero =>
    rw [roundCost,pow_one] at hl ⊢
    by_cases ht : ∀ t, A.Z.z t ∈ T.U.H → t = 0
    · exact factors_mono (T.terminal hA ht) (Nat.pow_le_pow_right hA.pos (Nat.le_add_left _ _))
    have hw := Nat.pow_le_pow_right hA.pos (Nat.le_add_right D (terminalCost s))
    obtain ⟨T',ht'⟩ := h B L hb (hw.trans hl) A hg hA hr g ψ m hs T (T.central ht)
    omega
  | succ n ih =>
    have hv : 0 < D+terminalCost s := Nat.add_pos_left hd _
    have hw : D+terminalCost s ≤ roundCost s D (n+1) := Nat.le_self_pow (by omega) _
    by_cases ht : ∀ t, A.Z.z t ∈ T.U.H → t = 0
    · exact factors_mono (T.terminal hA ht)
        (Nat.pow_le_pow_right hA.pos ((Nat.le_add_left _ _).trans hw))
    have hi := Nat.pow_le_pow_right hA.pos ((Nat.le_add_right _ _).trans hw)
    obtain ⟨T',ht'⟩ := h B L hb (hi.trans hl) A hg hA hr g ψ m hs T (T.central ht)
    have h₁ : B^D ≤ B^(D+terminalCost s) := Nat.pow_le_pow_right hA.pos (Nat.le_add_right _ _)
    have h₂ : B ≤ B^(D+terminalCost s) := Nat.le_self_pow hv.ne' _
    rw [roundCost,pow_succ' _ (n+1),pow_mul] at hl ⊢
    exact ih (T'.enlarge h₁) (show T'.U.rank ≤ n by omega) (hA.mono h₂) (hb.trans h₂) hl

theorem Estimate.integral (h : Estimate e s) : IntegralCentralEstimate e s := by
  obtain ⟨D,hD,hd,h⟩ := h.drop
  refine ⟨fun r => price s r*roundCost s (D r) r,?_,?_,?_⟩
  · intro u hu
    exact (price_tower hu).mul (((hD u hu).add (TowerBound.const _)).variable_pow
      (hu.add (TowerBound.const 1)))
  · intro r
    exact Nat.mul_pos (by unfold price; omega) (pow_pos (Nat.add_pos_left (hd r) _) _)
  intro r M L hm hl X A hg hr g ψ m hs
  have hc := control A hr (by omega)
  let T := Stage.start A hc.pos L hs.path hs.initial
  rw [pow_mul] at hl ⊢
  exact (h r).finish (hd r) hg hr hs r T (T.U.rank_le.trans hr) hc (hm.trans hc.height) hl

theorem Estimate.central (h : Estimate e s) : CentralEstimate e s :=
  h.integral.central

theorem Estimate.graphs (h : Estimate e s) : Lifting.Bundle.Flag.GraphDetection e s :=
  h.integral.graphs

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
