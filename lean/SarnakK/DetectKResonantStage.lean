module

public import SarnakK.DetectKHorizontal

/-! # Pulling a stationary horizontal character back to the full cube -/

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


local notation "dK" => Module.finrank ℚ K

def Resonant (e : Coordinates K) (s r D : ℕ) :=
  ∀ B L : ℕ, 11 ≤ B → B^D ≤ L →
    ∀ {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M), X.ExactGrid →
      Control A B → Fintype.card X.I ≤ r →
    ∀ g ψ m, CentralSignal A L g ψ m →
    ∀ T : Stage A L B g, (∀ t, A.Z.z t ∈ T.U.H) →
    ∃ k : X.I → ℤ, Short.size (B^D) k ∧ T.U.Character k ∧
      Weyl.Progression e L (B^D) (χ A k ∘ T.f)

theorem Estimate.resonant (h : Estimate e s) :
    ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
      (∀ r, 0 < D r) ∧ ∀ r, Resonant e s r (D r) := by
  obtain ⟨D,hD,_,h⟩ := h
  let H := chopCost dK s+1
  let E (r) := H+freezeCost s*D r
  refine ⟨E,fun _ hu => (TowerBound.const H).add ((TowerBound.const _).mul (hD _ hu)),
    fun r => Nat.add_pos_left (Nat.succ_pos _) _,?_⟩
  intro r B L hb hl X M A hg hc hr g ψ m hs T ht
  have hp := hc.pos
  have hL : B^chopCost dK s ≤ L := by
    refine (Nat.pow_le_pow_right hp ?_).trans hl
    unfold E H
    omega
  obtain ⟨q,N,hq,hq',hn,hb',hw,a,ha,hF,h₀⟩ := T.freeze hc hg hs hL
  have hB : B ≤ B^freezeCost s := Nat.le_self_pow (by unfold freezeCost; omega) _
  have hN : (B^freezeCost s)^D r ≤ N := by
    rw [← pow_mul]
    exact Nat.le_of_mul_le_mul_left
      (show B^H*B^(freezeCost s*D r) ≤ B^H*N by rw [← pow_add]; exact hl.trans hw)
      (pow_pos hp _)
  obtain ⟨k,hk,hk',hh⟩ := h r _ N (hb.trans hB) hN A hg (hc.mono hB) hr T.U
    (T.short.mono hB) ht _ (site_path T.main a q) (fun _ => T.member _) _ _ hF h₀
  have hu : q ≤ B^H := hq'.trans (Nat.pow_le_pow_right hp (by unfold H chopCost; omega))
  have hP : 0 < (B^freezeCost s)^D r := by positivity
  have he : B^E r = B^H*(B^freezeCost s)^D r := by unfold E; rw [pow_add,pow_mul]
  rw [he]
  exact ⟨k,fun i => (hk i).trans (Nat.le_mul_of_pos_left _ (pow_pos hp H)),hk',
    compose_progression (f := χ A k ∘ T.f) hh hP ha hq hu hb'.le hw⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
