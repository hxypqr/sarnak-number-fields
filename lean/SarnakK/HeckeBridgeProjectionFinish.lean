module

public import SarnakK.HeckeBridgeProjectionAcross
public import SarnakK.HeckeBridgeProjectedChild
public import SarnakK.HeckeBridgeDetections

/-!
# Projected transport from additive layer coordinates and scalar recurrence
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

variable {A : BallSupply K}

/-- Geometric data for the successive vector quotients, before a
base path or a local decomposition has been specified. -/
def AdmitsPlanes (A : BallSupply K) (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ (l : ℕ) (C t : ℕ → ℕ) (p : ℕ → ℕ → ℕ), TowerBound C ∧ TowerBound t ∧ Price p ∧
      ∀ n i, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} {ξ c : ℝ} {h : ℕ},
        A.Cell i ξ c P → SideRange i h →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k b : ℕ} (F : Flag e S (d+1) k s),
        F.Arithmetic → k ≤ u n →
      ∀ (y : SubgroupModel F b), b ≤ u n →
        ∃ U, Plan F P i h (C n) (p n) U y.T.image l ∧ U l = y.T.image


theorem projected_of_planes (hr : ScalarRecurrence A e s) (hc : AdmitsPlanes A e s) :
    ProjectedTransport A e s := by
  intro u hu hu'
  obtain ⟨l,C,t,p,hC,ht,hp,ha⟩ := hc u hu hu'
  let T (n) := (l+1)*u n
  have hT : TowerBound T := (TowerBound.const (l+1)).mul hu
  have hT' (n) : 0 < T n := Nat.mul_pos (Nat.succ_pos _) (hu' n)
  obtain ⟨t',W,ht',hW,hw⟩ := across hr hp l u C T hu hC hT hT'
  obtain ⟨V,hV,hv⟩ := triple_tower hu (fun n b _ _ => SubgroupModel.intrinsic b s (W n))
    (fun _ _ _ hb _ _ => SubgroupModel.intrinsic_tower hb (TowerBound.const s) hW)
  let Y (n) := V n + W n
  refine ⟨fun n => t n + t' n,Y,ht.add ht',hV.add hW,?_⟩
  intro n i hi P _ ξ c h he hh G B _ _ _ _ S d k b F hF hx hk y hb z r hz hr hr'
  change t n + t' n ≤ i at hi
  obtain ⟨U,a,hu⟩ := ha n i (by omega) he hh F hF hk y hb
  obtain ⟨m⟩ := hw n i (by omega) he hh hF hx hk a
  rw [hu] at m
  have h₀ : SubgroupModel.intrinsic b s (W n) ≤ Y n :=
    (hv n b b b hb hb hb).trans (Nat.le_add_right _ _)
  have h₁ : W n ≤ Y n := Nat.le_add_left _ _
  refine ⟨m.relax h₁ (exceptional_cost (hu' n) (hT' n)
    (Nat.mul_le_mul_right _ (Nat.le_succ _))) ?_ ?_ ?_⟩
  · intro x p' h
    exact Admits.relax h (fun _ _ h' => pack_smooth h' hz)
      (fun _ _ h' => pack_rational h' (Nat.dvd_factorial hr hr'))
  · intro x p' h
    exact Admits.relax h (fun _ hy h' => pack_smooth (y.transfer_smooth hy h') h₀)
      (fun _ hy h' => pack_increase (y.transfer_rational hy h') h₀)
  intro p' h
  exact Admits.relax h (fun _ _ h' => pack_smooth h' h₁)
    (fun _ _ h' => pack_increase h' h₁)

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
