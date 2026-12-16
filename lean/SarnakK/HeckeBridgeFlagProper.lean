module

public import SarnakK.HeckeBridgeDetections
public import SarnakK.HeckeBridgeFlagBudgets
public import SarnakK.MarkWaveCandidateTower
public import SarnakK.MarkWaveProper

/-!
# From projected transport and normalized detections to the kernel induction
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

variable {A : BallSupply K}

theorem proper_of_transport (h₁ : Detections e s) (h₂ : ProjectedTransport A e s) :
    Tag.Proper (RationalFlag e s) A := by
  intro u D hu hD hu'
  let U (n) := 8*u n
  have hU : TowerBound U := (TowerBound.const 8).mul hu
  have hU' (n) : 0 < U n := Nat.mul_pos (by decide) (hu' n)
  obtain ⟨C,hC⟩ := inverse_at e
  obtain ⟨t,b,J,Q,ht,hb,hJ,hQ,hd⟩ := h₁ U hU hU'
  obtain ⟨V,hV,hv⟩ := before_transport dK s C hU hD hb hJ hQ
  obtain ⟨T,Y,hT,hY,hy⟩ := h₂ V hV (fun n => (hv n).1)
  obtain ⟨R,hR,hr⟩ := after_transport dK s C hV hY
  obtain ⟨w,hw,hw'⟩ := candidate_tower hR (TowerBound.const s)
  let v (n) := 4*u n + J n * Y n + w n
  let t' (n) := t n + T n + V n + (s+1)
  refine ⟨v,w,t',(((TowerBound.const 4).mul hu).add (hJ.mul hY)).add hw,hw,
    ((ht.add hT).add hV).add (TowerBound.const _),fun n => by unfold v; omega,?_⟩
  intro n i hi P _ ξ c h L hc hh hD' hL hL' G B _ _ _ _ S d k F hF hs hk
  change F.Arithmetic at hF
  dsimp only [t'] at hi hL
  have hk' : k ≤ U n := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) (k+1)
    unfold U
    omega
  obtain ⟨I,_,m,y,hI,hm,hf⟩ := hd n L (by omega) hL' F hF hk'
  obtain ⟨hvp,huv,hbv,hjv,hcost⟩ := hv n
  obtain ⟨hth,hsc,hrat⟩ := hcost k hk'
  obtain ⟨hvr,hqr,hℓ⟩ := hr n
  let W := scaleCost dK s k (Q n) C (U n) (D n)
  let r := rationalBound s k (Q n) (U n)
  have hr' : 0 < r := restoredCost_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  let q := r*(Y n).factorial
  have hq : 0 < q := Nat.mul_pos hr' (Nat.factorial_pos _)
  have hb' (j) := (hm j).trans hbv
  have hkv := hk'.trans huv
  have hhh : s+1 ≤ h := by
    have h₀ : (i+1)^7 ≤ h := hh.2.elim (fun x => x.1)
      (fun x => (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)).trans x)
    have h₀' := Nat.le_self_pow (by decide : 7 ≠ 0) (i+1)
    omega
  have ha (j) : (y j).Accepts q (R n) n (v n) (w n) := by
    intro g hg
    obtain ⟨h',h''⟩ := hw' n _ _ _ _ _ (((y j).scale.trans hkv).trans hvr)
      ((hb' j).trans hvr) (hkv.trans hvr) (hqr _ hrat) le_rfl
    exact (y j).bounded hq (h'.trans (Nat.le_add_left _ _)) h'' hg
  refine catalogue (u := U n) (W := Y n) (Z := Y n)
    (r := (Y n).factorial) (z := (Y n).factorial)
    (count := Y n) (δ := (V n:ℝ)⁻¹)
    y hF (hC hc) hhh hD' (hth.trans (by omega))
    (fun j => hℓ k (m j) W hkv (hb' j) hsc)
    hq (dvd_mul_right _ _) (dvd_mul_left _ _) (dvd_mul_left _ _) ha ?_ ?_
    (exceptional_cost (hU' n) hvp ((Nat.mul_le_mul_right _ hI).trans hjv)) hf
  · intro j
    exact hy n i (by omega) hc hh F hF hs.base hkv (y j) (hb' j) W r hsc hr' hrat
  exact (Nat.mul_le_mul_right _ hI).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem descent_of_transport (h₁ : Detections e s) (h₂ : ProjectedTransport A e s) :
    (Kernel e (Tag.family (RationalFlag e s))).Descent A :=
  (proper_of_transport h₁ h₂).descent (RationalFlag.closed e s)

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
