module

public import SarnakK.HeckeBridgeLogBackward

/-!
# Construction of the rational logarithm chart with a tower-bounded cost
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
local notation "X₀" => F.space.coord

open PowerGrid MvPolynomial
variable {b j l : ℕ} {x y z a : G}

def logCost (s k : ℕ) := logPrice s k + expPrice s k s

theorem logCost_tower {k : ℕ → ℕ} (s : ℕ) (hk : TowerBound k) :
    TowerBound (fun n => logCost s (k n)) :=
  (logPrice_tower s hk).add (expPrice_tower s s hk)

def Arithmetic.chart (h : F.Arithmetic) : F.LogChart (logCost s k) where
  X := h.logEquiv
  zero := logarithm_zero h
  forward i := by
    obtain ⟨p,hp,he,hv⟩ := h.forward i
    exact ⟨p,hp.mono le_rfl (Nat.le_add_right _ _),he,hv⟩
  backward i := by
    obtain ⟨p,hp,he,hv⟩ := h.backward i
    exact ⟨p,hp.mono le_rfl (Nat.le_add_left _ _),he,hv⟩
  base x y hx := h.log_base (funext hx)
  sectionPoly i := by
    obtain ⟨p,hp,_,he⟩ := h.forward (.inl i)
    let u : F.I → F.space.I := Sum.inl
    have hu : Function.Injective u := Sum.inl_injective
    refine ⟨_,(hp.project hu).mono le_rfl (Nat.le_add_right _ _),?_⟩
    intro x
    change F.principalLog x i = _
    rw [← principal_log (F.sectionAt_projection x) F,principalLog,he]
    symm
    apply eval_project
    · intro j
      change (F.coord (F.sectionAt x)).1 j = _
      rw [F.sectionAt_coord]
    rintro (j|j) hj
    · exact (hj ⟨j,rfl⟩).elim
    change (F.coord (F.sectionAt x)).2 j = 0
    rw [F.sectionAt_coord]
    rfl
  X_eq _ _ := rfl

def LogChart.enlarge (L : F.LogChart b) (hb : b ≤ M) : F.LogChart M where
  X := L.X
  zero := L.zero
  forward i := by
    obtain ⟨p,hp,he,hv⟩ := L.forward i
    exact ⟨p,hp.mono le_rfl hb,he,hv⟩
  backward i := by
    obtain ⟨p,hp,he,hv⟩ := L.backward i
    exact ⟨p,hp.mono le_rfl hb,he,hv⟩
  base := L.base
  sectionPoly i := by
    obtain ⟨p,hp,hv⟩ := L.sectionPoly i
    exact ⟨p,hp.mono le_rfl hb,hv⟩
  X_eq := L.X_eq

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
