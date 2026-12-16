module

public import SarnakK.HeckeBridgeRelativeFields
public import SarnakK.HeckeBridgeProjectedSizes
public import SarnakK.HeckeBridgeRayValues

/-!
# Quantitative lattice control in logarithmic quotient coordinates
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

variable {b j l m : ℕ}

def fieldDen (s b W : ℕ) := cost b.factorial s W.factorial

def raiseDen (s b W : ℕ) := Interpolation.gridCost (fieldDen s b W) 1 s

theorem fieldDen_pos (s b W : ℕ) : 0 < fieldDen s b W :=
  cost_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem raiseDen_pos (s b W : ℕ) : 0 < raiseDen s b W :=
  gridCost_pos (fieldDen_pos _ _ _) Nat.one_pos

theorem Arithmetic.read_den (ha : F.Arithmetic) (hb : logCost s k ≤ b)
    (hs : (F.pack N W).rational x) : Fields.Rational (ha.field x) (fieldDen s b W) := by
  obtain ⟨f,hf,he,h⟩ := hs
  have hx : x ∈ S.image := ⟨f,hf,he⟩
  intro t i
  obtain ⟨p,hp,_,hp'⟩ := (ha.chart.enlarge hb).forward (.inl i)
  rw [ha.field_val hx,← he,F.logPoint_map]
  change Denom _ ((ha.chart.enlarge hb).X _ _)
  rw [hp']
  have h' : Related X 1 W.factorial (f t) (f t) := h rfl
  exact denom_of_cong (hp.common.eval h')

theorem Arithmetic.write_den (ha : F.Arithmetic) (hb : logCost s k ≤ b)
    {z : Fields e s F.I} (hz : Fields.Graded z F.baseWeight)
    (hs : Fields.Rational z W.factorial) (N : ℕ) :
    (F.pack N (raiseDen s b W)).rational (ha.raised z) := by
  refine ⟨_,ha.raised_path hz,fun _ => rfl,?_⟩
  intro m a c hac i
  apply Cong.enlarge _ (Nat.dvd_factorial (raiseDen_pos _ _ _) le_rfl)
  apply ray_cong (F.profile (ha.raised_path hz) i).rays _ hac
  intro t
  obtain ⟨p,hp,_,hp'⟩ := (ha.chart.enlarge hb).backward i
  rw [hp',show (ha.chart.enlarge hb).X (ha.exponential _) = F.zeroExtend (z.val t)
    from ha.log_exp _]
  have h : ∀ j, Cong 1 W.factorial (F.zeroExtend (z.val t) j) (F.zeroExtend (z.val t) j) := by
    rintro (j|j)
    · obtain ⟨a,ha⟩ := hs t j
      exact Cong.same ha
    exact Cong.zero
  exact denom_of_cong (hp.common.eval h)

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
