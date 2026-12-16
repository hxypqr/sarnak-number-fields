module

public import SarnakK.CornerDensity
public import SarnakK.CornerFinite
public import SarnakK.CornerFamily

/-!
# A uniform local probe from finite corner codes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open DifferenceLaw
open scoped ComplexConjugate
variable {N H s : ℕ} {B : Finset (𝓞 K)}

set_option maxHeartbeats 1800000 in
theorem local_from_corners (A : BallSupply K) (e : Coordinates K)
    {S : Set (𝓞 K → ℂ)} (hs : 2 ≤ s) (ht : CornerFamily S s) : RangeLocal A e S s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨C,D,hC,hD,hb⟩ := corner_density e
  intro u hu hp
  obtain ⟨m,hm,ht'⟩ := ht (fun n => 32*u n) ((TowerBound.const 32).mul hu)
    (fun n => Nat.mul_pos (by decide) (hp n))
  let Q := cornerFactor (j+2)
  let η (n : ℕ) := ((probeLoss (j+2) dK C Q (u n) (m n):ℝ)⁻¹)^(2^(j+2):ℕ)
  refine ⟨η,fun n => max D (stepDivisor dK C (u n)),?_,probe_tower _ _ _ _ hu hm,
    (TowerBound.const D).maximum (divisor_tower _ _ hu),?_⟩
  · intro n
    have h := probeLoss_pos (j+2) dK (m n) hC (cornerFactor_pos (j+2)) (hp n)
    unfold η Q
    positivity
  intro n i hi k hk P hP h hh F hF p r hr
  have hd : p.val ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr
    (A.bounds (2^i) p (hP p.property)).1.ne_zero
  have hmax := hi.trans hh.index_le
  obtain ⟨hm',hb'⟩ := hb A (2^i) h (le_trans (le_max_left _ _) hmax) p
    (hP p.property) r
  obtain ⟨g,hg,q,hq⟩ := strong_slice hd hr
  have hl : stepDivisor dK C (u n) ≤ D*h :=
    ((le_max_right _ _).trans hmax).trans (Nat.le_mul_of_pos_left _ hD)
  exact corner_finite e hC (hp n) hk hl hb' hm'
    (fun x hx => extendWord_unit hF _ ((mem_sliceSupport _ _ _ hd x).mp hx))
    (ht' n g hg) q hq

end SarnakK.PrimeTransfer.MarkWave
