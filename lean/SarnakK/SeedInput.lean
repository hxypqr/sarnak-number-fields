module

public import SarnakK.SeedObservation
public import SarnakK.SeedCylinder

/-!
# One entry in the public seed message

The shifted reads for every original site i use the same time tests.
For the m-th residue of the preimage under d, transmit the residue at
norm(d) times m. The addition by i is performed by the decoder.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory Seed
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K} {n : ℕ} {J : Finset K}
local notation "Y" => TimedOrbit K
local notation "VTime" => (Fin (Module.finrank ℚ K) → ℝ)

abbrev SeedEntry (hd : d ≠ 0) (n : ℕ) :=
  BaseCode (fun m => SeedLayer K (undoModulus hd m)) n

def seedEntry (e : Coordinates K) (hd : d ≠ 0) (n : ℕ) (y : Y) : SeedEntry hd n :=
  baseCode n ((timeMulEquiv e hd).symm y.1,fun m => y.2.2 (undoModulus hd m))

theorem seedEntry_measurable (e : Coordinates K) (hd : d ≠ 0) (n : ℕ) :
    Measurable (seedEntry e hd n) := by
  refine (baseCode_measurable (V := VTime) (R := fun m => SeedLayer K (undoModulus hd m)) n).comp ?_
  exact (((timeMulEquiv e hd).symm.continuous.measurable.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun m =>
      (measurable_pi_apply (undoModulus hd m)).comp (measurable_snd.comp measurable_snd)))

def entryDecode (e : Coordinates K) (hd : d ≠ 0) (c : SeedEntry hd n) (i : 𝓞 K) :
    SeedCode K n :=
  (c.1,fun j => undoLayer e hd (layer j.val) (fun k => c.2 j k + (e i k : ℤ)))

theorem entryDecode_eq (e : Coordinates K) (hd : d ≠ 0) (n : ℕ) (y : Y) (i : 𝓞 K) :
    entryDecode e hd (seedEntry e hd n y) i =
      baseCode n (seedBase e hd (timedData K (timedShift e i y))) := rfl

def entryRead (e : Coordinates K) (hd : d ≠ 0) (c : SeedEntry hd n)
    (g : SeedCode K n × (↥J → ℝ) → ℝ) (i : 𝓞 K) (b : ↥J → Bool) : ℝ :=
  weight .liouville d * g (entryDecode e hd c i,
    fun j => weight .liouville d * (if b j then (1:ℝ) else -1))

theorem entryRead_bound (e : Coordinates K) (hd : d ≠ 0) (c : SeedEntry hd n)
    {g : SeedCode K n × (↥J → ℝ) → ℝ} (hg : ∀ z, |g z| ≤ 1) (i : 𝓞 K) (b : ↥J → Bool) :
    |entryRead e hd c g i b| ≤ 1 := by
  rw [entryRead,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one _ _)).trans (hg _)

theorem entryRead_eq (e : Coordinates K) (hd : d ≠ 0) (g : SeedCode K n × (↥J → ℝ) → ℝ)
    (i : 𝓞 K) (y : Y) (b : K → Bool)
    (hb : ∀ j, (if b j then (1:ℝ) else -1) = timedSign j y) :
    entryRead e hd (seedEntry e hd n y) g i (fun j => b ((i : K) + (d : K)*j.val)) =
      seedRead e hd (seedFunction g) (timedShift e i y) := by
  unfold entryRead seedRead seedFunction
  rw [entryDecode_eq]
  refine congrArg (fun a : ↥J → ℝ => weight .liouville d * g (_,a)) ?_
  funext j
  rw [hb,add_comm,mul_comm (d : K)]
  rfl

end SarnakK.OrdinaryLaw
