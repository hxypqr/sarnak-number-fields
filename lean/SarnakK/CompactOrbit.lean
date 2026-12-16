module

public import SarnakK.FractionalSign

/-!
# Compact coordinates of the ordinary law

Keep the sign at every field shift and the integral coordinates modulo
every positive integer. These coordinates are defined simultaneously,
so the same sequence of states can test any finite list of shifts and
residues. The action translates both factors by the same integer.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open TopologicalSpace
open scoped NumberField Classical

abbrev CompactOrbit (K : Type) [Field K] [NumberField K] :=
  (K → Set.Icc (-1 : ℝ) 1) × (∀ m : ℕ+, Fin (Module.finrank ℚ K) → ZMod (m : ℕ))

section Topology
variable (K : Type) [Field K] [NumberField K]

theorem compactOrbit_compact : CompactSpace (CompactOrbit K) := by infer_instance

theorem compactOrbit_t2 : T2Space (CompactOrbit K) := by infer_instance

theorem compactOrbit_secondCountable : SecondCountableTopology (CompactOrbit K) := by
  letI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable ℕ+ := PNat.coe_injective.countable
  infer_instance

theorem compactOrbit_borel : BorelSpace (CompactOrbit K) := by
  letI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable ℕ+ := PNat.coe_injective.countable
  infer_instance

end Topology

variable {K : Type} [Field K] [NumberField K]

private theorem orbit_bound (n : 𝓞 K) (r : K) : |orbit n r| ≤ 1 := by
  unfold orbit sign
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_weight_le_one _ _)).trans
    (abs_weight_le_one _ _)

def state (e : Coordinates K) (n : 𝓞 K) : CompactOrbit K :=
  (fun r => ⟨orbit n r, abs_le.mp (orbit_bound n r)⟩,
   fun m j => (e n j : ZMod (m : ℕ)))

def shiftState (e : Coordinates K) (i : 𝓞 K) (x : CompactOrbit K) : CompactOrbit K :=
  (fun r => x.1 (r + (i : K)), fun m j => x.2 m j + (e i j : ZMod (m : ℕ)))

def readSign (r : K) (x : CompactOrbit K) : ℝ := (x.1 r).val

def readResidue (m : ℕ+) (j : Fin (Module.finrank ℚ K)) (x : CompactOrbit K) :
    ZMod (m : ℕ) := x.2 m j

theorem continuous_readSign (r : K) : Continuous (readSign r) :=
  continuous_subtype_val.comp ((continuous_apply r).comp continuous_fst)

theorem continuous_readResidue (m : ℕ+) (j : Fin (Module.finrank ℚ K)) :
    Continuous (readResidue (K := K) m j) :=
  (continuous_apply j).comp ((continuous_apply m).comp continuous_snd)

theorem abs_readSign_le (r : K) (x : CompactOrbit K) : |readSign r x| ≤ 1 :=
  abs_le.mpr (x.1 r).property

theorem continuous_shiftState (e : Coordinates K) (i : 𝓞 K) : Continuous (shiftState e i) := by
  unfold shiftState
  refine Continuous.prodMk (continuous_pi fun r => ?_) (continuous_pi fun m => ?_)
  · exact (continuous_apply (r + (i : K))).comp continuous_fst
  · refine continuous_pi fun j => ?_
    have h : Continuous (fun z : ZMod (m : ℕ) => z + (e i j : ZMod (m : ℕ))) :=
      continuous_of_discreteTopology
    exact h.comp (continuous_readResidue (K := K) m j)

theorem readSign_shiftState (e : Coordinates K) (i : 𝓞 K) (r : K) (x : CompactOrbit K) :
    readSign r (shiftState e i x) = readSign (r + (i : K)) x := rfl

theorem readResidue_shiftState (e : Coordinates K) (i : 𝓞 K) (m : ℕ+)
    (j : Fin (Module.finrank ℚ K)) (x : CompactOrbit K) :
    readResidue m j (shiftState e i x) = readResidue m j x + (e i j : ZMod (m : ℕ)) := rfl

theorem readSign_state (e : Coordinates K) (n : 𝓞 K) (r : K) :
    readSign r (state e n) = orbit n r := rfl

theorem readSign_state_integral (e : Coordinates K) (n i : 𝓞 K) :
    readSign (i : K) (state e n) = weight .liouville (n + i) :=
  sign_integral (n + i)

theorem readResidue_state (e : Coordinates K) (n : 𝓞 K) (m : ℕ+)
    (j : Fin (Module.finrank ℚ K)) :
    readResidue m j (state e n) = (e n j : ZMod (m : ℕ)) := rfl

theorem state_add (e : Coordinates K) (n i : 𝓞 K) :
    state e (n + i) = shiftState e i (state e n) := by
  apply Prod.ext
  · funext r
    exact Subtype.ext (congrFun (orbit_translate n i) r)
  · funext m j
    change (e (n + i) j : ZMod (m : ℕ)) =
      (e n j : ZMod (m : ℕ)) + (e i j : ZMod (m : ℕ))
    rw [map_add, Pi.add_apply, Int.cast_add]

theorem shiftState_zero (e : Coordinates K) (x : CompactOrbit K) :
    shiftState e 0 x = x := by
  apply Prod.ext
  · funext r
    simp [shiftState]
  · funext m j
    simp [shiftState]

theorem shiftState_add (e : Coordinates K) (i j : 𝓞 K) (x : CompactOrbit K) :
    shiftState e (i + j) x = shiftState e i (shiftState e j x) := by
  apply Prod.ext
  · funext r
    simp only [shiftState, NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, add_assoc]
  · funext m k
    change x.2 m k + (e (i + j) k : ZMod (m : ℕ)) =
      x.2 m k + (e j k : ZMod (m : ℕ)) + (e i k : ZMod (m : ℕ))
    rw [map_add, Pi.add_apply, Int.cast_add]
    abel

/-- Each translation has a continuous inverse, including on states
outside the closure of the arithmetic orbit. -/
def shiftHomeomorph (e : Coordinates K) (i : 𝓞 K) : CompactOrbit K ≃ₜ CompactOrbit K where
  toFun := shiftState e i
  invFun := shiftState e (-i)
  left_inv x := by rw [← shiftState_add, neg_add_cancel, shiftState_zero]
  right_inv x := by rw [← shiftState_add, add_neg_cancel, shiftState_zero]
  continuous_toFun := continuous_shiftState e i
  continuous_invFun := continuous_shiftState e (-i)

/-- The public arithmetic data consist of the residue coordinates alone. -/
def residueBase (K : Type) [Field K] [NumberField K] : MeasurableSpace (CompactOrbit K) :=
  MeasurableSpace.comap (fun x : CompactOrbit K => x.2) inferInstance

theorem residueBase_le (K : Type) [Field K] [NumberField K] :
    residueBase K ≤ (inferInstance : MeasurableSpace (CompactOrbit K)) :=
  (show Measurable (fun x : CompactOrbit K => x.2) from measurable_snd).comap_le

theorem residueBase_shift (e : Coordinates K) (i : 𝓞 K) :
    (residueBase K).comap (shiftState e i) = residueBase K := by
  let R := ∀ m : ℕ+, Fin (Module.finrank ℚ K) → ZMod (m : ℕ)
  let addAt (a : 𝓞 K) (z : R) : R := fun m j => z m j + (e a j : ZMod (m : ℕ))
  have hm (a : 𝓞 K) : Measurable (addAt a) := by
    refine measurable_pi_iff.mpr fun m => measurable_pi_iff.mpr fun j => ?_
    have h : Continuous (fun u : ZMod (m : ℕ) => u + (e a j : ZMod (m : ℕ))) :=
      continuous_of_discreteTopology
    have he : Measurable (fun z : R => z m j) := by fun_prop
    exact h.measurable.comp he
  unfold residueBase
  rw [MeasurableSpace.comap_comp]
  apply le_antisymm
  · exact MeasurableSpace.comap_le_comap_of_eq_comp (addAt i) (hm i) rfl
  · refine MeasurableSpace.comap_le_comap_of_eq_comp (addAt (-i)) (hm (-i)) ?_
    funext x
    change x.2 = (shiftState e (-i) (shiftState e i x)).2
    rw [← shiftState_add, neg_add_cancel, shiftState_zero]

end SarnakK.OrdinaryLaw
