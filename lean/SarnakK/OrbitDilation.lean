module

public import SarnakK.CompactOrbit

/-!
# Dilation on the compact arithmetic state space

At a fixed modulus, lift a residue vector to the integer lattice, multiply
there, and reduce again. The output is independent of the lift because
multiplication preserves the sublattice of multiples of the modulus.
The resulting action is continuous on the entire compact space, including
residue coordinates that are incompatible across different moduli.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

def residueVector (e : Coordinates K) (m : ℕ+) (n : 𝓞 K) :
    Fin (Module.finrank ℚ K) → ZMod (m : ℕ) :=
  fun j => (e n j : ZMod (m : ℕ))

def residueLift (e : Coordinates K) (m : ℕ+)
    (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) : 𝓞 K :=
  e.symm (fun j => ((z j).val : ℤ))

theorem residueVector_lift (e : Coordinates K) (m : ℕ+)
    (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) :
    residueVector e m (residueLift e m z) = z := by
  funext j
  unfold residueVector residueLift
  rw [e.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem residueVector_add (e : Coordinates K) (m : ℕ+) (x y : 𝓞 K) :
    residueVector e m (x+y) = residueVector e m x + residueVector e m y := by
  funext j
  simp only [residueVector, Pi.add_apply, map_add, Int.cast_add]

theorem residueVector_mul_congr (e : Coordinates K) (m : ℕ+) (a : 𝓞 K) {x y : 𝓞 K}
    (h : residueVector e m x = residueVector e m y) :
    residueVector e m (a*x) = residueVector e m (a*y) := by
  have hd (j : Fin (Module.finrank ℚ K)) : ((m : ℕ) : ℤ) ∣ e (x-y) j := by
    apply (CharP.intCast_eq_zero_iff (ZMod (m : ℕ)) (m : ℕ) _).mp
    rw [map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
    exact congrFun h j
  choose t ht using hd
  have he : x - y = (m : ℕ) • e.symm t := by
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply]
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, ht]
  have hm : a*x - a*y = (m : ℕ) • (a * e.symm t) := by
    rw [← mul_sub, he]
    simp only [nsmul_eq_mul]
    ring
  funext j
  have hd' : ((m : ℕ) : ℤ) ∣ e (a*x - a*y) j := by
    rw [hm, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have hz := (CharP.intCast_eq_zero_iff (ZMod (m : ℕ)) (m : ℕ) _).mpr hd'
  rw [map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero] at hz
  exact hz

def mulResidue (e : Coordinates K) (a : 𝓞 K) (m : ℕ+)
    (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) :
    Fin (Module.finrank ℚ K) → ZMod (m : ℕ) :=
  residueVector e m (a * residueLift e m z)

theorem mulResidue_vector (e : Coordinates K) (a : 𝓞 K) (m : ℕ+) (n : 𝓞 K) :
    mulResidue e a m (residueVector e m n) = residueVector e m (a*n) :=
  residueVector_mul_congr e m a (residueVector_lift e m (residueVector e m n))

theorem mulResidue_mul (e : Coordinates K) (a b : 𝓞 K) (m : ℕ+)
    (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) :
    mulResidue e (a*b) m z = mulResidue e a m (mulResidue e b m z) := by
  change residueVector e m (a*b * residueLift e m z) =
    mulResidue e a m (residueVector e m (b * residueLift e m z))
  rw [mulResidue_vector, mul_assoc]

theorem mulResidue_shift (e : Coordinates K) (a i : 𝓞 K) (m : ℕ+)
    (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) :
    mulResidue e a m (z + residueVector e m i) =
      mulResidue e a m z + residueVector e m (a*i) := by
  have he : z + residueVector e m i = residueVector e m (residueLift e m z + i) := by
    rw [residueVector_add, residueVector_lift]
  rw [he, mulResidue_vector, mul_add, residueVector_add, mulResidue]

theorem dilate_sign_bound (a : 𝓞 K) (x : CompactOrbit K) (r : K) :
    |dilate a (fun s => readSign s x) r| ≤ 1 := by
  rw [dilate, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one .liouville a)).trans
    (abs_readSign_le (r / (a : K)) x)

def dilateState (e : Coordinates K) (a : 𝓞 K) (x : CompactOrbit K) : CompactOrbit K :=
  (fun r => ⟨dilate a (fun s => readSign s x) r, abs_le.mp (dilate_sign_bound a x r)⟩,
    fun m => mulResidue e a m (x.2 m))

theorem readSign_dilateState (e : Coordinates K) (a : 𝓞 K) (r : K) (x : CompactOrbit K) :
    readSign r (dilateState e a x) =
      weight .liouville a * readSign (r / (a : K)) x := rfl

theorem readResidue_dilateState (e : Coordinates K) (a : 𝓞 K) (m : ℕ+)
    (j : Fin (Module.finrank ℚ K)) (x : CompactOrbit K) :
    readResidue m j (dilateState e a x) = mulResidue e a m (x.2 m) j := rfl

theorem continuous_dilateState (e : Coordinates K) (a : 𝓞 K) :
    Continuous (dilateState e a) := by
  unfold dilateState
  refine Continuous.prodMk (continuous_pi fun r => ?_) (continuous_pi fun m => ?_)
  · have h : Continuous (fun x : CompactOrbit K =>
        weight .liouville a * readSign (r / (a : K)) x) :=
      continuous_const.mul (continuous_readSign _)
    exact h.subtype_mk (fun x => abs_le.mp (dilate_sign_bound a x r))
  · have h : Continuous (mulResidue e a m) := continuous_of_discreteTopology
    exact h.comp ((continuous_apply m).comp continuous_snd)

theorem state_mul (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) (n : 𝓞 K) :
    state e (a*n) = dilateState e a (state e n) := by
  apply Prod.ext
  · funext r
    exact Subtype.ext (congrFun (orbit_dilate ha n) r)
  · funext m
    exact (mulResidue_vector e a m n).symm

theorem dilateState_one (e : Coordinates K) (x : CompactOrbit K) :
    dilateState e 1 x = x := by
  apply Prod.ext
  · funext r
    apply Subtype.ext
    change readSign r (dilateState e 1 x) = readSign r x
    simp [readSign_dilateState]
  · funext m
    change mulResidue e 1 m (x.2 m) = x.2 m
    rw [mulResidue, one_mul, residueVector_lift]

theorem dilateState_mul (e : Coordinates K) (a b : 𝓞 K) (x : CompactOrbit K) :
    dilateState e (a*b) x = dilateState e a (dilateState e b x) := by
  apply Prod.ext
  · funext r
    exact Subtype.ext (congrFun (dilate_mul a b (fun s => readSign s x)) r).symm
  · funext m
    exact mulResidue_mul e a b m (x.2 m)

theorem dilateState_shiftState (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0)
    (i : 𝓞 K) (x : CompactOrbit K) :
    dilateState e a (shiftState e i x) = shiftState e (a*i) (dilateState e a x) := by
  apply Prod.ext
  · funext r
    exact Subtype.ext (congrFun (dilate_translate ha i (fun s => readSign s x)) r)
  · funext m
    exact mulResidue_shift e a i m (x.2 m)

end SarnakK.OrdinaryLaw
