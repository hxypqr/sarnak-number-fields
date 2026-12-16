module

public import SarnakK.SignBridgeGraphSpacing

/-!
# Positive cube coordinates for centred cuts and reindexing of selected windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def enlargement (B : ℝ) : ℕ := 2*⌈B⌉₊+1

theorem enlargement_pos (B : ℝ) : 0 < enlargement B := Nat.succ_pos _

theorem offset_mem (e : Coordinates K) (B : ℝ) :
    centredOffset e B ∈ centredBox e B := by
  rw [mem_centredBox]
  intro i
  simp [centredOffset]

theorem offset_cube (e : Coordinates K) {B : ℝ} (hB : 0 ≤ B) {H : ℕ} (hh : 0 < H)
    {x y : 𝓞 K} (h : y-x ∈ centredBox e (B*H)) :
    y - (x+centredOffset e (B*H)) ∈ cube e (enlargement B * H) := by
  have ht : ⌊B*H⌋₊ ≤ ⌈B⌉₊ * H := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (Nat.floor_le (by positivity : 0 ≤ B*H)).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil B) (Nat.cast_nonneg H))
  rw [← sub_sub,mem_cube_coords]
  intro i
  have hi := (mem_centredBox _ _ _).mp h i
  rw [map_sub,Pi.sub_apply,centredOffset,e.apply_symm_apply,enlargement,
    add_mul,one_mul,mul_assoc]
  omega

theorem reindex_selection {ι : Type} {x : ι → 𝓞 K} {U : Finset ι} {m : ℕ}
    (w : ι → ℝ) (t : 𝓞 K) (hp : 0 < m)
    (hs : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∃ φ : K →+* ℂ,
      (m:ℝ) ≤ ‖φ (x i : K)-φ (x j : K)‖) :
    ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
      (∀ z, z.val = x (idx z)+t) ∧ SeparatedCentres Z m ∧
      (∑ i ∈ U, w i) = ∑ z, w (idx z) := by
  let f (i : ι) := x i+t
  let Z := U.image f
  have hi : Set.InjOn f ↑U := by
    intro i hi j hj hij
    by_contra hne
    obtain ⟨φ,hφ⟩ := hs i hi j hj hne
    have he : x i = x j := add_right_cancel hij
    rw [he,sub_self,norm_zero] at hφ
    exact (Nat.cast_pos.mpr hp).not_ge hφ
  choose idx hu he using fun z : ↥Z => Finset.mem_image.mp z.property
  refine ⟨Z,idx,?_,fun z => (he z).symm,?_,?_⟩
  · intro z y h
    exact Subtype.ext ((he z).symm.trans ((congrArg f h).trans (he y)))
  · intro a ha b hb hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨φ,hφ⟩ := hs i hi j hj fun h => hne (congrArg f h)
    refine ⟨φ,?_⟩
    simpa only [f,RingOfIntegers.coe_eq_algebraMap,map_add,add_sub_add_right_eq_sub] using hφ
  let g (a : 𝓞 K) := if h : a ∈ Z then w (idx ⟨a,h⟩) else 0
  calc
    _ = ∑ i ∈ U, g (f i) := by
      refine Finset.sum_congr rfl fun i h => ?_
      have ha : f i ∈ Z := Finset.mem_image_of_mem _ h
      rw [show g (f i) = _ from dite_eq_left ha]
      exact congrArg w (hi h (hu ⟨_,ha⟩) (he ⟨_,ha⟩).symm)
    _ = ∑ a ∈ Z, g a := (Finset.sum_image hi).symm
    _ = _ := by
      rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun z _ => dite_eq_left z.property

end SarnakK.PrimeTransfer.MarkGraph
