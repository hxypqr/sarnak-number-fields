module

public import SarnakK.RaisingBridgeTableCost

/-!
# Lattice supports of the displaced residue words
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer OrdinaryLaw

variable {K : Type} [Field K]
variable (B : Finset (𝓞 K)) (p : 𝓞 K) (r : LatticeClass p)

/-- Use exactly the row origin on each active class. On empty classes,
an arbitrary representative gives a genuine section of the quotient. -/
def sliceOrigin : 𝓞 K :=
  if ∃ x : ↥B, latticeClass p x.val = r then rowOrigin (fun x : ↥B => x.val) p r else Quotient.out r

theorem sliceOrigin_mk : latticeClass p (sliceOrigin B p r) = r := by
  unfold sliceOrigin
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    obtain ⟨w,he,hw⟩ := rowOrigin_exists (fun v : ↥B => v.val) p r hx
    rwa [he]
  · exact Ideal.Quotient.mk_out r

def slicePoint (u : 𝓞 K) : 𝓞 K := sliceOrigin B p r + p * u

theorem slicePoint_mk (u : 𝓞 K) : latticeClass p (slicePoint B p r u) = r := by
  rw [slicePoint,map_add,sliceOrigin_mk]
  have hz : latticeClass p (p*u) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  rw [hz,add_zero]

def sliceSupport : Finset (𝓞 K) :=
  (B.filter (fun x => latticeClass p x = r)).image (fun x => quotient p (x-sliceOrigin B p r))

theorem slicePoint_quotient {x : 𝓞 K} (hx : latticeClass p x = r) :
    slicePoint B p r (quotient p (x-sliceOrigin B p r)) = x := by
  have hd : p ∣ x - sliceOrigin B p r :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hx.trans (sliceOrigin_mk B p r).symm))
  rw [slicePoint,quotient,dite_eq_left hd,← Classical.choose_spec hd,add_sub_cancel]

theorem mem_sliceSupport (hp : p ≠ 0) (u : 𝓞 K) :
    u ∈ sliceSupport B p r ↔ slicePoint B p r u ∈ B := by
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    rwa [slicePoint_quotient _ _ _ he]
  · intro hu
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hu,slicePoint_mk B p r u⟩,
      by rw [slicePoint,add_sub_cancel_left,quotient_mul hp]⟩

variable (P : Finset (𝓞 K)) (d : ↥P) (a : PrimeAlphabet P d)

theorem slicePoint_shift (v : Slice (primeClasses P (fun x : ↥B => x.val)) d a) :
    slicePoint B d.val a (sliceShift P Subtype.val d a v) = v.val.val := by
  have he : latticeClass d.val v.val.val = a := v.property
  have ho : sliceOrigin B d.val a = rowOrigin (fun x : ↥B => x.val) d.val a :=
    ite_eq_left (show ∃ x : ↥B, latticeClass d.val x.val = a from ⟨v.val,he⟩)
  rw [sliceShift,rowDisplacement,← ho,slicePoint_quotient _ _ _ he]

theorem sliceShift_injective :
    Function.Injective (sliceShift P (fun x : ↥B => x.val) d a) := by
  intro v w he
  apply Subtype.ext
  apply Subtype.ext
  rw [← slicePoint_shift B P d a v,← slicePoint_shift B P d a w,he]

theorem sliceSupport_image (hp : d.val ≠ 0) :
    sliceSupport B d.val a =
      Finset.univ.image (sliceShift P (fun x : ↥B => x.val) d a) := by
  ext u
  rw [mem_sliceSupport B d.val a hp]
  constructor
  · intro hu
    let v : Slice (primeClasses P (fun x : ↥B => x.val)) d a :=
      ⟨⟨_,hu⟩,slicePoint_mk B d.val a u⟩
    refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,?_⟩
    have he := slicePoint_shift B P d a v
    change slicePoint B d.val a _ = slicePoint B d.val a u at he
    exact mul_left_cancel₀ hp (add_left_cancel he)
  · intro hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    rw [slicePoint_shift]
    exact v.val.property

end SarnakK
