module

public import SarnakK.RowSignCRT
public import SarnakK.RowSignSupports
public import SarnakK.Embedding

/-!
# Embedding a displaced lattice slice in its finite kernel
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K] {B : Finset (𝓞 K)} {q : ℕ} {p : 𝓞 K}
variable (hq : Ideal.absNorm (Ideal.span {p}) ∣ q)

/-- An increment in the divided lattice maps to an increment in the kernel. -/
def sliceOffset : 𝓞 K →+ ↥(sliceProjection hq).ker where
  toFun x := ⟨reduceMod K q (p*x),by
    rw [AddMonoidHom.mem_ker,sliceProjection_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem sliceOffset_val (x : 𝓞 K) : (sliceOffset hq x).val = reduceMod K q (p*x) := rfl

theorem slicePoint_reduce (B : Finset (𝓞 K)) (r : LatticeClass p) (u : 𝓞 K) :
    reduceMod K q (slicePoint B p r u) =
      reduceMod K q (sliceOrigin B p r) + (sliceOffset hq u).val := by
  rw [slicePoint,map_add,sliceOffset_val]

theorem sliceSupport_preserves (hB : PreservesDiff B (reduceMod K q).toAddMonoidHom)
    (hp : p ≠ 0) (r : LatticeClass p) :
    PreservesDiff (sliceSupport B p r) (sliceOffset hq) := by
  intro x hx y hy z hz w hw he
  have hb := fun u => (mem_sliceSupport B p r hp u).mp
  have hd := hB _ (hb x hx) _ (hb y hy) _ (hb z hz) _ (hb w hw)
  have hm : p * (x-y) = p * (z-w) := by
    simp only [slicePoint,add_sub_add_left_eq_sub,← mul_sub] at hd
    exact hd (congrArg Subtype.val he)
  exact mul_left_cancel₀ hp hm

theorem sliceExtend_eq (hB : PreservesDiff B (reduceMod K q).toAddMonoidHom)
    (hp : p ≠ 0) (r : LatticeClass p) (f : 𝓞 K → ℂ) :
    (fun x : ↥(sliceProjection hq).ker =>
      extendZero B (reduceMod K q).toAddMonoidHom f
        (reduceMod K q (sliceOrigin B p r) + x.val)) =
      extendZero (sliceSupport B p r) (sliceOffset hq) (fun u => f (slicePoint B p r u)) := by
  let b := sliceOrigin B p r
  funext y
  by_cases h : ∃ u ∈ sliceSupport B p r, sliceOffset hq u = y
  · obtain ⟨u,hu,rfl⟩ := h
    rw [extendZero_apply (sliceSupport_preserves hq hB hp r) _ hu,
      ← slicePoint_reduce hq]
    exact extendZero_apply hB f ((mem_sliceSupport B p r hp u).mp hu)
  have hh : ¬ ∃ x ∈ B, (reduceMod K q).toAddMonoidHom x = reduceMod K q b + y.val := by
    rintro ⟨x,hx,he⟩
    change reduceMod K q x = reduceMod K q b + y.val at he
    have hc : latticeClass p x = r := by
      rw [← sliceProjection_mk hq,he,map_add,sliceProjection_mk,
        AddMonoidHom.mem_ker.mp y.property,add_zero]
      exact sliceOrigin_mk B p r
    let u := quotient p (x-b)
    have hu : slicePoint B p r u = x := slicePoint_quotient B p r hc
    refine h ⟨u,(mem_sliceSupport B p r hp u).mpr (by rwa [hu]),Subtype.ext ?_⟩
    exact add_left_cancel ((slicePoint_reduce hq B r u).symm.trans
      ((congrArg (reduceMod K q) hu).trans he))
  rw [extendZero,dite_eq_right hh,extendZero,dite_eq_right h]

end SarnakK
