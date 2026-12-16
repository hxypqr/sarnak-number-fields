module

public import SarnakK.SignBridgeQuotientBox
public import SarnakK.RowSignPatterns

/-!
# Splitting a translated pattern along rational residue classes
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]

variable {e : Coordinates K} {j N m s : ℕ}

set_option maxHeartbeats 600000 in
theorem sum_residues (hj : 0 < j) (hN : N ≤ j*m)
    [Fintype (LatticeClass (j:𝓞 K))] (F : 𝓞 K → ℂ)
    (hf : ∀ x, x ∉ cube e N → F x = 0) :
    (∑ x ∈ cube e N, F x) =
      ∑ r : LatticeClass (j:𝓞 K), ∑ y ∈ cube e (2*m), quotientWord e N j m F r y := by
  let B := cube e N
  let p : 𝓞 K := j
  have hp : p ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [← Finset.sum_fiberwise B (latticeClass p)]
  refine Finset.sum_congr rfl fun r _ => ?_
  let g (y : 𝓞 K) := slicePoint B p r (y - offset e m)
  have hi : Function.Injective g := by
    intro y z he
    exact sub_left_inj.mp (mul_left_cancel₀ hp (add_left_cancel he))
  have hz (y : 𝓞 K) : latticeClass p (g y) = r := slicePoint_mk _ _ _ _
  have ht : (B.filter fun x => latticeClass p x = r) ⊆ (cube e (2*m)).image g := by
    intro x hx
    obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
    let u := quotient p (x-sliceOrigin B p r)
    have hu : slicePoint B p r u = x := slicePoint_quotient B p r hr
    have hs : u ∈ sliceSupport B p r := (mem_sliceSupport B p r hp u).mpr (hu.symm ▸ hx)
    refine Finset.mem_image.mpr ⟨offset e m + u,quotient_box hj hN r u hs,?_⟩
    simp only [g,add_sub_cancel_left,hu]
  refine (Finset.sum_subset (f := F) ht ?_).trans (Finset.sum_image hi.injOn)
  intro x hx hs
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact hf _ fun hy => hs (Finset.mem_filter.mpr ⟨hy,hz y⟩)

def pattern (c : Finset (Fin s) → ℤ) (f : 𝓞 K → ℂ) (α x : 𝓞 K) : ℂ :=
  ∏ ω : Finset (Fin s), vertexConj ω.card (f (x + c ω • α))

omit [NumberField K] in
theorem pattern_zero {c : Finset (Fin s) → ℤ} (hc : c ∅ = 0)
    {f : 𝓞 K → ℂ} (α : 𝓞 K) {x : 𝓞 K} (hf : f x = 0) : pattern c f α x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ∅) (by rw [hc,zero_smul,add_zero,hf,vertexConj_zero])

theorem pattern_residues (hj : 0 < j) (hN : N ≤ j*m) [Fintype (LatticeClass (j:𝓞 K))]
    {c : Finset (Fin s) → ℤ} (hc : c ∅ = 0) (α : 𝓞 K)
    {f : 𝓞 K → ℂ} (hf : ∀ x, x ∉ cube e N → f x = 0) :
    (∑ x ∈ cube e N, pattern c f (j • α) x) =
      ∑ r : LatticeClass (j:𝓞 K), ∑ y ∈ cube e (2*m),
        pattern c (quotientWord e N j m f r) α y := by
  rw [sum_residues hj hN _ (fun x hx => pattern_zero hc _ (hf x hx))]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [quotientWord,pattern]
  refine Finset.prod_congr rfl fun ω _ => congrArg (vertexConj ω.card) (congrArg f ?_)
  rw [slicePoint,slicePoint,smul_comm (c ω) j,nsmul_eq_mul j (c ω • α),
    add_sub_right_comm y (c ω • α),mul_add,add_assoc]

end SarnakK.PrimeTransfer.MarkWave.Short
