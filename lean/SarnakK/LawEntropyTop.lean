module

public import SarnakK.LawEntropyRecord

/-!
# The common family of top prime ideals

A prime may occur in more than one box, with a different chosen
generator. The family is indexed by the actual ideals, so the same
residue is used in all such occurrences.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K B : Type} [Field K] [NumberField K]

structure EntropyBands (K : Type) [Field K] (B : Type) where
  pool : Finset (Ideal (𝓞 K))
  T : B → Finset (𝓞 K)
  [nonempty : ∀ b, Nonempty ↥(T b)]
  ne : ∀ l : ↥pool, l.val ≠ ⊥
  pair : Pairwise (fun i j : ↥pool => IsCoprime i.val j.val)
  member : ∀ b i, principalRow (T b) i ∈ pool
  injective : ∀ b, Function.Injective (principalRow (T b))

attribute [instance] EntropyBands.nonempty

variable (F : EntropyBands K B)

abbrev EntropyBands.label (b : B) (i : ↥(F.T b)) : ↥F.pool :=
  ⟨principalRow (F.T b) i,F.member b i⟩

omit [NumberField K] in
theorem EntropyBands.nonzero (b : B) (i : ↥(F.T b)) : principalRow (F.T b) i ≠ ⊥ :=
  F.ne (F.label b i)

omit [NumberField K] in
theorem EntropyBands.coprime (b : B) :
    Pairwise (fun i j => IsCoprime (principalRow (F.T b) i) (principalRow (F.T b) j)) := by
  intro i j h
  exact F.pair (i := F.label b i) (j := F.label b j)
    (fun he => h (F.injective b (congrArg Subtype.val he)))

abbrev EntropyBands.alphabet (i : ↥F.pool) : Fintype (𝓞 K ⧸ i.val) := quotientAlphabet (F.ne i)

abbrev EntropyBands.box (b : B) (i : ↥(F.T b)) : Fintype (𝓞 K ⧸ principalRow (F.T b) i) :=
  F.alphabet (F.label b i)

variable [Fintype B]

omit [NumberField K] in
theorem EntropyBands.atom (α : B → ℝ) (l : ↥F.pool) :
    bandAtom α F.label l = ∑ b, if l.val ∈ (F.T b).image (fun x => Ideal.span {x}) then
      α b / Fintype.card ↥(F.T b) else 0 := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.expect_eq_sum_div_card]
  split
  next hm =>
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
    let i : ↥(F.T b) := ⟨x,hx⟩
    have hi : F.label b i = l := Subtype.ext he
    have hf (j : ↥(F.T b)) : F.label b j = l ↔ j = i := by
      rw [← hi]
      exact ⟨fun h => F.injective b (congrArg Subtype.val h),congrArg (F.label b)⟩
    simp only [hf,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one_div]
  next hm =>
    have hf (j : ↥(F.T b)) : F.label b j ≠ l := fun he => hm
      (Finset.mem_image.mpr ⟨j.val,j.property,congrArg Subtype.val he⟩)
    simp [hf]

end SarnakK.OrdinaryLaw
