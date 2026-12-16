module

public import SarnakK.CharBridgeEigen
public import SarnakK.RayEstimate
public import SarnakK.RadialSlice

/-! # Lifting a residue eigenfunction, including nonunit labels -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}

structure EigenResidue (η : MulChar (labelRing K b) ℂ) (C : 𝓞 K → ℂ) : Prop where
  norm : ∀ y, y ≠ 0 → ‖C y‖ ≤ 1
  mul : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → IsUnit (reduceLabel K b x) →
    C (x*y) = η (reduceLabel K b x) * C y

variable {η : MulChar (labelRing K b) ℂ} {C : 𝓞 K → ℂ}

omit [NumberField K] in
theorem EigenResidue.of_label (c : labelRing K b → ℂ) (hn : ∀ y, ‖c y‖ ≤ 1)
    (hm : ∀ x : (labelRing K b)ˣ, ∀ y, c (x.val*y) = η x.val * c y) :
    EigenResidue η (fun x => c (reduceLabel K b x)) := by
  refine ⟨fun y _ => hn _,?_⟩
  intro x y _ _ hx
  rw [map_mul]
  exact hm hx.unit _

omit [NumberField K] in
theorem coprime_unit_label {x : 𝓞 K}
    (hc : IsCoprime (Ideal.span {x}) (Ideal.span {(b : 𝓞 K)})) :
    IsUnit (reduceLabel K b x) := by
  obtain ⟨y,hy,z,hz,h⟩ := Ideal.isCoprime_iff_exists.mp hc
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hy
  have he := congrArg (reduceLabel K b) h
  rw [map_add,map_mul,show reduceLabel K b z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,
    add_zero,map_one] at he
  exact isUnit_iff_exists_inv.mpr ⟨_,he⟩

theorem arch_norm_ne {x : 𝓞 K} (hx : x ≠ 0) :
    mixedEmbedding.norm (arch K x) ≠ 0 := by
  rw [norm_arch]
  exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hx))

theorem EigenResidue.realize (h : EigenResidue η C) (hb : 0 < b)
    {φ : mixedEmbedding.mixedSpace K → ℂ} (hφ : Angular φ)
    (hcompat : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * φ (arch K e.val) = 1) :
    ∃ χ : HeckeCharacter K, (∀ ψ : ClassChar K, MatchesRay b φ ((idealClassMap K).twist χ ψ)) ∧
      EigenRay (Ideal.span {(b : 𝓞 K)}) χ (fun x => C x * φ (arch K x)) := by
  obtain ⟨χ,hχ,_,he⟩ := realize_character hb η φ hφ hcompat
  refine ⟨χ,hχ.twist,?_,?_,?_⟩
  · intro x hx
    rw [norm_mul,hφ.unit _ (arch_norm_ne hx),mul_one]
    exact h.norm x hx
  · intro x hx hc
    let : Finite (labelRing K b)ˣ := residue_units_finite K hb
    let : Fintype (labelRing K b)ˣ := Fintype.ofFinite _
    have hu := coprime_unit_label hc
    rw [he x hx hu,norm_mul,hφ.unit _ (arch_norm_ne hx),mul_one]
    exact Complex.norm_eq_one_of_mem_rootsOfUnity (η.apply_mem_rootsOfUnity hu.unit)
  · intro x y hx hy hc
    have hu := coprime_unit_label hc
    rw [h.mul x y hx hy hu,map_mul,hφ.mul _ _ (arch_norm_ne hx) (arch_norm_ne hy),he x hx hu]
    ring

end SarnakK.Hecke
