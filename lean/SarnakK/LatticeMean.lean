module

public import SarnakK.Embedding
public import SarnakK.Replacement

/-!
# Exact conversion of the double lattice sum

The distinguished shift is zero. Its support restricts the first
variable, and the vertical weight restricts the second variable. All
other words only need to agree with their lattice versions at the sites
actually reached.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical BigOperators

theorem card_modRing (K : Type) [Field K] [NumberField K] (q : ℕ) [Fintype (ModRing K q)] :
    Fintype.card (ModRing K q) = q ^ Module.finrank ℚ K := by
  rw [← Nat.card_eq_fintype_card]
  change Ideal.absNorm (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))) = _
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]

variable {A R ι : Type} [CommRing A] [CommRing R] [Fintype R]
variable {ρ : A →+* R}

private theorem extendZero_pairing {B : Finset A} (hB : PreservesDiff B ρ.toAddMonoidHom)
    (f : A → ℂ) (v : R → ℂ) :
    (∑ t : R, extendZero B ρ.toAddMonoidHom f t * v t) = ∑ x ∈ B, f x * v (ρ x) := by
  rw [← extendZero_sum hB (fun x => f x * v (ρ x))]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ∃ x ∈ B, ρ x = t
  · obtain ⟨x,hx,rfl⟩ := h
    exact (congrArg (fun z => z * v (ρ x)) (extendZero_apply hB f hx)).trans
      (extendZero_apply hB (fun y => f y * v (ρ y)) hx).symm
  · simp [extendZero, h]

theorem residueMean_lattice (s : Finset ι) (j : ι) (hj : j ∈ s) (a : ι → A) (ha : a j = 0)
    (B Q : Finset A) (hB : PreservesDiff B ρ.toAddMonoidHom)
    (hQ : PreservesDiff Q ρ.toAddMonoidHom) (P : A → ℂ) (w : ι → A → ℂ)
    (W : ι → R → ℂ) (hjW : W j = extendZero Q ρ.toAddMonoidHom (w j))
    (hW : ∀ k ∈ s.erase j, ∀ y ∈ B, ∀ x ∈ Q, W k (ρ (x + a k * y)) = w k (x + a k * y)) :
    residueMean s (fun k => ρ (a k)) W (extendZero B ρ.toAddMonoidHom P) =
      (∑ y ∈ B, P y * ∑ x ∈ Q, ∏ k ∈ s, w k (x + a k * y)) / (Fintype.card R : ℂ) ^ 2 := by
  let V (y x : R) := ∏ k ∈ s.erase j, W k (x + ρ (a k) * y)
  rw [residueMean, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
    Nat.cast_mul, ← sq, Fintype.sum_prod_type_right]
  refine congrArg (fun t : ℂ => t / (Fintype.card R : ℂ) ^ 2) ?_
  calc
    _ = ∑ y : R, extendZero B ρ.toAddMonoidHom P y *
        ∑ x : R, extendZero Q ρ.toAddMonoidHom (w j) x * V y x := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_prod_erase _ _ hj]
      simp only [slopeForm, ha, map_zero, zero_mul, add_zero, hjW, V]
    _ = _ := by
      rw [extendZero_pairing hB]
      refine Finset.sum_congr rfl fun y hy => congrArg (P y * ·) ?_
      rw [extendZero_pairing hQ]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.mul_prod_erase _ _ hj, ha, zero_mul, add_zero]
      refine congrArg (w j x * ·) (Finset.prod_congr rfl fun k hk => ?_)
      simpa only [map_add, map_mul] using hW k hk y hy x hx

end SarnakK
