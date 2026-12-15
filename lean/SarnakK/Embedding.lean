module

public import SarnakK.Field
public import SarnakK.Twist

/-!
# Zero extension in the residue ring

An ordinary linear phase need not be a character of the finite ring.
It is sufficient that two pairs with congruent differences have equal
differences in the original lattice. This holds on every integral box of
side at most half the modulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK

open scoped NumberField Classical BigOperators ComplexConjugate

section Lift
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def PreservesDiff (B : Finset G) (ρ : G →+ H) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, ρ (x-y) = ρ (z-w) → x-y = z-w

variable {B : Finset G} {ρ : G →+ H}

theorem PreservesDiff.injOn (hB : PreservesDiff B ρ) : Set.InjOn ρ (B : Set G) := by
  intro x hx y hy he
  have hd := hB x hx y hy y hy y hy (by rw [map_sub, he, map_sub])
  exact sub_eq_zero.mp (hd.trans (sub_self _))

def extendZero (B : Finset G) (ρ : G →+ H) (f : G → ℂ) (t : H) : ℂ :=
  if h : ∃ x ∈ B, ρ x = t then f h.choose else 0

theorem extendZero_apply (hB : PreservesDiff B ρ) (f : G → ℂ) {x : G} (hx : x ∈ B) :
    extendZero B ρ f (ρ x) = f x := by
  have h : ∃ u ∈ B, ρ u = ρ x := ⟨x,hx,rfl⟩
  rw [extendZero, dite_eq_left h]
  exact congrArg f (hB.injOn h.choose_spec.1 hx h.choose_spec.2)

theorem extendZero_support {f : G → ℂ} {t : H} (ht : extendZero B ρ f t ≠ 0) :
    ∃ x ∈ B, ρ x = t := by
  by_contra h
  exact ht (by rw [extendZero, dite_eq_right h])

theorem extendZero_norm_le (f : G → ℂ) (hf : ∀ x ∈ B, ‖f x‖ ≤ 1) (t : H) :
    ‖extendZero B ρ f t‖ ≤ 1 := by
  unfold extendZero
  split
  · rename_i h
    exact hf _ h.choose_spec.1
  · simp

theorem extendZero_sum [Fintype H] (hB : PreservesDiff B ρ) (f : G → ℂ) :
    (∑ t : H, extendZero B ρ f t) = ∑ x ∈ B, f x := by
  calc
    _ = ∑ t ∈ B.image ρ, extendZero B ρ f t := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => ?_)
      by_contra hn
      exact ht (Finset.mem_image.mpr (extendZero_support hn))
    _ = _ := by
      rw [Finset.sum_image hB.injOn]
      exact Finset.sum_congr rfl fun _ hx => extendZero_apply hB f hx

/-- No divisibility restriction on the frequency of the phase. -/
theorem gowersPower_extendZero [Fintype H] (hB : PreservesDiff B ρ) (n : ℕ)
    (f χ : G → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1) :
    gowersPower (n + 1) (extendZero B ρ (fun x => χ x * f x)) =
      gowersPower (n + 1) (extendZero B ρ f) := by
  have hm : extendZero B ρ (fun x => χ x * f x) =
      fun t => extendZero B ρ χ t * extendZero B ρ f t := by
    funext t
    by_cases h : ∃ x ∈ B, ρ x = t <;> simp [extendZero, h]
  rw [hm]
  refine gowersPower_phase n _ _ (fun h => ?_)
  by_cases hh : ∃ x ∈ B, ∃ y ∈ B, ρ (x-y) = h
  · obtain ⟨x,hx,y,hy,hxy⟩ := hh
    refine ⟨χ (x-y), hu _, ?_⟩
    intro t ht ht'
    obtain ⟨u,huB,hu'⟩ := extendZero_support ht
    obtain ⟨v,hvB,hv'⟩ := extendZero_support ht'
    have hd : u-v = x-y := hB u huB v hvB x hx y hy
      (by rw [map_sub, hu', hv', add_sub_cancel_left, hxy])
    have he : χ u = χ (x-y) * χ v := by rw [← hχ, ← hd, sub_add_cancel]
    rw [← hu', ← hv', extendZero_apply hB χ huB, extendZero_apply hB χ hvB,
      he, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  · refine ⟨1, norm_one, ?_⟩
    intro t ht ht'
    obtain ⟨u,huB,hu'⟩ := extendZero_support ht
    obtain ⟨v,hvB,hv'⟩ := extendZero_support ht'
    exact (hh ⟨u,huB,v,hvB,by rw [map_sub, hu', hv', add_sub_cancel_left]⟩).elim

end Lift

variable {K : Type} [Field K] [NumberField K]

theorem reduceMod_zero_of_small (e : Coordinates K) {q : ℕ} {x : 𝓞 K}
    (hx : reduceMod K q x = 0) (hsmall : ∀ j, (e x j).natAbs < q) : x = 0 := by
  have hd : (q : 𝓞 K) ∣ x :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  apply e.injective
  rw [map_zero]
  funext j
  have hd' : (q : ℤ) ∣ e x j := by
    obtain ⟨y, hy⟩ := hd
    rw [hy, ← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by simpa using hsmall j)

theorem preservesDiff_of_bound (e : Coordinates K) (B : Finset (𝓞 K))
    (l : Fin (Module.finrank ℚ K) → ℤ) {H q : ℕ} (hq : 2 * H ≤ q)
    (hB : ∀ x ∈ B, ∀ j, l j ≤ e x j ∧ e x j < l j + H) :
    PreservesDiff B (reduceMod K q).toAddMonoidHom := by
  intro x hx y hy z hz w hw he
  apply sub_eq_zero.mp
  apply reduceMod_zero_of_small e (q := q)
  · rw [map_sub, sub_eq_zero]
    exact he
  intro j
  simp only [map_sub, Pi.sub_apply]
  have h₁ := hB x hx j
  have h₂ := hB y hy j
  have h₃ := hB z hz j
  have h₄ := hB w hw j
  omega

theorem preservesDiff_cube (e : Coordinates K) {H q : ℕ} (hq : 2 * H ≤ q) :
    PreservesDiff (cube e H) (reduceMod K q).toAddMonoidHom := by
  refine preservesDiff_of_bound e _ 0 hq ?_
  intro x hx j
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
  change (0 : ℤ) ≤ e (e.symm (fun i => (v i : ℕ))) j ∧
    e (e.symm (fun i => (v i : ℕ))) j < (0 : ℤ) + H
  rw [e.apply_symm_apply, zero_add]
  exact ⟨by positivity, by exact_mod_cast (v j).isLt⟩

end SarnakK
