module

public import SarnakK.IdealPair
public import SarnakK.Transversal

/-!
# Counting one ideal class in a translated box

For m equal to the norm of the ideal, the rational integer m belongs
to it. Representatives in the m-cube therefore suffice. Pair a hit
with one representative to embed into the larger cube. In the other
direction a point of the smaller cube determines a correcting residue
and hence such a pair. Neither argument requires a principal ideal.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

private theorem small_residue_representative (e : Coordinates K)
    (T : Ideal (𝓞 K)) (hT : T ≠ ⊥) (a : 𝓞 K ⧸ T) :
    ∃ x ∈ cube e (Ideal.absNorm T), Ideal.Quotient.mk T x = a := by
  let m := Ideal.absNorm T
  have hm : 0 < m := Nat.pos_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hT)
  have hsub : Ideal.span {(m : 𝓞 K)} ≤ T :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem T)
  obtain ⟨x, hx⟩ := (cube_reduction_bijective e hm).2 (reduceMod K m (Quotient.out a))
  have hd : x.val - Quotient.out a ∈ Ideal.span {(m : 𝓞 K)} :=
    Ideal.Quotient.eq.mp hx
  refine ⟨x.val, x.property, ?_⟩
  exact (Ideal.Quotient.eq.mpr (hsub hd)).trans (Ideal.Quotient.mk_out a)

/-- The translated box can start anywhere. The lower bound also
applies to side lengths smaller than the norm, using natural subtraction. -/
theorem box_residue_count (e : Coordinates K) (T : Ideal (𝓞 K)) (hT : T ≠ ⊥)
    (z : 𝓞 K) (N : ℕ) :
    let B := (cube e N).image (fun i => z + i)
    let m := Ideal.absNorm T
    let d := Module.finrank ℚ K
    (N - m)^d ≤ m * (B.filter (fun x => x ∈ T)).card ∧
      m * (B.filter (fun x => x ∈ T)).card ≤ (N + m)^d := by
  let m := Ideal.absNorm T
  let B := (cube e N).image (fun i => z + i)
  let S := B.filter (fun x => x ∈ T)
  have : Finite (𝓞 K ⧸ T) := (Ideal.absNorm_ne_zero_iff T).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hT)
  let _ := Fintype.ofFinite (𝓞 K ⧸ T)
  choose t ht hq using small_residue_representative e T hT
  have hc : ((Finset.univ : Finset (𝓞 K ⧸ T)) ×ˢ S).card = m * S.card := by
    rw [Finset.card_product, Finset.card_univ, ideal_quotient_card]
  change (N - m) ^ Module.finrank ℚ K ≤ m * S.card ∧
    m * S.card ≤ (N + m) ^ Module.finrank ℚ K
  rw [← hc, ← card_cube e (N - m), ← card_cube e (N + m)]
  constructor
  · let b (x : 𝓞 K) := -Ideal.Quotient.mk T (z + x)
    refine Finset.card_le_card_of_injOn (fun x => (b x, z + x + t (b x))) ?_ ?_
    · intro x hx
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨x + t (b x), ?_, (add_assoc z x _).symm⟩
        refine (mem_cube_coords e N _).mpr fun j => ?_
        have hu := (mem_cube_coords e (N - m) x).mp hx j
        have hv := (mem_cube_coords e m (t (b x))).mp (ht (b x)) j
        rw [map_add, Pi.add_apply]
        omega
      · apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_add, hq]
        exact add_neg_cancel _
    · intro x _ y _ he
      have hb : b x = b y := congrArg Prod.fst he
      have hy : z + x + t (b x) = z + y + t (b y) := congrArg Prod.snd he
      rw [hb] at hy
      exact add_left_cancel (add_right_cancel hy)
  · refine Finset.card_le_card_of_injOn
      (fun p : (𝓞 K ⧸ T) × 𝓞 K => p.2 - z + t p.1) ?_ ?_
    · rintro ⟨a, y⟩ hy
      have hby : y ∈ B := (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).1
      change y - z + t a ∈ cube e (N + m)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hby
      rw [add_sub_cancel_left]
      refine (mem_cube_coords e (N + m) _).mpr fun j => ?_
      have hu := (mem_cube_coords e N x).mp hx j
      have hv := (mem_cube_coords e m (t a)).mp (ht a) j
      rw [map_add, Pi.add_apply]
      omega
    · rintro ⟨a, x⟩ hx ⟨b, y⟩ hy he
      change x - z + t a = y - z + t b at he
      have hx0 : Ideal.Quotient.mk T x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      have hy0 : Ideal.Quotient.mk T y = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).2
      have hr := congrArg (Ideal.Quotient.mk T) he
      rw [map_add, map_add, map_sub, map_sub, hx0, hy0, hq, hq] at hr
      have hab : a = b := add_left_cancel hr
      subst b
      exact Prod.ext rfl (sub_left_inj.mp (add_right_cancel he))

end SarnakK
