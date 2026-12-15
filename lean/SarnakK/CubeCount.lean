module

public import SarnakK.Local

/-!
# Counting additive cubes inside a coordinate box

Choose the base point and each of the increments in a smaller box.
The base point and adjacent vertices recover these choices injectively.
Allowing side length ceil(h/(s+1)) gives a scale bound without a rounding loss.
-/

@[expose] public section
namespace SarnakK

open Filter
open scoped Classical

variable {G : Type} [AddCommGroup G] {D : ℕ}
variable (e : G ≃+ (Fin D → ℤ))

lemma mem_cube_coords (h : ℕ) (x : G) :
    x ∈ cube e h ↔ ∀ i, 0 ≤ e x i ∧ e x i < (h : ℤ) := by
  rw [cube, Finset.mem_map]
  constructor
  · rintro ⟨v, _, rfl⟩ i
    change 0 ≤ e (e.symm (fun j => (v j : ℕ))) i ∧
      e (e.symm (fun j => (v j : ℕ))) i < (h : ℤ)
    rw [e.apply_symm_apply]
    exact ⟨Int.ofNat_nonneg _, Int.ofNat_lt.mpr (v i).isLt⟩
  · intro hx
    let v : Fin D → Fin h := fun i => ⟨(e x i).toNat, by have := hx i; omega⟩
    refine ⟨v, Finset.mem_univ _, ?_⟩
    change e.symm (fun j => (v j : ℕ)) = x
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    exact Int.toNat_of_nonneg (hx i).1

private theorem cubeCount_aux (s h q : ℕ)
    (hq : ∀ m : ℕ, m < q → (s+1) * m < h) :
    (q ^ D) ^ (s+1) ≤ (cubesIn (cube e h) s).card := by
  have hbox (x : cube e q) (u : Fin s → cube e q) (ω : Finset (Fin s)) :
      x.val + ∑ j ∈ ω, (u j).val ∈ cube e h := by
    apply (mem_cube_coords e h _).mpr
    intro i
    rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    have hx := (mem_cube_coords e q x.val).mp x.property i
    have hu (j : Fin s) := (mem_cube_coords e q (u j).val).mp (u j).property i
    refine ⟨add_nonneg hx.1 (Finset.sum_nonneg fun j _ => (hu j).1), ?_⟩
    let m := q-1
    have hmq : m < q := by unfold m; omega
    have hω : ω.card ≤ s := by simpa using Finset.card_le_univ ω
    have hh : ((s : ℤ) + 1) * (m : ℤ) < (h : ℤ) := by exact_mod_cast hq m hmq
    have hx' : e x.val i ≤ (m : ℤ) := by unfold m; omega
    have hsum : (∑ j ∈ ω, e (u j).val i) ≤ (s : ℤ) * m := by
      calc
        _ ≤ ∑ _j ∈ ω, (m : ℤ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := hu j
          unfold m
          omega
        _ = (ω.card : ℤ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hω) (Int.ofNat_nonneg _)
    linarith only [hx', hsum, hh]
  let place (p : cube e q × (Fin s → cube e q)) : cubesIn (cube e h) s :=
    ⟨(⟨p.1.val, by simpa using hbox p.1 p.2 ∅⟩,
       fun i => ⟨p.1.val + (p.2 i).val, by simpa using hbox p.1 p.2 {i}⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ω => by
        simp only [cubeVertex, add_sub_cancel_left]
        exact hbox p.1 p.2 ω⟩⟩
  have hinj : Function.Injective place := by
    intro p r hpr
    have hx : p.1.val = r.1.val :=
      congrArg (fun y : cubesIn (cube e h) s => y.val.1.val) hpr
    refine Prod.ext (Subtype.ext hx) ?_
    funext i
    have hi : p.1.val + (p.2 i).val = r.1.val + (r.2 i).val :=
      congrArg (fun y : cubesIn (cube e h) s => (y.val.2 i).val) hpr
    rw [hx] at hi
    exact Subtype.ext (add_left_cancel hi)
  simpa [pow_succ, mul_comm] using Fintype.card_le_of_injective place hinj

theorem cubeCount_nat (s h : ℕ) :
    ((h / (s + 1)) ^ D) ^ (s + 1) ≤ (cubesIn (cube e h) s).card := by
  refine cubeCount_aux e s h _ (fun m hm => ?_)
  exact (Nat.mul_lt_mul_of_pos_left hm (Nat.succ_pos s)).trans_le (Nat.mul_div_le h (s+1))

theorem cubesIn_count_lower (s h : ℕ) :
    (h / (s + 1)) ^ (D * (s + 1)) ≤ (cubesIn (cube e h) s).card := by
  rw [pow_mul]
  exact cubeCount_nat e s h

theorem cubesIn_scale_le (s h : ℕ) (hh : 0 < h) :
    h ^ (D * (s+1)) ≤ (s+1) ^ (D * (s+1)) * (cubesIn (cube e h) s).card := by
  let q := (h-1) / (s+1) + 1
  have hq : ∀ m : ℕ, m < q → (s+1) * m < h := by
    intro m hm
    have hle : m ≤ (h-1) / (s+1) := Nat.le_of_lt_succ hm
    exact ((Nat.mul_le_mul_left (s+1) hle).trans (Nat.mul_div_le (h-1) (s+1))).trans_lt
      (by omega)
  have hscale : h ≤ (s+1) * q := by
    have hmod := Nat.mod_lt (h-1) (Nat.succ_pos s)
    have heq := Nat.mod_add_div (h-1) (s+1)
    unfold q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine (Nat.pow_le_pow_left hscale (D * (s+1))).trans ?_
  rw [mul_pow, pow_mul q]
  exact Nat.mul_le_mul_left _ (cubeCount_aux e s h q hq)

theorem cubeCount_lower (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      ((cube e h).card : ℝ) ^ (s + 1) ≤ C * ((cubesIn (cube e h) s).card : ℝ) := by
  refine ⟨(((s+1) ^ (D * (s+1)) : ℕ) : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with h hh
  rw [card_cube, ← Nat.cast_pow, ← pow_mul]
  exact_mod_cast cubesIn_scale_le e s h hh

end SarnakK
