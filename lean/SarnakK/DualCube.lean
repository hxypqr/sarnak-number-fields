module

public import SarnakK.DualKernel
public import SarnakK.SparseVN

/-!
# A dual cube tested against a sparsely supported function

Assign each nonempty vertex to a direction it contains. Its factor is
unchanged if the base moves by t and the chosen increment by -t.
Grouping the factors by direction therefore costs exactly s applications
of Cauchy–Schwarz, irrespective of the number of vertices.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem sparse_dual (s : ℕ) (hs : 0 < s) (g : G → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (f : G → ℝ) (D : Finset G) (hd : ∀ x y, f x ≠ 0 → f y ≠ 0 → x-y ∈ D) :
    |𝔼 x : G, f x * dualCube s g x| ^ (2^s : ℕ) ≤
      ((D.card : ℝ) / Fintype.card G) ^ (2^s - (s+1)) *
        gowersPower (s-1) (fun x => (f x : ℂ)) := by
  let L : (G × (Fin s → G)) →+ G :=
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let V := (Finset.univ : Finset (Finset (Fin s))).erase ∅
  let tag (ω : Finset (Fin s)) : Fin s :=
    if h : ω.Nonempty then Classical.choose h else ⟨0, hs⟩
  have tag_mem (ω : Finset (Fin s)) (hω : ω ∈ V) : tag ω ∈ ω := by
    have h : ω.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hω).1
    unfold tag
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let w (i : Fin s) (z : G × (Fin s → G)) : ℂ :=
    ∏ ω ∈ V, if i = tag ω then (g (z.1 + ∑ j ∈ ω, z.2 j) : ℂ) else 1
  have hw (i : Fin s) (_ : i ∈ Finset.univ) (z : G × (Fin s → G)) : ‖w i z‖ ≤ 1 := by
    unfold w
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
    split
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hg _
    · exact (norm_one : ‖(1 : ℂ)‖ = 1).le
  have ht (i : Fin s) (_ : i ∈ Finset.univ) :
      ∃ t : G →+ (G × (Fin s → G)), (∀ h, L (t h) = h) ∧
        (∀ z h, w i (z + t h) = w i z) := by
    let t : G →+ (G × (Fin s → G)) :=
      { toFun := fun h => (h, fun j => if i = j then -h else 0)
        map_zero' := by
          refine Prod.ext rfl ?_
          funext j
          simp
        map_add' := by
          intro x y
          refine Prod.ext rfl ?_
          funext j
          by_cases e : i = j
          · simp only [Prod.snd_add, Pi.add_apply, ite_eq_left e]
            abel
          · simp [e] }
    refine ⟨t, fun _ => rfl, fun z h => ?_⟩
    unfold w
    refine Finset.prod_congr rfl fun ω hω => ?_
    by_cases e : i = tag ω
    · have hi : i ∈ ω := by rw [e]; exact tag_mem ω hω
      have he : (z + t h).1 + ∑ j ∈ ω, (z + t h).2 j = z.1 + ∑ j ∈ ω, z.2 j := by
        change z.1 + h + (∑ j ∈ ω, (z.2 j + if i = j then -h else 0)) = _
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi]
        abel
      rw [he]
    · simp only [ite_eq_right e]
  have hp (z : G × (Fin s → G)) :
      ∏ i, w i z = ((∏ ω ∈ V, g (z.1 + ∑ j ∈ ω, z.2 j) : ℝ) : ℂ) := by
    unfold w
    rw [Finset.prod_comm, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun ω _ => ?_
    exact Finset.prod_ite_eq_of_mem' _ (tag ω)
      (fun _ => (g (z.1 + ∑ j ∈ ω, z.2 j) : ℂ)) (Finset.mem_univ _)
  have he : (𝔼 z : G × (Fin s → G), (f (L z) : ℂ) * ∏ i, w i z) =
      ((𝔼 x, f x * dualCube s g x : ℝ) : ℂ) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [hp, dualCube, Finset.mul_expect]
    simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast, Complex.ofReal_mul]
    rfl
  have hn : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have H := sparse_von_neumann Finset.univ hn L w ht hw (fun x => (f x : ℂ)) D
    (fun x y hx hy => hd x y (Complex.ofReal_ne_zero.mp hx) (Complex.ofReal_ne_zero.mp hy))
  rw [he, Complex.norm_real, Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin] at H
  exact H

end SarnakK
