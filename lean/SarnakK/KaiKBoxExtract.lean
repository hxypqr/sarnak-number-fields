module

public import SarnakK.SignBridgeGraphRich
public import SarnakK.RaisingBridgeDisplace

/-!
# Taking a single cube inside two dilated cutoffs

Average translates from all starts outside the boundary error, so no
rectangular tiling or separate estimate of the number of residue classes
is needed. A suitable start works for the whole cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

private theorem bounded_sum {ι : Type} (s : Finset ι)
    (u : ι → ℂ) (δ : ℝ) (hu : ∀ i ∈ s, ‖u i‖ ≤ δ) :
    ‖∑ i ∈ s, u i‖ ≤ s.card * δ := by
  refine (norm_sum_le s u).trans ?_
  simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul (fun i => ‖u i‖) δ hu

private theorem bounded_average {τ : Type} [Fintype τ] [Nonempty τ]
    (u : τ → ℂ) (δ : ℝ) (hu : ∀ i, ‖u i‖ ≤ δ) :
    ‖𝔼 i, u i‖ ≤ δ := by
  rw [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact bounded_sum _ _ _ (fun i _ => hu i)

/-- A large sum survives averaging along one whole translate of a prescribed
pattern, provided few starts are excluded. The pattern may repeat points. -/
theorem large_translate {G τ : Type} [AddCommGroup G] [Fintype τ] [Nonempty τ]
    (S E : Finset G) (u : G → ℂ) (a : τ → G) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ n ∈ S, ‖u n‖ ≤ 1)
    (ha : ∀ n ∈ S, n ∉ E → ∀ t, n + a t ∈ S)
    (h : E.card + (S.card:ℝ) * δ < ‖∑ n ∈ S, u n‖) :
    ∃ n ∈ S, (∀ t, n + a t ∈ S) ∧ δ < ‖𝔼 t, u (n + a t)‖ := by
  let U := S \ E
  have hshift (n : G) (hn : n ∈ U) := ha n (Finset.mem_sdiff.mp hn).1
    (Finset.mem_sdiff.mp hn).2
  have herror (t : τ) :
      ‖∑ n ∈ S, u n - ∑ n ∈ U, u (n + a t)‖ ≤ (E.card:ℝ) := by
    let v : G → G := (· + a t)
    have hv : Function.Injective v := fun _ _ h' => add_right_cancel h'
    have hs : U.image v ⊆ S := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      exact hshift n hn t
    have hc : (S \ U.image v).card ≤ E.card := by
      have hc₁ := Finset.card_sdiff_add_card_eq_card hs
      rw [Finset.card_image_of_injective U hv] at hc₁
      have hc₂ : U.card + (S ∩ E).card = S.card := S.card_sdiff_add_card_inter E
      have hc₃ := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := E))
      omega
    have he : ∑ n ∈ S, u n - ∑ n ∈ U, u (n + a t) = ∑ n ∈ S \ U.image v, u n := by
      rw [← Finset.sum_sdiff (f := u) hs, Finset.sum_image hv.injOn]
      exact add_sub_cancel_right _ _
    rw [he]
    refine (bounded_sum _ u 1 (fun n hn => hu n (Finset.sdiff_subset hn))).trans ?_
    simpa using hc
  have hmean := bounded_average _ _ herror
  rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_sum_comm] at hmean
  by_contra! hno
  have hb := bounded_sum U (fun n => 𝔼 t, u (n + a t)) δ
    (fun n hn => hno n (Finset.mem_sdiff.mp hn).1 (hshift n hn))
  have hc : (U.card:ℝ) * δ ≤ S.card * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) hδ
  exact h.not_ge (by
    have hd := (norm_sub_norm_le _ _).trans hmean
    linarith)

end SarnakK.PrimeTransfer.MarkGraph
