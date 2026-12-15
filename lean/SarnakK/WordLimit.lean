module

public import SarnakK.WordDictionary
public import SarnakK.BoxPositive

/-!
# Vanishing of the ordinary unmarked word norm

Fix the detection threshold before passing to large boxes. The test
list is allowed to change with scale. Only the list of selected words
counts towards the deletion cost. All quantitative input on the tests
is isolated from the fit and from the CRT hypotheses.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

private theorem choose_word_eventually {α : Type} {l : Filter α} {X : α → Type}
    [∀ n, Nonempty (X n)] {R : ∀ n, X n → Prop} (h : ∀ᶠ n in l, ∃ x, R n x) :
    ∃ f : ∀ n, X n, ∀ᶠ n in l, R n (f n) := by
  have hp (n : α) : ∃ x, (∃ y, R n y) → R n x := by
    by_cases hn : ∃ y, R n y
    · exact ⟨hn.choose, fun _ => hn.choose_spec⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty (X n)), fun he => (hn he).elim⟩
  choose f hf using hp
  exact ⟨f, h.mono fun n hn => hf n hn⟩

variable {K : Type} [Field K] [NumberField K]

/-- The fit is measured with the mark, the conclusion without it.
The weighted upper estimate only needs to apply to tests selected once
for each dictionary entry, with the same selection at all residues. -/
theorem word_uniformity_limit (e : Coordinates K) (s : ℕ) (hs : 0 < s)
    {α : Type} {l : Filter α} {I J : α → Type}
    [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    {P : α → ℕ} (p : ∀ n, I n → Ideal (𝓞 K)) [∀ n i, Fintype (𝓞 K ⧸ p n i)]
    [∀ n, Fintype (𝓞 K ⧸ (⨅ i, p n i))]
    (f : ∀ n, J n → 𝓞 K → ℝ)
    (pick : ∀ n, (𝓞 K ⧸ (⨅ i, p n i)) → J n)
    (F : ∀ n, (𝓞 K ⧸ (⨅ i, p n i)) → 𝓞 K → ℝ)
    {L : ℝ} (hL : 0 < L) (hP : Tendsto P l atTop)
    (hnorm : ∀ᶠ n in l, ∀ i, p n i ≠ ⊥ ∧
      (Ideal.absNorm (p n i) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K)
    (hcop : ∀ᶠ n in l, Pairwise (fun i j => IsCoprime (p n i) (p n j)))
    (hM : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hJ : Tendsto (fun n => Real.log (Fintype.card (J n)) / Fintype.card (I n)) l (𝓝 0))
    (hf : ∀ᶠ n in l, ∀ j x, |f n j x| ≤ 1)
    (hfit : Tendsto (fun n => 𝔼 z, 𝔼 x ∈ cube e (P n), wordMark (p n) z x *
      (f n (pick n z) x + F n z x) ^ 2) l (𝓝 0))
    (htests : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ T : α → Set (𝓞 K → ℂ),
      (∀ᶠ n in l, ∀ j, ∃ ψ ∈ T n, (∀ x, ‖ψ x‖ ≤ 1) ∧
        (η ≤ boxUniformity (cube e (P n)) s (f n j) →
          δ ≤ ‖𝔼 x ∈ cube e (P n), (f n j x : ℂ) * ψ x‖)) ∧
      (∀ ψ : ∀ n, J n → 𝓞 K → ℂ, (∀ᶠ n in l, ∀ j, ψ n j ∈ T n) →
        Tendsto (fun n => 𝔼 z, ‖𝔼 x ∈ cube e (P n),
          (wordMark (p n) z x : ℂ) * ((F n z x : ℂ) * ψ n (pick n z) x)‖) l (𝓝 0))) :
    Tendsto (fun n => 𝔼 z, boxUniformity (cube e (P n)) s (f n (pick n z))) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hη := half_pos hε
  obtain ⟨δ, hδ, T, hdet, hweighted⟩ := htests (ε / 2) hη
  let A (n : α) (ψ : J n → 𝓞 K → ℂ) (j : J n) (_ : I n) (x : ↥(cube e (P n))) :=
    (f n j x.val : ℂ) * ψ j x.val
  let D (n : α) (ψ : J n → 𝓞 K → ℂ) := deletionAt e (P n) (p n) (A n ψ)
  let W (n : α) (ψ : J n → 𝓞 K → ℂ) := 𝔼 z, ‖𝔼 x ∈ cube e (P n),
    (wordMark (p n) z x : ℂ) * ((F n z x : ℂ) * ψ (pick n z) x)‖
  let V (n : α) := 𝔼 z, 𝔼 x ∈ cube e (P n), wordMark (p n) z x *
    (f n (pick n z) x + F n z x) ^ 2
  have hchoose : ∀ᶠ n in l, ∃ ψ : J n → 𝓞 K → ℂ, (∀ j, ψ j ∈ T n) ∧
      (∀ j i x, ‖A n ψ j i x‖ ≤ 1) ∧
      (𝔼 z, boxUniformity (cube e (P n)) s (f n (pick n z))) ≤
        ε / 2 + (D n ψ + W n ψ + Real.sqrt (V n)) / δ := by
    filter_upwards [hP.eventually (eventually_gt_atTop 0), hf, hdet] with n hn hfn htest
    obtain ⟨ψ, hψ, hu, hb⟩ := word_dictionary_bound e (P n) s hn (p n)
      (f n) hfn (T n) hη hδ htest
    exact ⟨ψ, hψ, fun j _ x => hu j x.val, hb (pick n) (F n)⟩
  obtain ⟨ψ, hψ⟩ := choose_word_eventually hchoose
  have hd : Tendsto (fun n => D n (ψ n)) l (𝓝 0) :=
    ideal_erase_period e p (fun n => A n (ψ n)) hL hP hnorm hcop
      (hψ.mono fun _ hn => hn.2.1) hM hJ
  have hw := hweighted ψ (hψ.mono fun _ hn => hn.1)
  have hsmall := ((hd.add hw).add hfit.sqrt).div_const δ
  rw [zero_add, Real.sqrt_zero, zero_add, zero_div] at hsmall
  filter_upwards [hψ, hsmall.eventually (gt_mem_nhds hη)] with n hchoice hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.expect_nonneg fun z _ =>
    boxUniformity_nonneg (cube e (P n)) hs (f n (pick n z)))]
  exact (hchoice.2.2.trans_lt (add_lt_add_of_le_of_lt le_rfl hlt)).trans_eq (add_halves ε)

end SarnakK
