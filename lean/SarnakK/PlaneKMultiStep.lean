module

public import SarnakK.PlaneKMultiLine

/-!
# A Freiman restriction in one coordinate direction

Each sufficiently dense line is thinned independently. Sparse lines
are discarded. The estimate is uniform in every restriction of the
original spectral graph.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {d m : ℕ}
  {H A : Set (Fin (d+1) → G)} {ψ : (Fin (d+1) → G) → AddChar G ℂ}
  {f : G → ℂ} {δ α : ℝ}

def lineDensity (m : ℕ) (δ α : ℝ) : ℝ := freimanDensity m ((α/2*(δ/2))^4)

theorem lineDensity_pos (m : ℕ) (hd : 0 < δ) (ha : 0 < α) : 0 < lineDensity m δ α :=
  freimanDensity_pos _ (by positivity)

theorem SpectrumGraph.thin_line (h : SpectrumGraph f δ H ψ)
    (hm : 0 < m) (hd : 0 < δ) (ha : 0 < α) (hA : A ⊆ H)
    (j : Fin (d+1)) (b : Fin d → G) :
    ∃ B : Set G, B ⊆ Derivative.line A j b ∧
      lineDensity m δ α * (density (Derivative.line A j b) - α/2) ≤ density B ∧
      FreimanOn (ψ ∘ insert j b) m B.toFinset := by
  have hp := lineDensity_pos m hd ha
  by_cases hb : α/2 ≤ density (Derivative.line A j b)
  · have he := h.energy j b (Derivative.line A j b) (fun _ ht => hA ht)
    have hh := (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hb (show 0 ≤ δ/2 by positivity)) 4).trans he
    obtain ⟨B,hB,hn,hf⟩ := freiman_graph (ψ ∘ insert j b) hm (by positivity) hh
    refine ⟨↑B,fun _ ht => hB _ ht,?_,by simpa using hf⟩
    rw [density_coe]
    exact (mul_le_of_le_one_right hp.le
      ((sub_le_self _ (by positivity)).trans (density_le_one' _))).trans
      ((le_div_iff₀ (by positivity)).mpr hn)
  refine ⟨∅,Set.empty_subset _,?_,by simpa using freiman_empty (ψ ∘ insert j b) hm⟩
  exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (le_of_not_ge hb))).trans
    (density_nonneg _)

theorem SpectrumGraph.thin_direction (h : SpectrumGraph f δ H ψ)
    (hm : 0 < m) (hd : 0 < δ) (ha : 0 < α) (hA : A ⊆ H) (hα : α ≤ density A)
    (j : Fin (d+1)) :
    ∃ B ⊆ A, lineDensity m δ α * (α/2) ≤ density B ∧ FreimanLines ψ m B j := by
  choose B hB hn hf using h.thin_line hm hd ha hA j
  refine ⟨weave j B,subset_of_lines j (fun b => by rw [line_weave]; exact hB b),?_,
    fun b => by rw [line_weave]; exact hf b⟩
  rw [line_density _ j]
  simp only [line_weave]
  refine le_trans ?_ (Finset.expect_le_expect (fun b _ => hn b))
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const,← line_density]
  exact mul_le_mul_of_nonneg_left (by linarith) (lineDensity_pos m hd ha).le

end SarnakK.Hecke.CoordinateInverse.Derivative
