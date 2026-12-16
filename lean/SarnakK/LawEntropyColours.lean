module

public import SarnakK.LawEntropyGrid

/-!
# Joint quantization of a prime generator and its norm

The same colour controls the archimedean diameter and the spread of
the ideal norms. The grid is chosen once for every dyadic band.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Frequency Hecke Seed
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

abbrev Space (K : Type) [Field K] [NumberField K] := mixedEmbedding.mixedSpace K × ℝ
abbrev dim (K : Type) [Field K] [NumberField K] := Module.finrank ℝ (Space K)
def scale (K : Type) [Field K] [NumberField K] (i : ℕ) : ℝ := ((base K ^ i : ℕ) : ℝ)
def norm (p : 𝓞 K) : ℝ := Ideal.absNorm (Ideal.span {p})

def point (i : ℕ) (p : 𝓞 K) : Space K :=
  ((((2:ℕ)^i : ℕ) : ℝ)⁻¹ • arch K p,norm p / scale K i)

theorem scale_pos (K : Type) [Field K] [NumberField K] (i : ℕ) : 0 < scale K i :=
  Nat.cast_pos.mpr (pow_pos (zero_lt_one.trans (base_gt K)) i)

theorem point_bound (A : BallSupply K) (i : ℕ) (p : 𝓞 K) (hp : p ∈ A.T (2^i)) :
    ‖point i p‖ ≤ 2 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h1 : ‖(1 : mixedEmbedding.mixedSpace K)‖ ≤ 1 := by
      rw [Prod.norm_def]
      refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_) <;> intro j <;> simp
    have h : dist (point i p).1 1 < 1 :=
      (Metric.mem_ball.mp ((A.full _ _).mp hp).2.2).trans A.small
    have he := norm_sub_norm_le (point i p).1 1
    rw [dist_eq_norm] at h
    linarith
  · change ‖norm p / scale K i‖ ≤ 2
    have hs := scale_pos K i
    have hp' : 0 ≤ norm p := Nat.cast_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hs]
    exact (band_norm A hp).2.trans (mul_le_mul_of_nonneg_right (by norm_num) hs.le)

structure Mesh (K : Type) [Field K] [NumberField K] (C L : ℕ) where
  colour : ℕ → 𝓞 K → Colours (dim K) C L
  close : ∀ (A : BallSupply K) (i : ℕ) (p q : 𝓞 K), p ∈ A.T (2^i) → q ∈ A.T (2^i) →
    colour i p = colour i q → dist (point i p) (point i q) ≤ 1 / (L : ℝ)

theorem meshes (K : Type) [Field K] [NumberField K] :
    ∃ C : ℕ, ∀ L : ℕ, 0 < L → Nonempty (Mesh K C L) := by
  obtain ⟨C,hC⟩ := grid (Space K)
  refine ⟨C,fun L hL => ?_⟩
  obtain ⟨f,hf⟩ := hC L hL
  exact ⟨⟨fun i p => f (point i p),fun A i p q hp hq =>
    hf _ _ (point_bound A i p hp) (point_bound A i q hq)⟩⟩

variable {C L : ℕ} (G : Mesh K C L) (A : BallSupply K) {i : ℕ} {p q : 𝓞 K}

theorem Mesh.arch_close (hp : p ∈ A.T (2^i)) (hq : q ∈ A.T (2^i))
    (hc : G.colour i p = G.colour i q) :
    dist ((((2:ℕ)^i : ℕ) : ℝ)⁻¹ • arch K p) ((((2:ℕ)^i : ℕ) : ℝ)⁻¹ • arch K q) ≤ 1 / (L : ℝ) :=
  (le_max_left _ _).trans (Prod.dist_eq.symm.le.trans (G.close A i p q hp hq hc))

theorem Mesh.norm_close (hp : p ∈ A.T (2^i)) (hq : q ∈ A.T (2^i))
    (hc : G.colour i p = G.colour i q) :
    norm p ≤ (1 + 2 / (L : ℝ)) * norm q := by
  have hm := G.close A i p q hp hq hc
  rw [Prod.dist_eq] at hm
  have h : dist (norm p / scale K i) (norm q / scale K i) ≤ 1 / (L : ℝ) :=
    (le_max_right _ _).trans hm
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (scale_pos K i),div_le_iff₀ (scale_pos K i)] at h
  have hh : (3:ℝ)/4 * scale K i ≤ norm q := (band_norm A hq).1
  have hu : scale K i ≤ 2 * norm q := by linarith [scale_pos K i]
  have he := ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end SarnakK.OrdinaryLaw.EntropyGrid
