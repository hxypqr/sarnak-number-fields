module

public import SarnakK.KaiKResidueSaving
public import SarnakK.KaiKStripAverage

/-!
# Translated cubes and averages of periodic functions
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
variable {e : Coordinates K} {N l q M k Q : ℕ} {z t : 𝓞 K}

theorem cube_length (h : ∀ t ∈ cube e l, z+t ∈ centredBox e N) : l ≤ 2*N+1 := by
  have hs : (cube e l).card ≤ (centredBox e N).card :=
    Finset.card_le_card_of_injOn (fun t => z+t)
      (fun _ ht => h _ ht) (add_right_injective z).injOn
  rw [card_cube,centredBox_card,Nat.floor_natCast] at hs
  exact le_of_not_gt fun hg => hs.not_gt
    (Nat.pow_lt_pow_left hg (Module.finrank_pos : 0 < dK).ne')

theorem cube_exit (ht : t ∈ cube e M) (x : R) :
    Departures (fun i => x + i • t ∈ cube e l) 1 := by
  by_cases h : ∃ i : ℕ, x+i • t ∈ cube e l ∧ x+(i+1) • t ∉ cube e l
  · obtain ⟨i,hi,hi'⟩ := h
    have hu {u v : ℕ} (hu : x+u • t ∈ cube e l) (hv : x+v • t ∈ cube e l)
        (hu' : x+(u+1) • t ∉ cube e l) : v ≤ u := by
      by_contra! h
      apply hu'
      rw [mem_cube_coords]
      intro j
      have h₁ := ((mem_cube_coords ..).mp hu j).1
      have h₂ := ((mem_cube_coords ..).mp hv j).2
      have h₃ := ((mem_cube_coords ..).mp ht j).1
      simp only [map_add,Pi.add_apply,map_nsmul,Pi.smul_apply] at h₁ h₂ ⊢
      rw [nsmul_eq_mul] at h₁ h₂ ⊢
      have h₄ := mul_le_mul_of_nonneg_right (show ((u+1:ℕ):ℤ) ≤ v by exact_mod_cast h) h₃
      have h₅ := mul_le_mul_of_nonneg_right (show (u:ℤ) ≤ ↑(u+1:ℕ) by omega) h₃
      exact ⟨h₁.trans (by gcongr),lt_of_le_of_lt (by gcongr) h₂⟩
    exact ⟨{i},le_of_eq (Finset.card_singleton _),fun j hj hj' =>
      Finset.mem_singleton.mpr (le_antisymm (hu hi hj hi') (hu hj hi hj'))⟩
  exact ⟨∅,by simp,fun i hi hj => (h ⟨i,hi,hj⟩).elim⟩

omit [NumberField K] in
theorem shift_real (A : Finset R) (u : R)
    {f : R → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x ∈ A, f x) - ∑ x ∈ A, f (x+u)| ≤ 2 * ((A.image (· + u) \ A).card:ℝ) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact shift_error A u (f := fun x => (f x:ℂ)) (fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hf x)

theorem periodic_bound (hn : 0 < N) (hm : 0 < M) (hl : l ≤ 2*N+1)
    {f : R → ℝ} (hf : ∀ x, |f x| ≤ 1) {μ : ℝ}
    (h : ∀ x, (∑ u ∈ cube e M, f (x+u)) = (M:ℝ)^dK*μ) :
    |(∑ x ∈ cube e l, f x) - (l:ℝ)^dK*μ| ≤
      2*21^dK * (N:ℝ)^dK * M / N := by
  have hH : (1:ℝ) ≤ 3*N := by linarith [(Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N)]
  have hs : cube e l ⊆ centredBox e (3*N+1) := by
    intro x hx
    apply (raw_centred e (by positivity) _).mpr
    exact (cube_raw e hx).trans (by exact_mod_cast (show l ≤ 3*N+1 by omega))
  have he (u) (hu : u ∈ cube e M) :
      |(∑ x ∈ cube e l, f x) - ∑ x ∈ cube e l, f (x+u)| ≤
        2*21^dK * (N:ℝ)^dK * M / N := by
    refine (shift_real _ _ hf).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have hc := cover_count_real hH hm hu hs (cube_exit hu)
    rw [Nat.cast_one,mul_one,show (7:ℝ)*(3*N) = 21*N by ring,mul_pow] at hc
    linarith only [hc,show (0:ℝ) ≤ 21^dK * (N:ℝ)^dK * M by positivity]
  have hh := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum he)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_comm (s := cube e M) (t := cube e l)] at hh
  simp only [h,Finset.sum_const,nsmul_eq_mul,card_cube,Nat.cast_pow] at hh
  rw [mul_left_comm ((l:ℝ)^dK),← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (M:ℝ)^dK)] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
