module

public import SarnakK.KaiKSmallIdeal

/-!
# Balanced representatives of ideals

The product formula upgrades the simultaneous upper bound for a
nonzero element of an ideal to a lower bound at every place.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "dK" => Module.finrank ℚ K

structure Balanced (L : ℝ) (I T : IdlK) (a : 𝓞 K) : Prop where
  nz : a ≠ 0
  ideal : I*T = Ideal.span {a}
  pos : 0 < T.absNorm
  bound : (T.absNorm:ℝ) ≤ L
  arch : ∀ φ : K →+* ℂ, idealRadius I / L ≤ ‖φ (a:K)‖ ∧ ‖φ (a:K)‖ ≤ L * idealRadius I

variable {I T : Ideal (𝓞 K)} {a : 𝓞 K} {L C : ℝ}

theorem Balanced.ne_zero (h : Balanced L I T a) : I ≠ 0 := by
  intro hi
  have he := h.ideal
  rw [hi,zero_mul,Ideal.zero_eq_bot] at he
  exact h.nz (Ideal.span_singleton_eq_bot.mp he.symm)

theorem Balanced.mono (h : Balanced L I T a) (hl : 0 < L) (hc : L ≤ C) :
    Balanced C I T a := by
  have hr := (idealRadius_pos h.ne_zero).le
  exact ⟨h.nz,h.ideal,h.pos,h.bound.trans hc,fun φ =>
    ⟨(div_le_div_of_nonneg_left hr hl hc).trans (h.arch φ).1,
      (h.arch φ).2.trans (mul_le_mul_of_nonneg_right hc hr)⟩⟩

theorem norm_one_place {B : ℝ} (hb : 0 < B)
    (h : ∀ φ : K →+* ℂ, ‖φ (a:K)‖ ≤ B) (w : InfinitePlace K) :
    ((Ideal.span {a}).absNorm:ℝ) / B^dK ≤ w (a:K) / B := by
  have hn : (Ideal.absNorm (Ideal.span {a}) : ℝ) = (|Algebra.norm ℚ (a : K)| : ℚ) := by
    rw [Ideal.absNorm_span_singleton,← Algebra.coe_norm_int,← Int.cast_abs,
      Rat.cast_intCast,← Int.natCast_natAbs,Int.cast_natCast]
  let f (v : InfinitePlace K) := v (a:K) / B
  have h₀ (v : InfinitePlace K) : 0 ≤ f v := div_nonneg (apply_nonneg v _) hb.le
  have h₁ (v : InfinitePlace K) : f v ≤ 1 := by
    unfold f
    rw [div_le_one hb,← InfinitePlace.norm_embedding_eq]
    exact h v.embedding
  have hp : (∏ v : InfinitePlace K, f v ^ v.mult) =
      ((Ideal.span {a}).absNorm:ℝ) / B^dK := by
    rw [hn,← InfinitePlace.prod_eq_abs_norm]
    simp only [f,div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
  rw [← hp,← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  refine (mul_le_of_le_one_right (pow_nonneg (h₀ w) _) ?_).trans
    (pow_le_of_le_one (h₀ w) (h₁ w) InfinitePlace.mult_pos.ne')
  exact Finset.prod_le_one₀ (fun v _ => pow_nonneg (h₀ v) _)
    (fun v _ => pow_le_one₀ (h₀ v) (h₁ v))

theorem place_lower (hi : I ≠ 0) (ha : a ≠ 0) (hm : a ∈ I) (hc : 1 ≤ C)
    (h : ∀ φ : K →+* ℂ, ‖φ (a:K)‖ ≤ C * idealRadius I) (φ : K →+* ℂ) :
    idealRadius I / C^dK ≤ ‖φ (a:K)‖ := by
  have hr := idealRadius_pos hi
  have hc' := zero_lt_one.trans_le hc
  have hn : Ideal.span {a} ≠ (0:IdlK) := by
    rw [Ne,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
    exact ha
  have hn' : (I.absNorm:ℝ) ≤ (Ideal.span {a}).absNorm :=
    Nat.cast_le.mpr (norm_le hn (Ideal.dvd_span_singleton.mpr hm))
  have hp := (div_le_div_of_nonneg_right hn' (by positivity :
    0 ≤ (C*idealRadius I)^dK)).trans (norm_one_place (by positivity) h (InfinitePlace.mk φ))
  rw [mul_pow,idealRadius_pow] at hp
  have hp' : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (norm_pos hi)
  change _ ≤ ‖φ (a:K)‖ / (C*idealRadius I) at hp
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_left_comm ‖φ (a:K)‖] at hp
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp'
  have ht := le_mul_of_one_le_left hr.le hc
  refine (mul_le_mul_of_nonneg_left ht hp'.le).trans (hp.trans_eq ?_)
  ring

theorem exists_balanced (e : Coordinates K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ I : IdlK, I ≠ 0 → ∃ T a, Balanced L I T a := by
  obtain ⟨C,hc,h⟩ := small_cofactor e
  have hd : 0 < dK := Module.finrank_pos
  have hle := le_self_pow₀ hc hd.ne'
  refine ⟨C^dK,hc.trans hle,fun I hi => ?_⟩
  obtain ⟨T,a,ha,he,hp,hb,hu⟩ := h I hi
  have hm : a ∈ I := Ideal.dvd_span_singleton.mp ⟨T,he.symm⟩
  exact ⟨T,a,ha,he,hp,hb.trans hle,fun φ =>
    ⟨place_lower hi ha hm hc hu φ,
      (hu φ).trans (mul_le_mul_of_nonneg_right hle (idealRadius_pos hi).le)⟩⟩

end SarnakK.PrimeClasses.Kai.Vaughan
