module

public import SarnakK.AnalyticKGaussian

/-! # Combining all archimedean places before summing over ideals -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set MeasureTheory
open scoped Classical Convolution

variable {K : Type} [Field K] [NumberField K]

/-- Successive additive convolutions in the logarithm of the norm. -/
def InfinityType.heatList (P : InfinityType K) : List (InfinitePlace K) → ℝ → ℂ
  | [] => 0
  | [v] => P.heatAt v
  | v :: w :: l => (P.heatAt v ⋆[ContinuousLinearMap.mul ℂ ℂ] P.heatList (w :: l))

theorem InfinityType.heatList_moment (P : InfinityType K) {s : ℂ} (hs : 0 < s.re)
    (l : List (InfinitePlace K)) (hl : l ≠ []) :
    LogMoment (P.heatList l) s (l.map (fun v => P.factor v s)).prod := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons v l ih =>
    cases l with
    | nil =>
      simp only [InfinityType.heatList, List.map_cons, List.map_nil,List.prod_cons,
        List.prod_nil,mul_one]
      exact P.heatAt_moment v hs
    | cons w l =>
      rw [InfinityType.heatList,List.map_cons,List.prod_cons]
      exact (P.heatAt_moment v hs).convolution (ih (by simp))

def InfinityType.heat (P : InfinityType K) : ℝ → ℂ := P.heatList Finset.univ.toList

theorem InfinityType.heat_moment (P : InfinityType K) {s : ℂ} (hs : 0 < s.re) :
    LogMoment P.heat s (P.profile s) := by
  have hn : (Finset.univ : Finset (InfinitePlace K)).toList ≠ [] := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v))
  simpa only [InfinityType.heat,InfinityType.profile,Finset.prod_map_toList]
    using P.heatList_moment hs _ hn

/-- The translation giving N(J) times the positive argument divided by
the square root of the arithmetic conductor. -/
def logDilation (q : ℝ) (J : Ideal (𝓞 K)) := Real.log (Ideal.absNorm J) - Real.log q / 2

def idealHeat (χ : HeckeCharacter K) (P : InfinityType K) (q x : ℝ) : ℂ :=
  ∑' J, coeff χ J * P.heat (x + logDilation q J)

theorem idealHeat_tilt (χ : HeckeCharacter K) (P : InfinityType K) {q : ℝ} (hq : 0 < q)
    (s : ℂ) (x : ℝ) :
    mellinTilt s (idealHeat χ P q) x =
      ∑' J, ((q:ℂ)^(s/2) * idealTerm χ s J) *
        mellinTilt s P.heat (x + logDilation q J) := by
  rw [mellinTilt,idealHeat,← tsum_mul_left]
  refine tsum_congr fun J => ?_
  by_cases hj : J = ⊥
  · simp [hj,idealTerm_bot,coeff]
  have hn : (Ideal.absNorm J : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hj)
  rw [mellinTilt,idealTerm,cpow_def_of_ne_zero hn,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne')]
  have he : exp (s * x) = exp (log (q:ℂ) * (s/2)) * exp (log (Ideal.absNorm J:ℂ) * -s) *
      exp (s * ((x + logDilation q J:ℝ):ℂ)) := by
    rw [← exp_add,← exp_add,ofReal_add,logDilation,ofReal_sub,ofReal_div,ofReal_ofNat,
      ofReal_log hq.le,ofReal_log (Nat.cast_nonneg _),ofReal_natCast]
    congr 1
    ring
  rw [he]
  ring

theorem idealHeat_amplitudes (χ : HeckeCharacter K) (q : ℝ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun J => (q:ℂ)^(s/2) * idealTerm χ s J) :=
  (ideal_term_summable χ hs).mul_left _

end SarnakK.Hecke
