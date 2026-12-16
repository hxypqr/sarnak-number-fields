module

public import SarnakK.RaisingBridgeFixedPeriod
public import SarnakK.OverlapPhases

/-!
# Common archimedean phase with independently varying periodic and slow factors

The slow factors are glued directly. Their Lipschitz control is used
only at the displacement selected by the smoothing argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke ColourMatrix Frequency ResidueProjection

variable {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)}
    {L X H C ρ ε : ℝ} {D d : ℕ} {g ψ : ι → 𝓞 K → ℂ} {f : 𝓞 K → ℂ}

omit [Fintype ι] in
theorem WindowFactor.of_lipschitz {R : ℝ} (hR : 0 ≤ R) (hH : 0 < H)
    (hu : ∀ i, ∀ n ∈ I i, ‖g i n‖ ≤ 1)
    (hl : ∀ i, ∀ n ∈ I i, ∀ y ∈ I i,
      ‖g i y - g i n‖ ≤ R/H * ‖arch K y - arch K n‖) :
    WindowFactor I g H R ρ := by
  refine ⟨hu,?_⟩
  intro i n hn y hy he
  exact (hl i n hn y hy).trans ((mul_le_mul_of_nonneg_left he
    (div_nonneg hR hH.le)).trans_eq (by field_simp))

theorem LocalWindows.period_sum (w : LocalWindows I L X H C)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hε : 0 ≤ ε) (hg : WindowFactor I g H D ρ)
    (hp : WindowPeriod ψ D) (he : MovingEstimate f L X H C D ρ ε) :
    ‖∑ n ∈ annulus K (2*L) X, f n * windowSum I g (fun i => ψ i n) n‖ ≤
      (D:ℝ)^(dK+1)*ε := by
  choose b hpos hb hper using fun i => (hp i).2
  let a (d : ℕ) (i : ι) (n : 𝓞 K) := if b i = d then ψ i n else 0
  let U := Finset.Icc 1 D
  let T := annulus K (2*L) X
  have ha (d : ℕ) (hd : d ∈ U) :
      ‖∑ n ∈ T, f n * windowSum I g (fun i => a d i n) n‖ ≤ (D:ℝ)^dK * ε := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hd
    refine (w.fixed_period hρ hρ' hg h₁ h₂ (ψ := a d) ?_ ?_ he).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₂) _) hε)
    · intro i n
      unfold a
      split
      · exact (hp i).1 n
      simp
    intro i x y hy
    unfold a
    split
    · rename_i h
      subst d
      exact hper i x y hy
    rfl
  have hh : (∑ n ∈ T, f n * windowSum I g (fun i => ψ i n) n) =
      ∑ d ∈ U, ∑ n ∈ T, f n * windowSum I g (fun i => a d i n) n := by
    rw [Finset.sum_comm (s := U)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum]
    apply congrArg (f n * ·)
    unfold windowSum
    rw [Finset.sum_comm (s := U)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : b i ∈ U := Finset.mem_Icc.mpr ⟨hpos i,hb i⟩
    simp [a,hu]
  rw [hh]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ha).trans_eq ?_)
  have hu : U.card = D := by simp [U,Nat.card_Icc]
  rw [Finset.sum_const,hu,nsmul_eq_mul,pow_succ]
  ring

theorem LocalWindows.periodic (w : LocalWindows I L X H C)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hε : 0 ≤ ε) (hg : WindowFactor I g H D ρ)
    (hp : WindowPeriod ψ D) (he : MovingEstimate f L X H C D ρ ε) :
    (∑ i, ‖∑ n ∈ (annulus K (2*L) X).filter (fun n => n ∈ I i),
      f n * ψ i n * g i n‖) ≤ (D:ℝ)^(dK+1)*ε := by
  let T := annulus K (2*L) X
  let z (i : ι) := ∑ n ∈ T.filter (fun n => n ∈ I i), f n * ψ i n * g i n
  choose u hu hz using fun i => Overlap.unit_phase (z i)
  let p (i : ι) (n : 𝓞 K) := u i * ψ i n
  have hp' : WindowPeriod p D := by
    intro i
    obtain ⟨h,d,hd,hd',ht⟩ := hp i
    refine ⟨fun n => ?_,d,hd,hd',fun x y hxy => congrArg (u i * ·) (ht x y hxy)⟩
    rw [show p i n = _ from rfl,norm_mul,hu,one_mul]
    exact h n
  have hh : (∑ i, u i * z i) =
      ∑ n ∈ T, f n * windowSum I g (fun i => p i n) n := by
    simp only [z,windowSum,Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
    unfold p
    split <;> ring
  have hat := w.period_sum hρ hρ' hε hg hp' he
  rw [← hh] at hat
  simp only [hz,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (z i)))] at hat
  exact hat

end SarnakK.PrimeTransfer
