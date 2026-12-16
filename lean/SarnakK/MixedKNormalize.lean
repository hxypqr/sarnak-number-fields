module

public import SarnakK.MixedKColumn

/-!
# A normalized mixed slab from comparisons and an affine central difference

For each input direction only two samples of the corrected comparison
are used. There is no need to differentiate the smooth error term.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "D" => (ι → ℝ)
local notation "G" => ((Fin r → ℝ) × ℝ)

variable {A I : Type} {F : Finset ((A × I) × (A × I))}
  {L : SkewLaw r} {W : Fin r → ι → ℝ}
  {g : A → (ι → ℝ) → (Fin r → ℝ) × ℝ}
  {Δ : ((A × I) × (A × I)) → ι → ℝ} {M S η : ℝ}

def Compared (F : Finset ((A × I) × (A × I))) (L : SkewLaw r) (W : Fin r → D)
    (g : A → D → G) (Δ : ((A × I) × (A × I)) → D) (M : ℝ) : Prop :=
  ∀ e ∈ F, ∃ c : Fin r → ℤ, ∃ ζ : ℝ,
    Controlled L W (g e.1.1) (g e.2.1) (Δ e) c ζ M 0 ∧
    ∀ j : ι, Controlled L W (g e.1.1) (g e.2.1) (Δ e) c ζ M (Pi.basisFun ℝ ι j)

def AffineDifferences (F : Finset ((A × I) × (A × I))) (L : SkewLaw r) (W : Fin r → D)
    (g : A → D → G) (Δ : ((A × I) × (A × I)) → D) (S : ℝ) : Prop :=
  ∀ j : ι, ∃ a : D, ∀ e ∈ F,
    let v := Pi.basisFun ℝ ι j
    |increment L W (g e.2.1) v (-Δ e) - increment L W (g e.2.1) v 0 + pair a (Δ e)| ≤ S

theorem Compared.slab (hc : Compared F L W g Δ M)
    (ha : AffineDifferences F L W g Δ S) (hm : 0 ≤ M) (j : ι) :
    let v := Pi.basisFun ℝ ι j
    let D₀ := cost L (cost L M)
    ∃ a : D, Slab F W Δ (fun e =>
      increment L W (g e.1.1) v 0 - increment L W (g e.2.1) v 0)
      a (verticalRow L W v) D₀ (2*D₀+S) := by
  intro v D₀
  obtain ⟨a,ha⟩ := ha j
  refine ⟨a - skewRow L W v,fun e he => ?_⟩
  obtain ⟨c,ζ,h₀,hv⟩ := hc e he
  refine ⟨c,(h₀.identity hm).1,?_⟩
  have hadd := add_le_add (increment_bound h₀ (hv j) hm) (ha e he)
  have heq : pair (a-skewRow L W v) (Δ e) =
      pair a (Δ e) - L.B (action W v) (action W (Δ e)) := by
    rw [← skew_pair]
    simp only [pair,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [heq,vertical_pair]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans hadd)
  unfold v
  ring

theorem normalize_slab {a : ι → ℝ} {b : Fin r → ℝ} {t : A → ℝ}
    (h : Slab F W Δ (fun e => t e.1.1 - t e.2.1) a b M S)
    (hp : 0 < max ‖a‖ ‖b‖) (he : S ≤ η * max ‖a‖ ‖b‖) :
    ∃ (a' : D) (b' : U) (t' : A → ℝ), max ‖a'‖ ‖b'‖ = 1 ∧
      Slab F W Δ (fun e => t' e.1.1 - t' e.2.1) a' b' M η := by
  let d := max ‖a‖ ‖b‖
  have hd : 0 < d := hp
  refine ⟨d⁻¹ • a,d⁻¹ • b,fun x => d⁻¹*t x,?_,fun e he' => ?_⟩
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
      ← mul_max_of_nonneg _ _ (inv_pos.mpr hd).le]
    exact inv_mul_cancel₀ hd.ne'
  obtain ⟨c,hc,hc'⟩ := h e he'
  refine ⟨c,hc,?_⟩
  have hp' {J : Type} [Fintype J] (u v : J → ℝ) :
      pair (d⁻¹ • u) v = d⁻¹*pair u v := by
    simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  dsimp only
  rw [hp',hp',← mul_sub,← mul_add,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hd)]
  exact (inv_mul_le_iff₀ hd).mpr ((hc'.trans he).trans_eq (mul_comm _ _))

theorem Compared.normalized {N : ℕ} (hc : Compared F L W g Δ M)
    (ha : AffineDifferences F L W g Δ S) (hm : 0 ≤ M) (hL : L.B ≠ 0)
    (hs : 2*L.scale ≤ (N:ℝ)+1) (hn : 0 < N) (hw : separated W N)
    (hη : 0 ≤ η) (he : 2*cost L (cost L M) + S ≤ η * N) :
    ∃ (a : D) (b : U) (t : A → ℝ), max ‖a‖ ‖b‖ = 1 ∧
      Slab F W Δ (fun e => t e.1.1 - t e.2.1) a b (cost L (cost L M)) η := by
  obtain ⟨j,hj⟩ := large_vertical hL hs hn hw
  let v := Pi.basisFun ℝ ι j
  obtain ⟨a,ha'⟩ := hc.slab ha hm j
  have h' : (N:ℝ) ≤ max ‖a‖ ‖verticalRow L W v‖ := hj.le.trans (le_max_right _ _)
  exact normalize_slab (t:=fun x => increment L W (g x) v 0) ha'
    ((Nat.cast_pos.mpr hn).trans_le h') (he.trans (mul_le_mul_of_nonneg_left h' hη))

end SarnakK.MixedCentral
