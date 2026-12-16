module

public import SarnakK.MixedKAffineJet

/-!
# Deriving mixed jet matching on an edge

The comparison and horizontal approximation are only used on a
fixed logarithmic ball. The higher order bound is imposed separately
at each endpoint.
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


open Flatten
open scoped ContDiff

variable {L : SkewLaw r} {M R S : ℝ} {l : ℕ} {W : Fin r → ι → ℝ}
  {g h : (ι → ℝ) → (Fin r → ℝ) × ℝ} {δ u : ι → ℝ} {c : Fin r → ℤ} {ζ : ℝ}

def correctionForm (L : SkewLaw r) (W : Fin r → D) (c : Fin r → ℤ) (δ : D) :
    D →L[ℝ] ℝ :=
  ((L.B.flip (action W δ)).comp (action W) +
    (2:ℝ) • (L.B.flip (defect W c δ)).comp (action W)).toContinuousLinearMap

theorem Controlled.affine (hc : Controlled L W g h δ c ζ M u) (hm : 0 ≤ M) :
    |(corrected L W g u - corrected L W h (-δ+u)) -
      ((ζ+L.B (column c) (action W δ)) + correctionForm L W c δ u)| ≤
        cost L (cost L M) := by
  obtain ⟨_,e,he,he'⟩ := hc.identity hm
  rw [corrected,corrected,show -δ+u = u-δ by abel,he']
  change |e+ζ+_+_+_ - (_ + (L.B (action W u) (action W δ) +
    2*L.B (action W u) (defect W c δ)))| ≤ _
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  ring

theorem Controlled.mono (hc : Controlled L W g h δ c ζ M u) (hle : M ≤ R) :
    Controlled L W g h δ c ζ R u := by
  obtain ⟨hv,hw,E,hE,hE'⟩ := hc
  exact ⟨hv.trans hle,hw.trans hle,E,hE.trans hle,hE'⟩

variable {V I : Type} {A : Finset V} {F : Finset ((↥A × I) × (↥A × I))}
  {P : ↥A → (ι → ℝ) → (Fin r → ℝ) × ℝ}
  {Δ : ((↥A × I) × (↥A × I)) → ι → ℝ}

def BallCompared (F : Finset ((↥A × I) × (↥A × I))) (L : SkewLaw r)
    (W : Fin r → D) (P : ↥A → D → G) (Δ : ((↥A × I) × (↥A × I)) → D)
    (l : ℕ) (M : ℝ) : Prop :=
  ∀ e ∈ F, ∃ c : Fin r → ℤ, ∃ ζ : ℝ,
    ∀ x, ‖x‖ ≤ ((l:ℝ)+3)^2 → Controlled L W (P e.1.1) (P e.2.1) (Δ e) c ζ M x

theorem BallCompared.samples (hc : BallCompared F L W P Δ l M) (hle : M ≤ R) :
    Compared F L W P Δ R := by
  intro e he
  obtain ⟨c,ζ,h⟩ := hc e he
  refine ⟨c,ζ,(h _ (by rw [norm_zero]; positivity)).mono hle,fun j => (h _ ?_).mono hle⟩
  rw [Pi.basisFun_apply,Pi.norm_single,norm_one]
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) l])

theorem BallCompared.matches (hc : BallCompared F L W P Δ l M) (hm : 0 ≤ M)
    (hs : jetCost ι (l+3) * (2*cost L (cost L M)) ≤ S)
    (hΔ : ∀ e ∈ F, ‖Δ e‖ + ((l:ℝ)+3)^2 ≤ S)
    (hp : ∀ x, ContDiff ℝ ∞ (P x))
    (ht : Ends F (fun x => Level (hessianJet (corrected L W (P x))) (l+1) S M)) :
    Matches F Δ (fun x => hessianJet (corrected L W (P x))) l S := by
  have hle := (cost_ge L hm).trans (cost_ge L (hm.trans (cost_ge L hm)))
  have htf (e) (he : e ∈ F) := ht e he
  intro e he
  have hd := hΔ e he
  obtain ⟨c,ζ,h⟩ := hc e he
  obtain ⟨h₁,h₂⟩ := htf e he
  refine ⟨le_trans (le_add_of_nonneg_right (sq_nonneg _)) hd,?_⟩
  intro i n hn α
  refine le_trans ?_ hs
  exact hessian_compare (corrected_smooth (hp e.1.1) L W)
    (corrected_smooth (hp e.2.1) L W) (hm.trans hle) (by rw [norm_neg]; exact hd)
    (fun x hx => (h x hx).affine hm)
    (fun i α u hu => (h₁ i α u hu).trans hle) (fun i α u hu => (h₂ i α u hu).trans hle)
    i n hn α

end SarnakK.MixedCentral
