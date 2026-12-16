module

public import SarnakK.MixedKDerivative
public import SarnakK.MixedKJet

/-!
# The Hessian loses affine ambiguities

The highest derivative needed at an edge is a difference of vertex
derivatives. The size of the affine terms in the edge relation is irrelevant.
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

variable {f g : (ι → ℝ) → ℝ} {a : ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {v : ι → ℝ}
  {l : ℕ} {R M : ℝ}

theorem hessian_bound (hf : ContDiff ℝ ∞ f) (hm : 0 ≤ M)
    (h : ∀ x, ‖x‖ ≤ ((l:ℝ)+3)^2 → |f x| ≤ M)
    (ht : Level (hessianJet f) (l+1) (((l:ℝ)+3)^2) M) :
    ∀ i n, n ≤ l → ∀ α, |hessianJet f i n α 0| ≤ jetCost ι (l+3) * M := by
  have e : ((↑(l+1):ℝ)+2)^2 = ((l:ℝ)+3)^2 := by push_cast; ring
  have h' : ∀ x, ‖x‖ ≤ ((↑(l+1):ℝ)+2)^2 → |f x| ≤ M := by rw [e]; exact h
  have ht' : Level (gradientJet f) (l+1+1) (((↑(l+1):ℝ)+2)^2) M := by
    rw [e]
    intro i β u hu
    obtain ⟨j,α,hα⟩ := ordered_as_gradient (axisDiff i f) (l+1) β
    rw [gradientJet,hα]
    exact ht (j,i) α u hu
  intro i n hn α
  obtain ⟨β,hβ⟩ := gradient_as_ordered (axisDiff i.2 f) i.1 n α
  change |gradientJet (axisDiff i.2 f) i.1 n α 0| ≤ _
  rw [hβ]
  exact gradient_bound hf hm h' ht' i.2 (n+1) (by omega) β

theorem axisDiff_sub_affine (hf : ContDiff ℝ ∞ f) (i : ι) :
    axisDiff i (fun x => f x - (a + L x)) = fun x => axisDiff i f x - L (Pi.single i 1) := by
  funext u
  have h := (hf.differentiable (by simp) u).hasFDerivAt.sub
    (L.hasFDerivAt.const_add a)
  exact congrArg (fun C : D →L[ℝ] ℝ => C (Pi.single i 1)) h.fderiv

theorem hessian_affine (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : ι × ι) (n : ℕ) (α : Fin n → ι) :
    hessianJet (fun x => (f x - g (v+x)) - (a + L x)) i n α =
      fun x => hessianJet f i n α x - hessianJet g i n α (v+x) := by
  have hs : ContDiff ℝ ∞ (fun u => f u - g (v + u)) := hf.sub (hg.comp (contDiff_const (c:=v) |>.add contDiff_id))
  have he (q : D → ℝ) (c : ℝ) :
      axisDiff i.1 (fun x => q x - c) = axisDiff i.1 q := by
    funext x
    simp only [axisDiff,fderiv_sub_const]
  rw [hessianJet,axisDiff_sub_affine hs,he,axisDiff_translate_sub hf hg,
    axisDiff_translate_sub (smooth_axisDiff hf _) (smooth_axisDiff hg _),
    ordered_translate_sub (smooth_axisDiff (smooth_axisDiff hf _) _)
      (smooth_axisDiff (smooth_axisDiff hg _) _)]
  rfl

theorem hessian_compare (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hm : 0 ≤ M) (hv : ‖v‖ + ((l:ℝ)+3)^2 ≤ R)
    (h : ∀ x, ‖x‖ ≤ ((l:ℝ)+3)^2 → |(f x - g (v+x)) - (a + L x)| ≤ M)
    (ht : Level (hessianJet f) (l+1) R M) (ht' : Level (hessianJet g) (l+1) R M) :
    ∀ i n, n ≤ l → ∀ α,
      |hessianJet f i n α 0 - hessianJet g i n α v| ≤ jetCost ι (l+3) * (2*M) := by
  let q := fun x => (f x - g (v+x)) - (a + L x)
  have hq : ContDiff ℝ ∞ q :=
    (hf.sub (hg.comp (contDiff_const.add contDiff_id))).sub (contDiff_const.add L.contDiff)
  have htq : Level (hessianJet q) (l+1) (((l:ℝ)+3)^2) (2*M) := by
    intro i α u hu
    unfold q
    rw [hessian_affine hf hg,two_mul]
    exact (abs_sub _ _).trans (add_le_add (ht i α _ (by linarith [norm_nonneg v]))
      (ht' i α _ ((norm_add_le _ _).trans ((add_le_add le_rfl hu).trans hv))))
  intro i n hn α
  have he := hessian_bound hq (by positivity : 0 ≤ 2*M)
    (fun u hu => (h u hu).trans (by linarith)) htq i n hn α
  unfold q at he
  rw [hessian_affine hf hg] at he
  simpa only [add_zero] using he

end SarnakK.MixedCentral
