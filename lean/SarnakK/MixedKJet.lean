module

public import SarnakK.MixedKHessian
public import SarnakK.PlaneKJet

/-!
# Ordered Hessian jets of the corrected central coordinate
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

def hessianJet (f : D → ℝ) : Jet ι (ι × ι) :=
  fun i => ordered (axisDiff i.1 (axisDiff i.2 f))

theorem hessianJet_along {f : D → ℝ} (hf : ContDiff ℝ ∞ f) (d : ℕ) :
    Along (hessianJet f) d := by
  intro i n hn α u t
  exact gradientJet_along (smooth_axisDiff hf i.2) d i.1 n hn α u t

theorem hessianJet_hessian {f : D → ℝ} (hf : ContDiff ℝ ∞ f) :
    Hessian f (fun i => hessianJet f i 0 Fin.elim0) := by
  refine ⟨fun x i => axisDiff i f x,axisDiff_line hf,?_⟩
  intro x j k t
  have hv := axisDiff_line (smooth_axisDiff hf k) x (Pi.basisFun ℝ ι j) t
  rw [axisDiff_sum] at hv
  simpa only [Pi.basisFun_apply,hessianJet,ordered,axisDiff] using hv

def corrected (L : SkewLaw r) (W : Fin r → D) (g : D → G) (u : D) :=
  centre L W u (g u)

theorem corrected_smooth {g : D → G} (hg : ContDiff ℝ ∞ g)
    (L : SkewLaw r) (W : Fin r → D) : ContDiff ℝ ∞ (corrected L W g) := by
  have hA := (action W).toContinuousLinearMap.contDiff (n:=∞)
  let c : U →ₗ[ℝ] U →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap : (U →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap.comp L.B
  have hx : ContDiff ℝ ∞ (fun u => c.toContinuousLinearMap (action W u - (g u).1) (g u).1) :=
    (c.toContinuousLinearMap.contDiff.comp (hA.sub hg.fst)).clm_apply hg.fst
  exact (contDiff_const.add hg.snd).add hx

end SarnakK.MixedCentral
