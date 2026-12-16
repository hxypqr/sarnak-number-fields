module

public import SarnakK.KaiKResidueTile
public import SarnakK.CharBridgeTransition
public import SarnakK.CharBridgeSmoothProduct

/-!
# Smooth upper and lower bounds for rectangular cells
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "Λ" => mixedEmbedding.integerLattice K
local notation "T" => Fin (Module.finrank ℚ K) → ℝ


def wall (D b t : ℝ) :=
  Real.smoothTransition (b+D*t) * Real.smoothTransition (b+D*(1-t))

theorem wall_nonneg (D b t : ℝ) : 0 ≤ wall D b t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem wall_le_one (D b t : ℝ) : wall D b t ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem wall_outer {D b t : ℝ} (hD : 0 < D) (h : wall D b t ≠ 0) :
    -b / D < t ∧ t < 1+b/D := by
  unfold wall at h
  have h₁ : 0 < b+D*t := lt_of_not_ge (fun hh => h
    (by rw [Real.smoothTransition.zero_of_nonpos hh,zero_mul]))
  have h₂ : 0 < b+D*(1-t) := lt_of_not_ge (fun hh => h
    (by rw [Real.smoothTransition.zero_of_nonpos hh,mul_zero]))
  rw [div_lt_iff₀ hD,← sub_lt_iff_lt_add',lt_div_iff₀ hD]
  constructor <;> linarith

theorem wall_inner {D b t : ℝ} (hD : 0 < D)
    (hl : (1-b) / D ≤ t) (hr : t ≤ 1-(1-b)/D) : wall D b t = 1 := by
  rw [div_le_iff₀ hD] at hl
  rw [le_sub_comm,div_le_iff₀ hD] at hr
  rw [wall,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),one_mul]

structure Walls (K : Type) [Field K] [NumberField K] where
  D : ℝ
  b : ℝ
  B : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)
  a : Fin (Module.finrank ℚ K) → ℝ

namespace Walls

def mask (w : Walls K) (x : V) := ∏ i, wall w.D w.b (w.B x i - w.a i)

theorem mask_nonneg (w : Walls K) (x : V) : 0 ≤ w.mask x :=
  Finset.prod_nonneg (fun _ _ => wall_nonneg _ _ _)

theorem mask_le_one (w : Walls K) (x : V) : w.mask x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => wall_nonneg _ _ _) (fun _ _ => wall_le_one _ _ _)

theorem outer {w : Walls K} (hD : 0 < w.D) {x : V} (hx : w.mask x ≠ 0) (i : J) :
    -w.b/w.D < w.B x i - w.a i ∧ w.B x i - w.a i < 1+w.b/w.D := by
  exact wall_outer hD (fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h))

theorem inner {w : Walls K} (hD : 0 < w.D) {x : V}
    (h : ∀ i, (1-w.b)/w.D ≤ w.B x i - w.a i ∧
      w.B x i - w.a i ≤ 1-(1-w.b)/w.D) : w.mask x = 1 :=
  Finset.prod_eq_one fun i _ => wall_inner hD (h i).1 (h i).2

theorem smooth (w : Walls K) : ContDiff ℝ ∞ w.mask := by
  unfold mask wall
  apply contDiff_prod
  intro i _
  have h : ContDiff ℝ ∞ (fun x => w.B x i - w.a i) :=
    ((contDiff_apply ℝ (fun _ : J => ℝ) i).comp w.B.contDiff).sub contDiff_const
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul h))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add
      (contDiff_const.mul (contDiff_const.sub h))))

def weight (w : Walls K) : C(V,ℂ) :=
  ⟨fun x => (w.mask x:ℂ),Complex.continuous_ofReal.comp w.smooth.continuous⟩

theorem weight_smooth (w : Walls K) : ContDiff ℝ ∞ w.weight :=
  Complex.ofRealCLM.contDiff.comp w.smooth

theorem weight_ne (w : Walls K) (x : V) : w.weight x ≠ 0 ↔ w.mask x ≠ 0 :=
  Complex.ofReal_ne_zero

def Bounded (w : Walls K) (M : ℝ) : Prop :=
  ‖w.D‖ ≤ M ∧ ‖w.b‖ ≤ M ∧ ‖w.B‖ ≤ M ∧ ‖w.a‖ ≤ M

theorem scales (w : ℕ → Walls K) (p : ℕ)
    (h : ∀ n, (w n).Bounded (((n:ℝ)+1)^p)) :
    PolySmooth (fun n => ⇑(w n).weight) := by
  have hd : PolySmooth (fun n (_ : V) => (w n).D) :=
    PolySmooth.param (A := 1) (m := p) le_rfl (fun n => by simpa using (h n).1)
  have hb : PolySmooth (fun n (_ : V) => (w n).b) :=
    PolySmooth.param (A := 1) (m := p) le_rfl (fun n => by simpa using (h n).2.1)
  have ht : PolySmooth (fun n (_ : V) => (w n).B) :=
    PolySmooth.param (A := 1) (m := p) le_rfl (fun n => by simpa using (h n).2.2.1)
  have ha : PolySmooth (fun n (_ : V) => (w n).a) :=
    PolySmooth.param (A := 1) (m := p) le_rfl (fun n => by simpa using (h n).2.2.2)
  have h₁ : PolySmooth (fun n x => (w n).B x - (w n).a) :=
    (ht.eval (PolySmooth.fixed contDiff_id)).sub ha
  have h₂ : PolySmooth (fun n x => (w n).mask x) := by
    unfold mask
    apply PolySmooth.prod
    intro i _
    have h₃ : PolySmooth (fun n x => (w n).B x i - (w n).a i) :=
      (PolySmooth.fixed (contDiff_const
        (c := (ContinuousLinearMap.proj i : (J → ℝ) →L[ℝ] ℝ)))).eval h₁
    exact (hb.add (hd.mul h₃)).transition.mul
      (hb.add (hd.mul ((PolySmooth.fixed contDiff_const).sub h₃))).transition
  change PolySmooth (fun n x => ((w n).mask x:ℂ))
  simpa only [Complex.real_smul,mul_one] using
    (h₂.smul (PolySmooth.fixed (contDiff_const (c := (1:ℂ)))))

end Walls

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
