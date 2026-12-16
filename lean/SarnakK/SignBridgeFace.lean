module

public import SarnakK.SignBridgeDual

/-!
# Cauchy–Schwarz in one difference direction

Translation of the origin by the negative sample of a difference
makes the opposite face independent of that sample. Squaring then
duplicates only this sample, keeping all later steps shared.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {α β : Type}

theorem Law.real_product (μ : Law β) (F : β → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (μ.avg (fun i => (F i * z).re))^2 ≤
      μ.avg fun i => μ.avg fun j => (F i * conj (F j)).re := by
  rw [← μ.square_norm]
  have he : μ.avg (fun i => (F i * z).re) = (μ.avg F * z).re := by
    rw [Law.avg,Law.avg,Finset.expect_mul,Complex.re_expect]
  rw [he]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le
    (mul_le_of_le_one_right (norm_nonneg _) hz))

theorem Law.cross (μ : Law α) (ν : Law β) (F : α → β → ℂ) (B : α → ℂ)
    (hb : ∀ i, ‖B i‖ ≤ 1) :
    (ν.avg fun j => μ.avg fun i => (F i j * B i).re)^2 ≤
      ν.avg fun j => ν.avg fun k => μ.avg fun i => (F i j * conj (F i k)).re := by
  rw [Law.swap]
  refine (μ.sq _).trans ((μ.mono fun i => ν.real_product (F i) (hb i)).trans_eq ?_)
  rw [Law.swap]
  exact ν.congr fun _ => Law.swap _ _ _

variable {G : Type} [AddCommGroup G] [Fintype G]

def against (L : List (Law G)) (f : G → ℂ) (D : List G → G → ℂ) : ℝ :=
  (steps L).avg fun t => (uniform G).avg fun x => (f x * D t x).re

def mixed (L : List (Law G)) (f : G → ℂ) : ℝ :=
  against L f (fun t => corner t f)

theorem mixed_nil (f : G → ℂ) : mixed [] f = (uniform G).avg (fun x => (f x).re) := by
  simp only [mixed,against,steps_nil,corner,mul_one]

theorem mixed_cons (μ : Law G) (L : List (Law G)) (f : G → ℂ) :
    mixed (μ::L) f = (diff μ).avg fun h => mixed L (vdiff f h) := by
  simp only [mixed,against,steps_cons]
  refine Law.congr _ fun h => Law.congr _ fun t => Law.congr _ fun x => ?_
  exact congrArg Complex.re (vertices_cons h t f x)

theorem against_split (μ : Law G) (L : List (Law G)) (f : G → ℂ)
    {D : List G → G → ℂ} {A : G → List G → G → ℂ} {B : List G → G → ℂ}
    (he : ∀ h t x, D (h::t) x = A h t x * B t (x+h)) :
    against (μ::L) f D =
      μ.avg fun u => μ.avg fun v => (steps L).avg fun t => (uniform G).avg fun x =>
        (f (x+v) * A (u-v) t (x+v) * B t (x+u)).re := by
  rw [against,steps_cons,diff,Law.pair_avg]
  refine μ.congr fun u => μ.congr fun v => Law.congr _ fun t => ?_
  rw [← uniform_shift _ v]
  refine Law.congr _ fun x => ?_
  rw [he,show x+v+(u-v) = x+u by abel,mul_assoc]

set_option maxHeartbeats 1100000 in
theorem against_step (μ : Law G) (L : List (Law G)) (f : G → ℂ)
    {D : List G → G → ℂ} {A : G → List G → G → ℂ} {B : List G → G → ℂ}
    (hb : ∀ t, UnitTest (B t)) (he : ∀ h t x, D (h::t) x = A h t x * B t (x+h)) :
    (against (μ::L) f D)^2 ≤
      μ.avg fun u => μ.avg fun v => μ.avg fun r =>
        against L (vdiff f (r-v)) (fun t x => A (u-v) t x * conj (A (u-r) t (x+(r-v)))) := by
  rw [against_split μ L f he]
  refine (μ.sq _).trans (μ.mono fun u => ?_)
  let law₀ := (steps L).pair (uniform G) Prod.mk
  let F (a : List G × G) (v : G) := f (a.2+v) * A (u-v) a.1 (a.2+v)
  let C (a : List G × G) := B a.1 (a.2+u)
  have h := law₀.cross μ F C (fun a => hb _ _)
  simp only [law₀,C,F,Law.pair_avg] at h
  refine h.trans_eq (μ.congr fun v => μ.congr fun r => Law.congr _ fun t => ?_)
  rw [← uniform_shift (fun x => (vdiff f (r-v) x *
    (A (u-v) t x * conj (A (u-r) t (x+(r-v))))).re) v]
  refine Law.congr _ fun x => ?_
  rw [vdiff,show x+v+(r-v) = x+r by abel,map_mul]
  congr 1
  ring

end SarnakK.DifferenceLaw
