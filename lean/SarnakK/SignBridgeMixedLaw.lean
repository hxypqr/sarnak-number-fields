module

public import SarnakK.SignBridgeFace

/-!
# Algebra of finite mixed cube averages

Changing the order of the difference directions preserves the
average. Uniform difference sampling recovers the existing
finite-group Gowers power with its original indexing.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G]

theorem vdiff_comm (f : G → ℂ) (a b : G) :
    vdiff (vdiff f a) b = vdiff (vdiff f b) a := by
  funext x
  simp only [vdiff,map_mul,starRingEnd_self_apply,add_right_comm x b a]
  ring

theorem vdiff_shift (f : G → ℂ) (z h : G) :
    vdiff (fun x => f (x+z)) h = fun x => vdiff f h (x+z) := by
  funext x
  simp only [vdiff,add_right_comm x h z]

variable [Fintype G]

theorem mixed_shift (L : List (Law G)) (f : G → ℂ) (z : G) :
    mixed L (fun x => f (x+z)) = mixed L f := by
  induction L generalizing f with
  | nil => rw [mixed_nil,mixed_nil]; exact uniform_shift (fun x => (f x).re) z
  | cons μ L ih =>
    rw [mixed_cons,mixed_cons]
    exact Law.congr _ fun h => by rw [vdiff_shift,ih]

theorem mixed_perm {L M : List (Law G)} (h : L.Perm M) (f : G → ℂ) :
    mixed L f = mixed M f := by
  induction h generalizing f with
  | nil => rfl
  | cons μ _ ih =>
    rw [mixed_cons,mixed_cons]
    exact Law.congr _ fun _ => ih _
  | swap μ ν L =>
    simp only [mixed_cons]
    rw [Law.swap]
    refine Law.congr _ fun a => Law.congr _ fun b => ?_
    rw [vdiff_comm]
  | trans _ _ h₁ h₂ => exact (h₁ _).trans (h₂ _)

theorem mixed_bound (L : List (Law G)) {f : G → ℂ} (hf : UnitTest f) :
    |mixed L f| ≤ 1 := by
  induction L generalizing f with
  | nil =>
    rw [mixed_nil,abs_le]
    exact ⟨((uniform G).const (-1:ℝ)).symm.le.trans (Law.mono _ fun x =>
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hf x))).1),
      (Law.mono _ fun x => (Complex.re_le_norm _).trans (hf x)).trans_eq (Law.const _ _)⟩
  | cons μ L ih =>
    rw [mixed_cons,abs_le]
    exact ⟨((diff μ).const (-1:ℝ)).symm.le.trans (Law.mono _ fun h =>
      (abs_le.mp (ih (hf.vdiff h))).1),
      (Law.mono _ fun h => (abs_le.mp (ih (hf.vdiff h))).2).trans_eq (Law.const _ _)⟩

theorem mixed_uniform_one (f : G → ℂ) :
    mixed [uniform G] f = ‖(uniform G).avg f‖^2 := by
  rw [mixed_cons,diff_uniform,Law.square_norm]
  simp only [mixed_nil,vdiff]
  rw [Law.swap]
  refine Law.congr _ fun x => ?_
  simpa only [add_comm x] using uniform_shift (fun h => (f x * conj (f h)).re) x

theorem mixed_uniform (n : ℕ) (f : G → ℂ) :
    mixed (List.replicate (n+1) (uniform G)) f = gowersPower n f := by
  induction n generalizing f with
  | zero => exact mixed_uniform_one _
  | succ n ih =>
    rw [List.replicate_succ,mixed_cons,diff_uniform,gowersPower]
    refine (Law.congr (uniform G) (g := fun h => gowersPower n (multiplicativeDiff f (-h)))
      fun h => ?_).trans ?_
    · have he : vdiff f h = fun x => multiplicativeDiff f (-h) (x+h) := by
        funext x
        simp [vdiff,multiplicativeDiff]
      rw [he,mixed_shift,ih]
    exact Fintype.expect_equiv (Equiv.neg G) _ _ (fun _ => rfl)

omit [Fintype G] in
theorem steps_append {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
    (L R : List (Law G)) (f : List G → E) :
    (steps (L++R)).avg f = (steps L).avg fun t => (steps R).avg fun u => f (t++u) := by
  induction L generalizing f with
  | nil => simp only [List.nil_append,steps_nil]
  | cons μ L ih =>
    rw [List.cons_append,steps_cons,steps_cons]
    exact Law.congr _ fun h => by rw [ih]; rfl

omit [Fintype G] in
theorem steps_congr {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
    (L : List (Law G)) {f g : List G → E} (he : ∀ t, t.length = L.length → f t = g t) :
    (steps L).avg f = (steps L).avg g := by
  induction L generalizing f g with
  | nil => rw [steps_nil,steps_nil]; exact he [] rfl
  | cons μ L ih =>
    rw [steps_cons,steps_cons]
    exact Law.congr _ fun h => ih fun t ht => he (h::t) (by simp [ht])

end SarnakK.DifferenceLaw
