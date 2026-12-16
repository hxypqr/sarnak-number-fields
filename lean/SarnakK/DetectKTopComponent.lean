module

public import SarnakK.DetectKSquareSignal

/-! # Fourier projection in one central direction modulo the inactive layers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {G : Type} [Group G] {C : Model G I} {S : Scheme C}
    {x y z : G} {a : I → ℤ} {w : I ⊕ I → ℤ} {f : ℕ → G}
    {D : Chart (S.V 1) (S.V 2) B H}

namespace Scheme
open AddCircle Vertical MeasureTheory
local instance (priority := high) : DecidableEq Unit := fun _ _ => Classical.propDecidable _
local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance
variable {ψ : G → ℂ} {v : I → ℝ} {k : ℤ} {a : ℂ}

def profile (C : Model G I) (v : I → ℝ) (ψ : G → ℂ) (x : G) (t : Unit → ℝ) :=
  ψ (C.log.symm (t () • v)*x)

def component (C : Model G I) (v : I → ℝ) (k : ℤ) (ψ : G → ℂ) (x : G) :=
  project () k (profile C v ψ x) 0

def Frequency (S : Scheme C) (ψ : G → ℂ) (v : I → ℝ) (k : ℤ) :=
  ∀ t : ℝ, S.Eigen ψ (C.log.symm (t • v)) (fourier k (t:𝕋))

structure Direction (S : Scheme C) (d P : ℕ) (ψ : G → ℂ) (v : I → ℝ) : Prop where
  mem : v ∈ S.V d
  norm : ‖v‖ ≤ (P:ℝ)
  periodic : C.log.symm v ∈ S.periods ψ

theorem Direction.period (h : S.Direction d P ψ v) (n : ℤ) :
    C.log.symm ((n:ℝ) • v) ∈ S.periods ψ := by
  cases n with
  | ofNat n =>
    change C.log.symm (((n:ℤ):ℝ) • v) ∈ S.periods ψ
    rw [Int.cast_natCast,C.exp_nat]
    exact (S.periods ψ).pow_mem h.periodic _
  | negSucc n =>
    rw [Int.cast_negSucc,neg_smul,C.exp_neg,C.exp_nat]
    exact (S.periods ψ).inv_mem ((S.periods ψ).pow_mem h.periodic _)

theorem Direction.line_mem (h : S.Direction d P ψ v) (t : ℝ) :
    C.log.symm (t • v) ∈ S.F.H d := S.exp_mem.mpr ((S.V _).smul_mem t h.mem)

omit [Fintype I] in
theorem profile_zero (C : Model G I) (v : I → ℝ) (ψ : G → ℂ) (x : G) :
    profile C v ψ x 0 = ψ x := by simp [profile,C.exp_zero]

theorem Observable.profile (h : S.Observable d c B ψ) (hv : S.Direction d P ψ v)
    (hx : x ∈ S.F.H 1) : Good (B*P) (profile C v ψ x) := by
  constructor
  · intro i t n
    cases i
    simp only [Scheme.profile,Pi.add_apply,Pi.single_eq_same,add_comm (t ()),C.plus]
    rw [mul_assoc,h.swap_left ((S.F.H _).mul_mem (S.start (hv.line_mem _)) hx)
      (hv.line_mem _) |>.symm]
    exact (hv.period n).2.1 _ ((S.F.H _).mul_mem (S.start (hv.line_mem _)) hx)
  intro t u
  refine (h.lip _ ((S.F.H _).mul_mem (S.start (hv.line_mem (t ()))) hx) _
    ((S.F.H _).mul_mem (S.start (hv.line_mem (u ()))) hx)).trans ?_
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← C.exp_neg,← neg_smul,C.exp_add,
    Equiv.apply_symm_apply,norm_smul,Nat.cast_mul,mul_assoc,mul_comm (P:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (show ‖t () + -u ()‖ ≤ ‖t-u‖ by
    rw [← sub_eq_add_neg]; exact norm_le_pi_norm (t-u) ()) hv.norm (by positivity) (by positivity)

theorem Observable.component_lip (h : S.Observable d c B ψ) (hv : S.Direction d P ψ v)
    (k : ℤ) (hx : x ∈ S.F.H 1) (hy : y ∈ S.F.H 1) :
    ‖component C v k ψ x-component C v k ψ y‖ ≤ B*‖C.log (x*y⁻¹)‖ := by
  have hi (x : G) (hx : x ∈ S.F.H 1) :
      Integrable (fun z => fourier (-k) z * trace () (Scheme.profile C v ψ x) 0 z) μ :=
    integrable_circle ((fourier _).continuous.mul ((h.profile hv hx).continuous () 0))
  simp only [component,project,fourierCoeff,smul_eq_mul]
  rw [← integral_sub (hi x hx) (hi y hy)]
  refine (norm_integral_le_of_norm_le_const (C := B*‖C.log (x*y⁻¹)‖) ?_).trans
    (by rw [probReal_univ,mul_one])
  filter_upwards with z
  rw [← mul_sub,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  unfold trace Scheme.profile
  rw [← h.swap_left hx (hv.line_mem _),← h.swap_left hy (hv.line_mem _)]
  have ht := S.start (hv.line_mem (((0 : Unit → ℝ) +
    Pi.single () (equivIco 1 0 z).val : Unit → ℝ) ()))
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using
    h.lip _ ((S.F.H _).mul_mem hx ht) _ ((S.F.H _).mul_mem hy ht)

theorem Observable.component_eigen (h : S.Observable d c B ψ) (hv : S.Direction d P ψ v)
    (k : ℤ) (hx : x ∈ S.F.H 1) (he : S.Eigen ψ x a) :
    S.Eigen (component C v k ψ) x a := by
  intro y hy
  simp only [component,project,fourierCoeff,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold trace Scheme.profile
  rw [← mul_assoc,← h.swap hx (hv.line_mem _) hy,mul_assoc,
    he _ ((S.F.H _).mul_mem (S.start (hv.line_mem _)) hy)]
  ring

theorem component_period (hv : S.Direction d P ψ v) (k : ℤ) (hx : x ∈ S.periods ψ) :
    x ∈ S.periods (component C v k ψ) := by
  refine ⟨hx.1,?_,hx.2.2⟩
  intro y hy
  have he : profile C v ψ (y*x) = profile C v ψ y := by
    funext t
    rw [profile,profile,← mul_assoc,hx.2.1 _ ((S.F.H _).mul_mem (S.start (hv.line_mem _)) hy)]
  rw [component,component,he]

theorem Observable.component (h : S.Observable d c B ψ) (hv : S.Direction d P ψ v)
    (k : ℤ) : S.Observable d c B (component C v k ψ) := by
  refine ⟨?_,fun x hx y hy => h.component_lip hv k hx hy,?_,?_,?_⟩
  · intro x hx
    exact project_unit (f := Scheme.profile C v ψ x)
      (fun _ => h.unit _ ((S.F.H _).mul_mem (S.start (hv.line_mem _)) hx)) () k 0
  · intro x hx y hy
    simpa only [one_mul] using h.component_eigen hv k (S.start hx)
      (a := 1) (fun _ h' => by rw [h.kernel _ hx _ h',one_mul]) y hy
  · obtain ⟨x,hx,z,hz,he⟩ := h.odd
    exact ⟨x,hx,z,hz,h.component_eigen hv k hx he⟩
  intro R hr u hu hm
  obtain ⟨q,hq,hq',hh⟩ := h.periodic hr u hu hm
  exact ⟨q,hq,hq',component_period hv k hh⟩

theorem Observable.component_frequency (h : S.Observable d c B ψ)
    (hv : S.Direction d P ψ v) (k : ℤ) :
    S.Frequency (Scheme.component C v k ψ) v k := by
  intro t x hx
  have he : Scheme.component C v k ψ (C.log.symm (t • v)*x) =
      project () k (Scheme.profile C v ψ x) (0+Pi.single () t) := by
    unfold Scheme.component project
    congr 1
    funext z
    simp only [trace,Scheme.profile,Pi.add_apply,Pi.zero_apply,zero_add,Pi.single_eq_same,
      ← mul_assoc,C.exp_add]
    rw [add_comm t]
  rw [he]
  exact (h.profile hv hx).character () k 0 t

theorem Observable.component_preserve {w : I → ℝ} {l : ℤ}
    (h : S.Observable d c B ψ) (hv : S.Direction d P ψ v) (k : ℤ)
    (hw : w ∈ S.V d) (hl : S.Frequency ψ w l) :
    S.Frequency (Scheme.component C v k ψ) w l := by
  intro t
  exact h.component_eigen hv k (S.start (S.exp_mem.mpr ((S.V _).smul_mem _ hw))) (hl t)

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
