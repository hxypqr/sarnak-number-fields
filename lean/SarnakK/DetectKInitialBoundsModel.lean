module

public import SarnakK.DetectKLiftWeight
public import SarnakK.DetectKSeries
public import SarnakK.DetectKInitialBounds
public import SarnakK.DetectKInitialPeriod
public import SarnakK.DetectKTopSpectrum

/-! # Initial quantitative model and return of a horizontal witness -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic PolynomialSpace.Horizontal
open scoped Classical BigOperators commutatorElement

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L B P r : ℕ} {A : X.CentralData s M}
    {U : Horizontal.Slice A} {f : ℕ → X.G} {ψ : X.G → ℂ} {m : ℤ}

def baseLaw (s : ℕ) := boundsCost s + initialPeriodCost s

def initRate (s r : ℕ) := (r+5)^r + pointCost s + 2

theorem baseLaw_pos (s : ℕ) : 0 < baseLaw s :=
  (boundsCost_pos s).trans_le (Nat.le_add_right _ _)

theorem model_bounds (h : Control A B) : (model A).Bounds (boundsCost s) B := by
  refine ⟨h.two,boundsCost_pos _,?_,?_,?_⟩
  · intro P hp x y
    simp only [model_log]
    exact (h.mono hp).bounds_mul x y
  · intro P hp x y
    simp only [model_log]
    exact (h.mono hp).bounds_conj x y
  intro P hp v w hv hw
  rw [model_log]
  exact (h.mono hp).bounds_comm v w hv hw

theorem initial_lip (h : Control A B) (ht : Test A B ψ m) (r : ℕ) (x y : X.G) :
    ‖ψ x - ψ y‖ ≤ (↑(B^initRate s r) : ℝ)*‖(model A).log (x*y⁻¹)‖ := by
  rw [model_log]
  by_cases he : ‖X.lieCoord s (x*y⁻¹)‖ ≤ 1
  · have hv : Horizontal.Controlled B ‖X.lieCoord s (x*y⁻¹)‖ (X.lieCoord s (x*y⁻¹)) :=
      ⟨he.trans h.one,le_mul_of_one_le_left (norm_nonneg _) h.one⟩
    refine (ht.lip _ _).trans ((mul_le_mul_of_nonneg_left
      (h.controlled_inverse hv).small (Nat.cast_nonneg B)).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Nat.cast_mul,← pow_succ']
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right h.pos (by unfold initRate; omega))
  have hb : B ≤ B^initRate s r := Nat.le_self_pow (by unfold initRate; omega) _
  have h₂ : (2:ℝ) ≤ (↑(B^initRate s r):ℝ) := by exact_mod_cast h.two.trans hb
  refine (norm_sub_le _ _).trans ((add_le_add (ht.unit _) (ht.unit _)).trans ?_)
  rw [one_add_one_eq_two]
  exact h₂.trans (le_mul_of_one_le_right (by positivity) (le_of_not_ge he))

theorem initial_data (h : Control A B) (hr : Fintype.card X.I ≤ r) {U : Horizontal.Slice A}
    (hu : plane B U.V) (hz : ∀ t, A.Z.z t ∈ U.H) (ht : Test A B ψ m) :
    (initial U).Weight s (baseLaw s) (B^initRate s r) ∧
    (initial U).Observable s (baseLaw s) (B^initRate s r) ψ := by
  have hb : B ≤ B^initRate s r := Nat.le_self_pow (by unfold initRate; omega) _
  have hstop : (initial U).F.H (s+1) = ⊥ := by
    change U.H ⊓ A.layer (s+1) = _
    rw [A.layer_stop,inf_bot_eq]
  refine ⟨⟨(model_bounds h).mono hb (Nat.le_add_right _ _),?_,hstop⟩,
    ⟨fun x _ => ht.unit x,fun x _ y _ => initial_lip h ht r x y,?_,?_,?_⟩⟩
  · exact fun i => (initial_short hr h.two hu i).mono
      (Nat.pow_le_pow_right h.pos (by unfold initRate; omega))
  · intro x hx y _
    rw [hstop,Subgroup.mem_bot] at hx
    rw [hx,one_mul]
  · let t := (1/2:ℝ)/(m:ℝ)
    exact ⟨A.Z.z t,by rw [initial_one]; exact hz t,_,fourier_ne ht.nonzero,
      fun y _ => ht.character t y⟩
  intro P hp v hv hw
  obtain ⟨q,hq,hq',he⟩ := h.initial_period ht (hb.trans hp) hv
  exact ⟨q,hq,hq'.trans (Nat.pow_le_pow_right (h.pos.trans_le (hb.trans hp))
    (Nat.le_add_left _ _)),Scheme.period_of_row hw (fun x _ => he x)⟩

theorem initial_witness (h : (initial U).Witness s L P f) :
    ∃ k : X.I → ℤ, Short.size P k ∧ U.Character k ∧ Obstruction A L P k f := by
  obtain ⟨k,hk,hc,p,hp,he,hn⟩ := h
  refine ⟨k,hk,⟨?_,?_⟩,?_⟩
  · exact fun hv => hc.active ((show (initial U).V 1 ≤ U.V from inf_le_left).trans hv)
  · intro x hx y hy
    rw [← model_char]
    exact hc.add.mul (by rwa [initial_one]) (by rwa [initial_one])
  intro i hi _
  rw [← model_char,Interpolation.blend_coeff hp he]
  exact hn i hi

end SarnakK.PrimeTransfer.MarkWave.OneParameter
