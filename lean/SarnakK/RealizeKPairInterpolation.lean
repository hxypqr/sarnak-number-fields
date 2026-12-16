module

public import SarnakK.RealizeKPairVertex

/-!
# Extending positive cube estimates to arbitrary real arguments
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting Lifting.Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d D n a b L : ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

open Polynomial in
theorem poly_lines {I : Type} {f : (I → ℝ) → ℝ} (hf : PolyFn d f) : OnLines d f := by
  obtain ⟨P,hP,he⟩ := hf
  intro x v
  let g (i : I) : Polynomial ℝ := C (x i) + X * C (v i)
  have hg (i) : (g i).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  refine ⟨PowerPath.specialize (RingHom.id ℝ) P g,?_,?_⟩
  · unfold PowerPath.specialize
    apply natDegree_sum_le_of_forall_le
    intro m hm
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine (natDegree_prod_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hP))
    apply Finset.sum_le_sum
    intro i _
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hg i)).trans_eq (mul_one _))
  intro t
  rw [he,PowerPath.eval_specialize]
  simp only [g,eval_add,eval_mul,eval_C,eval_X]
  rfl

theorem positive_cube {t : 𝓞 K} (ht : PositiveBox e L t) :
    ∃ u ∈ cube e L, t = firstPoint e + u := by
  refine ⟨t-firstPoint e,?_,by abel⟩
  apply (mem_cube_coords e _ _).mpr
  intro i
  have hi := ht i
  rw [map_sub,Pi.sub_apply,firstPoint,AddEquiv.apply_symm_apply]
  omega

theorem poly_ball {f : V → ℝ} (hf : PolyFn d f) (hl : d+1 ≤ L) {R B : ℝ} (hr : 0 ≤ R)
    (hb : ∀ u ∈ cube e L, |f (rawTime e (firstPoint e + u))| ≤ B)
    {x : V} (hx : ‖x‖ ≤ R*L) : |f x| ≤ boxCost d dK R * B := by
  have hg : Sampled d L B f := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := nodes_integral e hl y hy
    obtain ⟨u,hu,rfl⟩ := positive_cube ht
    exact hb u hu
  simpa only [Fintype.card_fin] using Lifting.Interpolation.box_bound (poly_lines hf) hl hr hg hx

theorem poly_zero (e : Coordinates K) {f : V → ℝ} (hf : PolyFn d f)
    (he : ∀ t, f (rawTime e t) = 0) (x : V) : f x = 0 := by
  have hx : ‖x‖ ≤ ‖x‖ * ((d+1:ℕ):ℝ) :=
    le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast Nat.succ_pos d)
  have hh := poly_ball (e := e) hf le_rfl (norm_nonneg _) (B := 0) (fun _ _ => by rw [he,abs_zero]) hx
  simpa only [mul_zero,abs_nonpos_iff] using hh

theorem poly_ext (e : Coordinates K) {f g : V → ℝ} (hf : PolyFn a f) (hg : PolyFn b g)
    (he : ∀ t, f (rawTime e t) = g (rawTime e t)) (x : V) : f x = g x :=
  sub_eq_zero.mp (poly_zero e ((hf.mono (Nat.le_add_right a b)).sub
    (hg.mono (Nat.le_add_left b a))) (fun t => sub_eq_zero.mpr (he t)) x)

end SarnakK.PrimeTransfer.MarkWave.NilPair
