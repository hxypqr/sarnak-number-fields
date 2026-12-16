module

public import SarnakK.RealizeKBinary

/-!
# Bounded Lipschitz interpolation of arbitrary interval data on a torus

Use the finite minimum formula for a real-valued Lipschitz extension
on the image under the coordinatewise circle embedding.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Torus
open Malcev Real
open scoped Classical BigOperators

variable {r N s D : ℕ} {f : ℤ → ℝ}

def interpolate (hN : (positiveInterval N).Nonempty) (f : ℤ → ℝ) (x : Fin r → ℂ) : ℝ :=
  (positiveInterval N).inf' hN (fun n => f n + dist x (sample r n))

theorem interpolate_sample (hN : (positiveInterval N).Nonempty) (hr : N ≤ 2^r)
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1) (n : ℤ) (hn : n ∈ positiveInterval N) :
    interpolate hN f (sample r n) = f n := by
  refine le_antisymm ((Finset.inf'_le _ hn).trans ?_) (Finset.le_inf' _ _ ?_)
  · rw [dist_self,add_zero]
  intro m hm
  by_cases h : n = m
  · subst m
    rw [dist_self,add_zero]
  have hn' := (abs_le.mp (hf n hn)).2
  have hm' := (abs_le.mp (hf m hm)).1
  linarith [sample_separation hr hn hm h]

theorem interpolate_bound (hN : (positiveInterval N).Nonempty)
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1) (x : GroupAt r) :
    |interpolate hN f (embed x)| ≤ 3 := by
  obtain ⟨n,hn,he⟩ := Finset.exists_mem_eq_inf' hN (fun n => f n + dist (embed x) (sample r n))
  rw [interpolate,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg dist_nonneg,dist_eq_norm]
  have hd := norm_sub_le (embed x) (sample r n)
  have hs : ‖sample r n‖ ≤ 1 := embed_norm _
  linarith [hf n hn,embed_norm x]

theorem interpolate_le (hN : (positiveInterval N).Nonempty) (f : ℤ → ℝ)
    (x y : Fin r → ℂ) : interpolate hN f x - interpolate hN f y ≤ dist x y := by
  obtain ⟨n,hn,he⟩ := Finset.exists_mem_eq_inf' hN (fun n => f n + dist y (sample r n))
  rw [interpolate,interpolate,he]
  have hu := Finset.inf'_le (fun m => f m + dist x (sample r m)) hn
  linarith [dist_triangle x y (sample r n)]

theorem interpolation (hs : 0 < s) (hd : 8 ≤ D) (hN : (positiveInterval N).Nonempty)
    (hr : N ≤ 2^r) (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1) :
    ∃ F : GroupAt r → ℂ, (table r hs (show 2 ≤ D by omega)).BoundedTest F ∧
      ∀ n ∈ positiveInterval N, F (linear (frequency r) n) = (f n:ℂ) := by
  refine ⟨fun x => (interpolate hN f (embed x):ℂ),⟨fun x => ?_,fun x y hy => ?_,
    fun x y => ?_⟩,fun n hn => congrArg Complex.ofReal (interpolate_sample hN hr hf n hn)⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact (interpolate_bound hN hf _).trans (by exact_mod_cast (show 3 ≤ D by omega))
  · have he : embed (x*y) = embed x := by
      funext i
      obtain ⟨a,ha⟩ := hy i
      change y.toAdd i = (a:ℝ) at ha
      change phase (x.toAdd i + y.toAdd i) = phase (x.toAdd i)
      rw [ha,phase_periodic]
    rw [he]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hxy := interpolate_le hN f (embed x) (embed y)
  have hyx := interpolate_le hN f (embed y) (embed x)
  rw [dist_comm] at hyx
  refine le_trans (b := dist (embed x) (embed y)) (abs_le.mpr ⟨by linarith,hxy⟩) ?_
  exact (embed_lip _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (norm_nonneg _))

end SarnakK.Hecke.CoordinateInverse.Torus
