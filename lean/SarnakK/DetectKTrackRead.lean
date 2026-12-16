module

public import SarnakK.DetectKTrack

/-! # First velocities agree in logarithmic and original coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Polynomial PowerPath Interpolation
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} {A : X.CentralData s M}
    {f g : ℕ → X.G} {u v : X.I → ℝ}


theorem track_unique (hf : Track X f u) (hg : Track X f v) : u = v := by
  funext i
  obtain ⟨P,hp,hp'⟩ := hf.2 i
  obtain ⟨Q,hq,hq'⟩ := hg.2 i
  have he : P = Q := on_naturals (fun n => (hp' n).symm.trans (hq' n))
  rw [← hp,← hq,he]

theorem track_inv (A : X.CentralData s M) (hf : Track X f u) : Track X f⁻¹ (-u) := by
  choose P _ hp using hf.2
  choose p _ he using fun i => (A.law.formula i).1
  let Q := fun i => specialize (algebraMap ℚ ℝ) (p i) P
  let v := fun i => (Q i).coeff 1
  have hg : Track X f⁻¹ v := by
    refine ⟨by simp [hf.1],fun i => ⟨Q i,rfl,?_⟩⟩
    intro n
    unfold Q
    rw [Pi.inv_apply,he,eval_specialize]
    congr 1
    funext j
    rw [hp]
  have hz := track_mul A hg hf
  rw [inv_mul_cancel] at hz
  have h₁ := track_unique hz (track_const A)
  rwa [show -u = v from (eq_neg_of_add_eq_zero_left h₁).symm]

theorem track_pow (A : X.CentralData s M) (hf : Track X f u) (n : ℕ) :
    Track X (f^n) ((n:ℝ) • u) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_smul]; exact track_const A
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    exact track_mul A ih hf

theorem track_read (A : X.CentralData s M) (hf : Track X f u) (i : X.I) :
    ∃ P : Polynomial ℝ, P.coeff 1 = u i ∧ ∀ n : ℕ, A.logarithm (f n) i = P.eval (n:ℝ) := by
  choose p hp hp' using fun k => (track_pow A hf k).2 i
  have hs : 1 ≤ s := (A.positive i).trans_le (A.bound i)
  let a := fun k => (Interpolation.gridWeight s 1 k:ℝ)
  refine ⟨∑ k ∈ Finset.range (s+1), Polynomial.C (a k)*p (k+1),?_,?_⟩
  · have h := blend_coeff (d := s) (P := Polynomial.C (u i)*Polynomial.X)
      (natDegree_mul_le.trans (by simp [hs]))
      (f := fun n => u i*(n:ℝ)) (fun n => by simp) 1
    rw [finsetSum_coeff]
    simp only [coeff_C_mul,coeff_X_one,mul_one,hp,Pi.smul_apply,smul_eq_mul,a,blend] at h ⊢
    simpa only [mul_comm,mul_left_comm,mul_assoc] using h
  intro n
  rw [A.log_eq,lieCoord,blend,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul,eval_C,← hp',Pi.pow_apply,mul_comm]

end SarnakK.PrimeTransfer.MarkWave.OneParameter
