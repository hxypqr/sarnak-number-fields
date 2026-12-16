module

public import SarnakK.DetectKPlane

/-!
# Inverting a unitriangular coordinate change one grade at a time

All entries of a given weight can be dealt with simultaneously.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev
open scoped Classical BigOperators

variable {I : Type} {w : I → ℕ} {T : (I → ℝ) → I → ℝ} {s : ℕ}

structure GradedChange (w : I → ℕ) (T : (I → ℝ) → I → ℝ) : Prop where
  zero : T 0 = 0
  delta : ∀ i x y, (∀ j, w j < w i → x j = y j) → T x i - T y i = x i - y i

namespace GradedChange

variable (h : GradedChange w T)

include h in
theorem lower {v u : I → ℝ} {n : ℕ} :
    (∀ i, w i < n → T v i = T u i) ↔ (∀ i, w i < n → v i = u i) := by
  constructor
  · intro he
    induction n with
    | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
    | succ n ih =>
      intro i hi
      have hh := h.delta i v u (fun j hj =>
        ih (fun l hl => he l (by omega)) j (by omega))
      exact sub_eq_zero.mp (hh.symm.trans (sub_eq_zero.mpr (he i hi)))
  intro he i hi
  exact sub_eq_zero.mp ((h.delta i v u (fun j hj => he j (hj.trans hi))).trans
    (sub_eq_zero.mpr (he i hi)))

include h in
theorem level (n : ℕ) (v : I → ℝ) : starts w n (T v) ↔ starts w n v := by
  simpa only [h.zero,Pi.zero_apply,starts] using h.lower (n := n) (v := v) (u := 0)

include h in
theorem fill (n : ℕ) (u : I → ℝ) : ∃ v, ∀ i, w i < n → T v i = u i := by
  induction n with
  | zero => exact ⟨0,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    let z := fun i => v i + (u i - T v i)
    refine ⟨z,fun i hi => ?_⟩
    have hh : ∀ j, w j < w i → z j = v j := by
      intro j hj
      simp only [z,hv j (by omega),sub_self,add_zero]
    have ha := h.delta i z v hh
    unfold z at ha ⊢
    linarith only [ha]

include h in
theorem bijective (hs : ∀ i, w i ≤ s) : Function.Bijective T := by
  constructor
  · intro v u he
    exact funext fun i => (h.lower (n := s+1) (v := v) (u := u)).mp
      (fun j _ => congrFun he j) i (Nat.lt_succ_of_le (hs i))
  intro u
  obtain ⟨v,hv⟩ := h.fill (s+1) u
  exact ⟨v,funext fun i => hv i (Nat.lt_succ_of_le (hs i))⟩

end GradedChange

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M)

namespace CentralData

include A in
theorem column_head {i j : X.I} (hi : X.degree i ≤ X.degree j) :
    X.lieCoord s (X.generator j) i = (Pi.single j (1:ℝ) : X.I → ℝ) i := by
  have hs : 1 ≤ s := (A.positive j).trans_le (A.bound _)
  have he (n : ℕ) : X.coord ((X.generator j)^n) i =
      (Pi.single j (1:ℝ) : X.I → ℝ) i * (n:ℝ)^1 := by
    rw [A.gen_power hi,pow_one,mul_comm]
  rw [lieCoord,show (fun n : ℕ => X.coord ((X.generator j)^n) i) =
    (fun n : ℕ => (Pi.single j (1:ℝ) : X.I → ℝ) i * (n:ℝ)^1) from funext he,
    Lifting.Interpolation.blend_moment hs,ite_eq_left rfl]

include A in
theorem change_columns : GradedChange X.degree (X.columns s) where
  zero := map_zero _
  delta i v u h := by
    rw [columns_apply,columns_apply,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · rw [A.column_head le_rfl,Pi.single_eq_same,mul_one,mul_one]
    · intro j _ hj
      by_cases hlt : X.degree j < X.degree i
      · rw [h j hlt,sub_self]
      rw [A.column_head (le_of_not_gt hlt),Pi.single_eq_of_ne hj.symm,mul_zero,mul_zero,sub_self]
    exact fun hi => (hi (Finset.mem_univ i)).elim

def firstEquiv : (X.I → ℝ) ≃ₗ[ℝ] (X.I → ℝ) :=
  LinearEquiv.ofBijective (X.columns s) (A.change_columns.bijective A.bound)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
