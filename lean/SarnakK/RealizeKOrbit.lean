module

public import SarnakK.RealizeKDifference
public import SarnakK.HeckeBridgeCoefficientGrid

/-!
# Adapted group differences imply polynomial coordinates

It suffices to control the successive left differences at step one.
At depth k the i-th coordinate has degree at most weight(i) - k
and vanishes when k exceeds the weight. The proof descends on
the depth and then proceeds in increasing coordinate order.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Table
open Malcev PrimeTransfer PrimeTransfer.PowerPath Polynomial
open scoped Classical

variable {r s D : ℕ} {T : Table r s D} {f : ℤ → T.G} {k : ℕ}

def diff (f : ℤ → T.G) (n : ℤ) := f (n+1) * (f n)⁻¹

def Vanishes (T : Table r s D) (k : ℕ) (f : ℤ → T.G) : Prop :=
  ∀ i, T.law.weight i < k → ∀ n, T.law.coord (f n) i = 0

def Adapted (T : Table r s D) (f : ℤ → T.G) : Prop :=
  ∀ k ≤ s+1, T.Vanishes k ((diff (T := T))^[k] f)

def DegreeAt (T : Table r s D) (k : ℕ) (f : ℤ → T.G) (i : Fin r) : Prop :=
  ∃ p : Polynomial ℝ, (p ≠ 0 → p.natDegree + k ≤ T.law.weight i) ∧
    ∀ n : ℤ, T.law.coord (f n) i = p.eval (n:ℝ)

theorem vanished (h : T.Vanishes k f) (i : Fin r) (hi : T.law.weight i < k) :
    T.DegreeAt k f i :=
  ⟨0,fun hn => (hn rfl).elim,fun n => by rw [h i hi,eval_zero]⟩

theorem constant (h : T.Vanishes (k+1) (diff (T := T) f))
    (i : Fin r) (hi : T.law.weight i = k) : T.DegreeAt k f i := by
  have he (n : ℤ) : T.law.coord (f (n+1)) i = T.law.coord (f n) i := by
    have hz (j : Fin r) (hj : j ≤ i) := h j (Nat.lt_succ_of_le ((T.sorted hj).trans_eq hi)) n
    have ha := T.chain.add (diff (T := T) f n) (f n) i (.inl (fun j hj => hz j hj.le))
    rw [hz i le_rfl,zero_add,diff,inv_mul_cancel_right] at ha
    exact ha
  refine ⟨C (T.law.coord (f 0) i),fun _ => by rw [natDegree_C,zero_add,hi],?_⟩
  intro n
  rw [eval_C]
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (he _).trans ih
  | pred n ih => simpa using (he (-(n:ℤ)-1)).symm.trans (by rw [sub_add_cancel]; exact ih)

theorem integrate_coordinate
    (hd : ∀ j, T.DegreeAt (k+1) (diff (T := T) f) j)
    (i : Fin r) (hi : k < T.law.weight i)
    (ih : ∀ j, j < i → T.DegreeAt k f j) : T.DegreeAt k f i := by
  choose z hz hez using hd
  have hg' (j : Fin r) : ∃ p : Polynomial ℝ, p.natDegree ≤ T.law.weight j ∧
      ∀ n : ℤ, (if j < i then T.law.coord (f n) j else 0) = p.eval (n:ℝ) := by
    by_cases hj : j < i
    · obtain ⟨p,hp,he⟩ := ih j hj
      refine ⟨p,?_,fun n => by rw [ite_eq_left hj,he]⟩
      by_cases h : p = 0
      · simp [h]
      exact (Nat.le_add_right _ _).trans (hp h)
    exact ⟨0,by simp,fun n => by simp [hj]⟩
  choose g hg heg using hg'
  let b (n : ℤ) := T.law.coord.symm fun j => if j < i then T.law.coord (f n) j else 0
  let P := T.law.mulPoly i
  let Q := specialize (algebraMap ℚ ℝ) P (Sum.elim z g) -
      specialize (algebraMap ℚ ℝ) P (Sum.elim (fun _ => 0) g)
  have hq : Q.natDegree < T.law.weight i - k :=
    (saving_degree P (T.law.mulDegree i) z g hz hg).trans_lt (by omega)
  have step (n : ℤ) : T.law.coord (f (n+1)) i - T.law.coord (f n) i = Q.eval (n:ℝ) := by
    let a := diff (T := T) f n
    have hb : T.law.coord (b n) i = 0 := by simp [b]
    have he := T.chain.product (x := a) (y := f n) (a := a) (b := b n) i
      (fun _ _ => rfl) (fun j hj => by simp [b,hj])
    have ha : a * f n = f (n+1) := inv_mul_cancel_right _ _
    rw [ha,hb,sub_self,add_zero,sub_zero] at he
    have h₁ : (fun j => (Sum.elim z g j).eval (n:ℝ)) =
        Sum.elim (T.law.coord a) (T.law.coord (b n)) := by
      funext j
      cases j with
      | inl l => exact (hez l n).symm
      | inr l => simpa only [b,Equiv.apply_symm_apply,Sum.elim_inr] using (heg l n).symm
    have h₂ : (fun j => (Sum.elim (fun _ => (0 : Polynomial ℝ)) g j).eval (n:ℝ)) =
        Sum.elim (T.law.coord 1) (T.law.coord (b n)) := by
      funext j
      cases j with
      | inl l => simp [T.zero]
      | inr l => simpa only [b,Equiv.apply_symm_apply,Sum.elim_inr] using (heg l n).symm
    unfold Q P
    rw [eval_sub,eval_specialize,eval_specialize,h₁,h₂,← T.law.mulLaw,← T.law.mulLaw,
      one_mul,hb,sub_zero,he,add_sub_cancel_right]
  obtain ⟨p,hp,hp'⟩ := integrate (u := fun n => T.law.coord (f n) i) hq step
  exact ⟨p,fun _ => by omega,hp'⟩

theorem descend (h : T.Vanishes k f) (h' : T.Vanishes (k+1) (diff (T := T) f))
    (hd : ∀ i, T.DegreeAt (k+1) (diff (T := T) f) i) : ∀ i, T.DegreeAt k f i := by
  suffices aux : ∀ j, ∀ i : Fin r, i.val = j → T.DegreeAt k f i from fun i => aux _ i rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro i hi
    subst j
    rcases lt_trichotomy (T.law.weight i) k with hl|he|hg
    · exact vanished h i hl
    · exact constant h' i he
    exact integrate_coordinate hd i hg (fun j hj => ih _ hj j rfl)

theorem Adapted.degrees (h : T.Adapted f) (k : ℕ) (hk : k ≤ s+1) :
    ∀ i, T.DegreeAt k ((diff (T := T))^[k] f) i := by
  suffices aux : ∀ j k, k+j = s+1 →
      ∀ i, T.DegreeAt k ((diff (T := T))^[k] f) i from aux (s+1-k) k (by omega)
  intro j
  induction j with
  | zero =>
    intro k he i
    exact vanished (h k (by omega)) i (by have := T.bound i; omega)
  | succ j ih =>
    intro k he
    have h₁ := h (k+1) (by omega)
    have h₂ := ih (k+1) (by omega)
    rw [Function.iterate_succ_apply'] at h₁ h₂
    exact descend (h k (by omega)) h₁ h₂

theorem Adapted.trajectory (h : T.Adapted f) : Trajectory s (T.law.coord ∘ f) := by
  intro i
  obtain ⟨p,hp,he⟩ := h.degrees 0 (Nat.zero_le _) i
  have hs : p.natDegree ≤ s := by
    by_cases ha : p = 0
    · simp [ha]
    exact (hp ha).trans (T.bound i)
  refine ⟨fun j => p.coeff j.val,?_⟩
  intro n
  change ∀ n : ℤ, T.law.coord (f n) i = p.eval (n:ℝ) at he
  rw [Function.comp_apply,he,MarkWave.Lifting.Interpolation.eval_range hs]
  exact (Fin.sum_univ_eq_sum_range (fun j => p.coeff j * (n:ℝ)^j) _).symm

end SarnakK.Hecke.CoordinateInverse.Table
