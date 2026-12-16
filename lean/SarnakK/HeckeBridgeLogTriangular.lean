module

public import SarnakK.HeckeBridgeLogChart

/-!
# Triangularity of a weighted multiplication law and of its logarithm
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X₀" => F.space.coord

open PowerGrid MvPolynomial
variable {b j l : ℕ} {x y z a : G}

private theorem weighted_change {I : Type} {w : I → ℕ} (hw : ∀ i, 0 < w i)
    {p : MvPolynomial (I ⊕ I) ℚ} (hp : weightedTotalDegree (Sum.elim w w) p ≤ j)
    {x y x' y' : I → ℝ} (hx : ∀ i, w i < j → x i = x' i)
    (hy : ∀ i, w i < j → y i = y' i) :
    p.eval₂ (algebraMap ℚ ℝ) (Sum.elim x y) - p.eval₂ (algebraMap ℚ ℝ) (Sum.elim x' y') =
    (p.eval₂ (algebraMap ℚ ℝ) (Sum.elim x 0) - p.eval₂ (algebraMap ℚ ℝ) (Sum.elim x' 0)) +
    (p.eval₂ (algebraMap ℚ ℝ) (Sum.elim 0 y) - p.eval₂ (algebraMap ℚ ℝ) (Sum.elim 0 y')) := by
  let W := Sum.elim w w
  have hW : ∀ i, 0 < W i := by rintro (a|b); exact hw a; exact hw b
  simp only [MvPolynomial.eval₂_eq,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : ∃ i ∈ a.support, j ≤ W i
  · obtain ⟨i,hi,hj⟩ := h
    have h' : a.support = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi,support_single hW ((le_weightedTotalDegree _ ha).trans hp) hi hj⟩
    rcases i with i|i <;> simp [h']
  push Not at h
  have eq {f g : I ⊕ I → ℝ} (hh : ∀ i ∈ a.support, f i = g i) :
      (∏ i ∈ a.support, f i ^ a i) = ∏ i ∈ a.support, g i ^ a i :=
    Finset.prod_congr rfl fun i hi => by rw [hh i hi]
  have E (u u' v v' : I → ℝ) (hu : ∀ i, w i < j → u i = u' i)
      (hv : ∀ i, w i < j → v i = v' i) :
      (∏ i ∈ a.support, Sum.elim u v i ^ a i) =
      ∏ i ∈ a.support, Sum.elim u' v' i ^ a i := by
    apply eq
    rintro (i|i) hi
    · exact hu i (h _ hi)
    exact hv i (h _ hi)
  rw [E x x' y y' hx hy,E x x' 0 0 hx (fun _ _ => rfl),E 0 0 y y' (fun _ _ => rfl) hy]
  simp

def Agree (F : Flag e S d k s) (j : ℕ) (x y : G) : Prop :=
  ∀ i, F.space.degree i < j → F.space.coord x i = F.space.coord y i

theorem Agree.mono (h : F.Agree j x y) (hl : l ≤ j) : F.Agree l x y :=
  fun i hi => h i (hi.trans_le hl)

namespace Arithmetic

theorem change (h : F.Arithmetic) {x' y' : G} (hx : F.Agree j x x') (hy : F.Agree j y y')
    {i : F.space.I} (hi : F.space.degree i ≤ j) :
    X₀ (x*y) i - X₀ (x'*y') i = X₀ x i - X₀ x' i + (X₀ y i - X₀ y' i) := by
  obtain ⟨p,_,hp,he⟩ := (h.graded_formula i).2
  have hr := weighted_change h.degree_pos (hp.trans hi) hx hy
  rw [← h.law.zero,← he,← he,← he,← he,← he,← he,mul_one,mul_one,one_mul,one_mul] at hr
  exact hr

theorem mul_agree (h : F.Arithmetic) {x' y' : G} (hx : F.Agree j x x') (hy : F.Agree j y y') :
    F.Agree j (x*y) (x'*y') := by
  intro i hi
  apply sub_eq_zero.mp
  rw [h.change hx hy hi.le,hx _ hi,hy _ hi,sub_self,sub_self,zero_add]

theorem pow_agree (h : F.Arithmetic) (hx : F.Agree j x y) (n : ℕ) :
    F.Agree j (x^n) (y^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ,pow_succ]; exact h.mul_agree ih hx

theorem pow_change (h : F.Arithmetic) (hx : F.Agree j x y) {i : F.space.I}
    (hi : F.space.degree i ≤ j) (n : ℕ) :
    X₀ (x^n) i - X₀ (y^n) i = n * (X₀ x i - X₀ y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,h.change (h.pow_agree hx n) hx hi,ih,Nat.cast_succ,add_mul,one_mul]

theorem log_change (h : F.Arithmetic) (hx : F.Agree j x y) {i : F.space.I}
    (hi : F.space.degree i ≤ j) :
    F.logarithm x i - F.logarithm y i = X₀ x i - X₀ y i := by
  have hs : 1 ≤ s := (h.degree_pos i).trans_le (F.degree_le i)
  have ha := blend_moment hs 1 (X₀ x i - X₀ y i)
  simp only [pow_one] at ha
  unfold logarithm blend
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ha
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [← sub_mul,h.pow_change hx hi,mul_comm (↑(n+1:ℕ):ℝ)]

end Arithmetic
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
