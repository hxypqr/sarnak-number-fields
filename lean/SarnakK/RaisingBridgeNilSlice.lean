module

public import SarnakK.RaisingBridgeCommonFamily
public import SarnakK.RaisingBridgeLawCode

/-!
# Weighted selection by model dimension and rational law
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

variable {ι : Type} {e : Coordinates K} {r s D : ℕ} {L X H β c : ℝ}
    {I : ι → Set (𝓞 K)} {ψ g : ι → 𝓞 K → ℂ} {x : ι → 𝓞 K}

theorem CutWindows.restrict {k : ℕ} (w : CutWindows e x I L X H β c k)
    {κ : Type} (j : κ → ι) (hj : Function.Injective j) :
    CutWindows e (x ∘ j) (I ∘ j) L X H β c k :=
  ⟨fun i => w.centre (j i),fun i l h => w.apart _ _ (mt (@hj i l) h),
    fun i => w.region (j i),fun i => w.sites (j i)⟩

omit [NumberField K] in
theorem WindowPeriod.restrict (hp : WindowPeriod ψ D) {κ : Type} (j : κ → ι) :
    WindowPeriod (ψ ∘ j) D := fun i => hp (j i)

theorem nil_colours (hg : ∀ i, NilAtom e (r+1) s D (g i)) :
    ∃ key : ι → Option (LawCode (r+1) s D),
      (∀ i, key i = none → NilAtom e r s D (g i)) ∧
      ∀ a, ∀ i, key i = some a →
        ∃ (p : FixedLaw (r+1) s D) (F : Space (r+1) → ℂ) (y : 𝓞 K → Space (r+1)),
          p.code = a ∧ p.chart.Observable p.L F ∧ LatticeTrajectory e s y ∧ g i = F ∘ y := by
  have h (i) : ∃ t : Option (LawCode (r+1) s D),
      (t = none → NilAtom e r s D (g i)) ∧
      ∀ a, t = some a →
        ∃ (p : FixedLaw (r+1) s D) (F : Space (r+1) → ℂ) (y : 𝓞 K → Space (r+1)),
          p.code = a ∧ p.chart.Observable p.L F ∧ LatticeTrajectory e s y ∧ g i = F ∘ y := by
    by_cases hl : NilAtom e r s D (g i)
    · exact ⟨none,fun _ => hl,fun _ h => by contradiction⟩
    obtain ⟨p,F,y,hF,hy,hg'⟩ := (hg i).top hl
    refine ⟨some p.code,fun h => by contradiction,?_⟩
    intro a he
    exact ⟨p,F,y,Option.some.inj he,hF,hy,hg'⟩
  choose key hk using h
  exact ⟨key,fun i => (hk i).1,fun a i => (hk i).2 a⟩

theorem select_weighted_colour [Fintype ι] {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (key : ι → α) (w : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hh : Fintype.card α * δ ≤ ∑ i, w i) :
    ∃ a : α, Nonempty {i // key i = a} ∧ δ ≤ ∑ j : {i // key i = a}, w j.val := by
  let W a := ∑ j : {i // key i = a}, w j.val
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  have hle : δ ≤ W a := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := α)) : 0 < (Fintype.card α:ℝ))
    rw [← Fintype.sum_fiberwise key w] at hh
    refine hh.trans ((Finset.sum_le_sum ha).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine ⟨a,?_,hle⟩
  by_contra h
  have : IsEmpty {i // key i = a} := not_nonempty_iff.mp h
  have he : W a = 0 := by simp [W]
  exact hδ.not_ge (hle.trans_eq he)

theorem law_budget (r s : ℕ) (hD : 2 ≤ D) {X : ℝ} (hx : 0 < X) (d : ℕ) :
    Fintype.card (Option (LawCode r s D)) * (X^d / ((D^(lawExponent r s+2):ℕ):ℝ)) ≤
      X^d / D := by
  have hd : 1 ≤ D := by omega
  have hu : Fintype.card (Option (LawCode r s D)) ≤ D^(lawExponent r s+1) := by
    rw [Fintype.card_option,pow_succ]
    have ht := lawCode_card r s hD
    have h := Nat.mul_le_mul_left (D^(lawExponent r s)) hD
    have h₁ : 1 ≤ D^(lawExponent r s) := one_le_pow₀ hd
    omega
  have hpos : 0 < D := by omega
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_pow,pow_succ _ (lawExponent r s+1)]
  field_simp

end SarnakK.PrimeTransfer
