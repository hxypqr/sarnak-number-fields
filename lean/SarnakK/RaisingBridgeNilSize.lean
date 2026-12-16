module

public import SarnakK.RaisingBridgeNilFamily

/-!
# Finite coefficient and Lipschitz bounds for fixed integral models
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

structure IntegralModel {p : Presentation} (M : Realization p) : Prop where
  exactAction : M.Exact
  sorted : Monotone M.law.weight
  gen : ∀ i, M.law.coord (M.gen i) = Pi.single i 1
  integral : ∀ x, x ∈ M.lattice ↔ ∀ i, ∃ z : ℤ, M.law.coord x i = z

variable {p : Presentation} {M : Realization p} {s D : ℕ}

theorem NilSize.model (h : NilSize M s D) : IntegralModel M :=
  ⟨h.exactAction,h.sorted,h.gen,h.integral⟩

theorem PolySize.bound {ι : Type} (P : MvPolynomial ι ℚ) : ∃ n : ℕ, PolySize n n P := by
  let h (m) := (P.coeff m).num.natAbs + (P.coeff m).den
  let n := 1+P.totalDegree+P.support.sup h
  refine ⟨n,by unfold n; omega,?_,?_⟩
  · intro m
    by_cases hm : m ∈ P.support
    · have hi := Finset.le_sup (f := h) hm
      unfold h at hi
      unfold n h
      omega
    have he := not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hm)
    simp [he]
  intro m
  by_cases hm : m ∈ P.support
  · have hi := Finset.le_sup (f := h) hm
    unfold h at hi
    unfold n h
    omega
  have he := not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hm)
  rw [he,Rat.den_zero]
  unfold n
  omega

theorem IntegralModel.bounded (h : IntegralModel M) : ∃ s D, NilSize M s D := by
  choose a ha using fun i => PolySize.bound (M.law.mulPoly i)
  choose b hb using fun i => PolySize.bound (M.law.invPoly i)
  obtain ⟨C,hC,d,hd⟩ := p.chart.displacement_modulus
  obtain ⟨n,hn⟩ := exists_nat_gt (max p.L (p.L*C))
  let s := Finset.univ.sup M.law.weight + Finset.univ.sup a + Finset.univ.sup b
  have h₁ (i) : a i ≤ s := by
    have := Finset.le_sup (f := a) (Finset.mem_univ i)
    unfold s
    omega
  have h₂ (i) : b i ≤ s := by
    have := Finset.le_sup (f := b) (Finset.mem_univ i)
    unfold s
    omega
  have h₃ : max p.L (p.L*C) ≤ ((s+n:ℕ):ℝ) :=
    hn.le.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  refine ⟨s,s+n,h.exactAction,h.sorted,h.gen,h.integral,?_,
    fun i => (ha i).mono (h₁ i) ((h₁ i).trans (Nat.le_add_right _ _)),
    fun i => (hb i).mono (h₂ i) ((h₂ i).trans (Nat.le_add_right _ _)),
    (le_max_left _ _).trans h₃,?_⟩
  · intro i
    have := Finset.le_sup (f := M.law.weight) (Finset.mem_univ i)
    unfold s
    omega
  intro x y hx hy
  have he := hd (R := 1) le_rfl x y hx hy
  rw [one_pow,mul_one] at he
  exact (mul_le_mul_of_nonneg_left he p.nonneg).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₃) (norm_nonneg _))

/-- One algebraic realization for every letter on the initial finite list. -/
def IntegralLetters (T : Finset Letter) : Prop :=
  ∀ b ∈ T, ∃ M : Realization b.data, IntegralModel M

structure LetterBounds (T : Finset Letter) (d : Grades) (r s D : ℕ) : Prop where
  dim : ∀ b ∈ T, b.data.dim ≤ r
  grades : ∀ b ∈ T, ∀ i, d b i ≤ s
  size : ∀ b ∈ T, ∃ M : Realization b.data, NilSize M s D

theorem IntegralLetters.bounds {T : Finset Letter} (h : IntegralLetters T) (d : Grades) :
    ∃ s D : ℕ, LetterBounds T d (T.sup fun b => b.data.dim) s D := by
  have h₀ (b : ↥T) : ∃ n : ℕ, ∃ M : Realization b.val.data, NilSize M n n := by
    obtain ⟨M,hM⟩ := h b.val b.property
    obtain ⟨s,D,h'⟩ := hM.bounded
    exact ⟨s+D,M,h'.mono (Nat.le_add_right _ _) (Nat.le_add_left _ _)⟩
  choose n M hM using h₀
  let a := Finset.univ.sup n
  let b := T.sup (fun t => Finset.univ.sup (d t))
  refine ⟨a+b,a,fun t ht => Finset.le_sup (f := fun t => t.data.dim) ht,?_,?_⟩
  · intro t ht i
    have hu : Finset.univ.sup (d t) ≤ b :=
      Finset.le_sup (f := fun t => Finset.univ.sup (d t)) ht
    exact (Finset.le_sup (Finset.mem_univ i)).trans (hu.trans (Nat.le_add_left _ _))
  intro t ht
  let j : ↥T := ⟨t,ht⟩
  have hu : n j ≤ a := Finset.le_sup (Finset.mem_univ j)
  exact ⟨M j,(hM j).mono (hu.trans (Nat.le_add_right _ _)) hu⟩

end SarnakK.PrimeTransfer
