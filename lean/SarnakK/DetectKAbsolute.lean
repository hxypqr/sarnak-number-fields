module

public import SarnakK.DetectKNormalize

/-! # Selecting a single integer lift of a bracket phase on a dense set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}


def Bracket (L M : ℕ) (A : Finset ℕ) (α β : ℝ) (ζ : I → ℝ) (x : ℕ → I → ℝ) :=
  ∀ h ∈ A, Near (β + h*α + dot ζ (x h)) (M/(L:ℝ))

theorem Bracket.reduce (h : Bracket L M A α β ζ x) :
    Bracket L M A α (Int.fract β) ζ x := by
  intro i hi
  obtain ⟨n,hn⟩ := h i hi
  refine ⟨n-⌊β⌋,?_⟩
  rw [Int.cast_sub]
  convert hn using 2
  unfold Int.fract
  ring

theorem Bracket.small (hm : 11 ≤ M) (hi : Fintype.card I ≤ M) (hl : M ≤ L)
    (ha : A ⊆ Finset.range L) (hx : Lift M γ x) (hz : ∀ i, |ζ i| ≤ M)
    (hu : (L:ℝ)*|α| ≤ M) (hb : |β| ≤ 1)
    (h : Bracket L M A α β ζ x) :
    ∀ i ∈ A, ∃ n : ℤ, n ∈ Finset.Icc (-(4*(M:ℤ)^3)) (4*(M:ℤ)^3) ∧
      |β+i*α+dot ζ (x i)-n| ≤ M/(L:ℝ) := by
  intro i hh
  obtain ⟨n,hn⟩ := h i hh
  have hp : 0 < L := by omega
  have h₁ : (M:ℝ)/L ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hl)
  have h₂ : |(i:ℝ)*α| ≤ M := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp (ha hh)).le) (by positivity)).trans hu
  have h₃ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb h₂))
    (dot_bound hi hx (Nat.cast_nonneg _) hz i))
  have h₄ : |(n:ℝ)| ≤ 4*M^3 := by
    have ha := (abs_le.mp (hn.trans h₁))
    have hb := abs_le.mp h₃
    have hc : (M:ℝ) ≤ (M:ℝ)^3 := by exact_mod_cast Nat.le_self_pow (by omega : 3 ≠ 0) M
    have hd : (11:ℝ) ≤ M := by exact_mod_cast hm
    rw [abs_le]
    constructor <;> linarith
  have h₅ : |n| ≤ 4*(M:ℤ)^3 := by exact_mod_cast h₄
  exact ⟨n,Finset.mem_Icc.mpr (abs_le.mp h₅),hn⟩

theorem Bracket.absolute (hm : 11 ≤ M) (hi : Fintype.card I ≤ M) (hl : M ≤ L)
    (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (hx : Lift M γ x) (hz : ∀ i, |ζ i| ≤ M)
    (hu : (L:ℝ)*|α| ≤ M) (h : Bracket L M A α β ζ x) :
    ∃ b : ℝ, ∃ S ⊆ A, L ≤ M^5*S.card ∧
      ∀ i ∈ S, |b+i*α+dot ζ (x i)| ≤ M/(L:ℝ) := by
  let D := Finset.Icc (-(4*(M:ℤ)^3)) (4*(M:ℤ)^3)
  have hc : D.card ≤ M^4 := by
    unfold D
    rw [Int.card_Icc,pow_succ M 3,← Int.natCast_pow]
    have h₁ : 0 < M^3 := by positivity
    have h₂ : M^3*11 ≤ M^3*M := Nat.mul_le_mul_left _ hm
    omega
  have hb : |Int.fract β| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  choose! f hf hf' using h.reduce.small hm hi hl ha hx hz hu hb
  have hA := Nat.pos_of_mul_pos_left (by omega : 0 < M*A.card)
  have hM : 0 < M^4 := by positivity
  have hh : D.card*((A.card-1)/M^4) < A.card :=
    ((Nat.mul_le_mul_right _ hc).trans (Nat.mul_div_le _ _)).trans_lt (by omega)
  obtain ⟨n,_,hn⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hh
  refine ⟨Int.fract β-n,A.filter (fun i => f i = n),Finset.filter_subset _ _,?_,?_⟩
  · rw [pow_succ' M 4,mul_assoc,mul_comm (M^4)]
    have := (Nat.div_lt_iff_lt_mul hM).mp hn
    exact hd.trans (Nat.mul_le_mul_left M (by omega))
  intro i hi
  obtain ⟨hi',rfl⟩ := Finset.mem_filter.mp hi
  convert hf' i hi' using 2
  ring

end SarnakK.PrimeTransfer.MarkWave.OneParameter
