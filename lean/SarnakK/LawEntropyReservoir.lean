module

public import SarnakK.LawEntropyColours

/-!
# Retaining the heavy colours in each dyadic list

The input lists are thinned before quantization. Discarding low-mass
colours then preserves half the reciprocal mass. Each surviving fibre
contains at least two primes as soon as the lower exponent dominates the
number of colours.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Finset Hecke Seed
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}

structure Source (A : BallSupply K) where
  c : ℝ
  pos : 0 < c
  N : ℕ
  list : ℕ → Finset (𝓞 K)
  subset : ∀ i ≥ N, list i ⊆ A.T (2^i)
  lower : ∀ i ≥ N, c / ((i:ℝ)+1) ≤ ∑ p ∈ list i, invNorm p
  upper : ∀ i ≥ N, (∑ p ∈ list i, invNorm p) ≤ (c+2) / ((i:ℝ)+1)

theorem source (A : BallSupply K) : Nonempty (Source A) := by
  obtain ⟨c,hc,N,hN⟩ := large_lists A
  choose! f hs hl hu using hN
  exact ⟨⟨c,hc,N,f,hs,hl,hu⟩⟩

def bins (K : Type) [Field K] [NumberField K] (C L : ℕ) : ℝ :=
  Fintype.card (Colours (dim K) C L)

theorem bins_pos (K : Type) [Field K] [NumberField K] (C L : ℕ) :
    0 < bins K C L := Nat.cast_pos.mpr Fintype.card_pos

namespace Source

variable (P : Source A) (G : Mesh K C L) (i : ℕ)

abbrev Hue (K : Type) [Field K] [NumberField K] (C L : ℕ) := Colours (dim K) C L

def fibre (j : Hue K C L) := (P.list i).filter fun p => G.colour i p = j

def amount (j : Hue K C L) := ∑ p ∈ P.fibre G i j, invNorm p

def threshold (C L i : ℕ) := P.c / ((i:ℝ)+1) / (2 * bins K C L)

def keep := Finset.univ.filter fun j => P.threshold C L i ≤ P.amount G i j

theorem threshold_pos : 0 < P.threshold C L i := by
  have hc := P.pos
  have hb := bins_pos K C L
  unfold threshold
  positivity

theorem amount_nonneg (j : Hue K C L) : 0 ≤ P.amount G i j :=
  sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

theorem sum_amount : ∑ j, P.amount G i j = ∑ p ∈ P.list i, invNorm p :=
  Finset.sum_fiberwise (P.list i) (G.colour i) invNorm

theorem sum_keep (hi : P.N ≤ i) :
    P.c / 2 / ((i:ℝ)+1) ≤ ∑ j ∈ P.keep G i, P.amount G i j := by
  let t := P.threshold C L i
  have h : (∑ j, P.amount G i j) ≤
      (∑ j ∈ P.keep G i, P.amount G i j) + ∑ _j : Hue K C L, t := by
    rw [keep,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_add_of_nonneg_right (P.threshold_pos i).le
    · next hh => rw [zero_add]; exact (not_le.mp hh).le
  rw [sum_amount,sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have h₁ : bins K C L * t = P.c / 2 / ((i:ℝ)+1) := by
    have hb := bins_pos K C L
    unfold t threshold
    field_simp
  change _ ≤ _ + bins K C L * t at h
  rw [h₁] at h
  rw [div_right_comm P.c 2] at h ⊢
  linarith only [P.lower i hi,h]

private theorem pow_two (i : ℕ) (hi : 5 ≤ i) : (i:ℝ) * (i+1) ≤ (2:ℝ)^i := by
  induction i,hi using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [Nat.cast_succ,pow_succ]
    have h : 5 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith

theorem two (hi : P.N ≤ i) (h₀ : 5 ≤ i) (hb : 8 * bins K C L ≤ P.c * i)
    (j : Hue K C L) (hj : j ∈ P.keep G i) : 2 ≤ (P.fibre G i j).card := by
  have ht : P.threshold C L i ≤ P.amount G i j := (mem_filter.mp hj).2
  have hc := P.pos
  have hbin := bins_pos K C L
  have he : 2 / (2:ℝ)^i ≤ P.threshold C L i / 2 := by
    unfold threshold
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (i:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left (pow_two i h₀) hc.le]
  have h : P.amount G i j ≤ (P.fibre G i j).card * (P.threshold C L i / 2) := by
    refine le_trans (sum_le_sum (s := P.fibre G i j)
      (g := fun _ => P.threshold C L i / 2) ?_) ?_
    · exact fun p hp => (reciprocal_atom A i p (P.subset i hi (mem_filter.mp hp).1)).trans he
    · rw [sum_const,nsmul_eq_mul]
  have h₂ : (2:ℝ) ≤ (P.fibre G i j).card := by
    apply le_of_mul_le_mul_right _ (show 0 < P.threshold C L i / 2 by
      exact half_pos (P.threshold_pos i))
    linarith only [ht,h]
  exact_mod_cast h₂

end Source
end SarnakK.OrdinaryLaw.EntropyGrid
