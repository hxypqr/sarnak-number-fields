module

public import SarnakK.RealizeKPairCube

/-!
# Accumulation of scalar smoothness on the positive cube

Only increments with both endpoints in the cube are used. A path
of length the sum of the coordinates joins each point to the first
point, giving a bound independent of the side length.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Lifting.Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {L : ℕ} {t : 𝓞 K}
local notation "dK" => Module.finrank ℚ K

theorem positive_first (ht : t ∈ cube e L) : PositiveBox e L (firstPoint e + t) := by
  intro i
  rw [firstPoint_coords]
  have hi := (mem_cube_coords e _ _).mp ht i
  omega

def length (e : Coordinates K) (t : 𝓞 K) := ∑ i, (e t i).toNat

theorem length_le (ht : t ∈ cube e L) : length e t ≤ dK * L := by
  have hu (i) (_ : i ∈ Finset.univ) : (e t i).toNat ≤ L := by
    have hi := (mem_cube_coords e _ _).mp ht i
    omega
  exact (Finset.sum_le_sum hu).trans_eq (by simp)

theorem predecessor (ht : t ∈ cube e L) (h : t ≠ 0) :
    ∃ u ∈ cube e L, ∃ i, t = u + timeBasis e i ∧ length e t = length e u + 1 := by
  have he : ∃ i, 0 < e t i := by
    by_contra! hn
    apply h
    apply e.injective
    rw [map_zero]
    exact funext fun i => le_antisymm (hn i) ((mem_cube_coords e _ _).mp ht i).1
  obtain ⟨i,hi⟩ := he
  let u := t - timeBasis e i
  have hu (k) : e u k = e t k - (if k = i then 1 else 0) := by
    simp [u,timeBasis,Pi.single_apply]
  refine ⟨u,?_,i,(sub_add_cancel _ _).symm,?_⟩
  · apply (mem_cube_coords e _ _).mpr
    intro k
    have hk := (mem_cube_coords e _ _).mp ht k
    rw [hu]
    split
    · subst k; omega
    omega
  have hs (k) : (e t k).toNat = (e u k).toNat + (if k = i then 1 else 0) := by
    rw [hu]
    by_cases hk : k = i
    · subst k; simp; omega
    simp [hk]
  simp only [length,hs,Finset.sum_add_distrib]
  simp

def Increments (e : Coordinates K) (L : ℕ) (A : ℝ) (f : 𝓞 K → ℝ) :=
  ∀ t, PositiveBox e L t → ∀ j, PositiveBox e L (t+timeBasis e j) →
    |f (t+timeBasis e j) - f t| ≤ A/L

theorem Increments.walk {A : ℝ} {f : 𝓞 K → ℝ}
    (h : Increments e L A f) (ht : t ∈ cube e L) :
    |f (firstPoint e + t) - f (firstPoint e)| ≤ length e t * (A/L) := by
  suffices aux : ∀ n, ∀ u ∈ cube e L, length e u = n →
      |f (firstPoint e + u) - f (firstPoint e)| ≤ length e u * (A/L) from
    aux _ t ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu hn
    by_cases he : u = 0
    · simp [he,length]
    obtain ⟨v,hv,i,he',hl⟩ := predecessor hu he
    have h₁ := ih (length e v) (by omega) v hv rfl
    have hp := positive_first hu
    have hx : firstPoint e + u = firstPoint e + v + timeBasis e i := by
      rw [he',add_assoc]
    rw [hx] at hp ⊢
    have h₂ := h _ (positive_first hv) i hp
    refine (abs_sub_le _ (f (firstPoint e + v)) _).trans ((add_le_add h₂ h₁).trans_eq ?_)
    rw [hl,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem Increments.total {A : ℝ} {f : 𝓞 K → ℝ}
    (h : Increments e L A f) (hL : 0 < L) (ha : 0 ≤ A) (ht : t ∈ cube e L) :
    |f (firstPoint e + t) - f (firstPoint e)| ≤ dK * A := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  refine (h.walk ht).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (length_le ht))
    (div_nonneg ha hL'.le)).trans_eq ?_)
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hL'.ne']

end SarnakK.PrimeTransfer.MarkWave.NilPair
