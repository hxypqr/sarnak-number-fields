module

public import SarnakK.KaiKGramCover

/-!
# A divisibility class and a norm threshold for the common factor
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def admissible (T : IdlK) (j : ℕ) (u : 𝓞 K) :=
  Ideal.span {(T.absNorm:𝓞 K)} ∣ Ideal.span {u} * T ∧
    (Ideal.span {(T.absNorm:𝓞 K)}).absNorm * j < (Ideal.span {u}).absNorm * T.absNorm

def gramStrip (e : Coordinates K) (N : ℕ) (a b : 𝓞 K) (T : IdlK) (j : ℕ)
    (U : Finset (𝓞 K)) :=
  U.filter fun u => admissible T j u ∧ quot T.absNorm (a*u) ∈ centredBox e N ∧
    quot T.absNorm (b*u) ∈ centredBox e N

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

theorem span_modulus_nonzero (hp : 0 < T.absNorm) :
    Ideal.span {(T.absNorm:𝓞 K)} ≠ (0:IdlK) :=
  mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne')

theorem common.norm_eq (hc : common T D u) :
    (Ideal.span {u}).absNorm * T.absNorm =
      (Ideal.span {(T.absNorm:𝓞 K)}).absNorm * D.absNorm := by
  rw [← map_mul,← map_mul]
  exact congrArg Ideal.absNorm hc

theorem common.unique (hp : 0 < T.absNorm) {D' : Ideal (𝓞 K)} (hc : common T D u)
    (hc' : common T D' u) : D = D' :=
  mul_left_cancel₀ (span_modulus_nonzero hp) (Eq.trans (Eq.symm hc) hc')

theorem common.admissible (hp : 0 < T.absNorm) (hc : common T D u) (hj : j < D.absNorm) :
    Vaughan.admissible T j u := by
  refine ⟨⟨D,hc⟩,?_⟩
  rw [hc.norm_eq]
  exact Nat.mul_lt_mul_of_pos_left hj (norm_pos (span_modulus_nonzero hp))

theorem admissible.exists_factor (h : admissible T j u) :
    ∃ D : IdlK, common T D u ∧ j < D.absNorm := by
  obtain ⟨⟨D,hD⟩,hh⟩ := h
  have hc : common T D u := hD
  rw [hc.norm_eq] at hh
  exact ⟨D,hc,lt_of_mul_lt_mul_left hh (Nat.zero_le _)⟩

theorem admissible.nonzero (h : admissible T j u) : u ≠ 0 := by
  intro he
  have hh := h.2
  simp [he] at hh

theorem admissible.reconstruct (ha : Balanced L I T a) (h : admissible T j u) :
    (T.absNorm:𝓞 K) * quot T.absNorm (a*u) = a*u := by
  obtain ⟨_,hc,_⟩ := h.exists_factor
  exact (ha.reconstruct h.nonzero hc).1

end SarnakK.PrimeClasses.Kai.Vaughan
