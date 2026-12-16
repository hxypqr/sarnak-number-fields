module

public import SarnakK.DetectKDescendPhase

/-! # Polynomial dependence on the inverse correlation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators


def Cost (f : ℕ → ℕ) := ∃ E : ℕ, ∀ M : ℕ, 2 ≤ M → f M ≤ M^E

namespace Cost
variable {f g h : ℕ → ℕ}

theorem const (c : ℕ) : Cost (fun _ => c) := by
  refine ⟨c,fun M hM => ?_⟩
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hM _)

theorem param : Cost (fun M => M) := ⟨1,fun _ _ => (pow_one _).symm.le⟩

theorem mul (hf : Cost f) (hg : Cost g) : Cost (fun M => f M * g M) := by
  obtain ⟨E,hE⟩ := hf
  obtain ⟨F,hF⟩ := hg
  exact ⟨E+F,fun M hM => by rw [pow_add]; exact Nat.mul_le_mul (hE M hM) (hF M hM)⟩

theorem pow (hf : Cost f) (d : ℕ) : Cost (fun M => f M ^ d) := by
  obtain ⟨E,hE⟩ := hf
  exact ⟨E*d,fun M hM => by rw [pow_mul]; exact Nat.pow_le_pow_left (hE M hM) d⟩

theorem add (hf : Cost f) (hg : Cost g) : Cost (fun M => f M + g M) := by
  obtain ⟨E,hE⟩ := hf
  obtain ⟨F,hF⟩ := hg
  refine ⟨max E F + 1,fun M hM => ?_⟩
  have h : 0 < M := by omega
  rw [pow_succ]
  calc
    f M + g M ≤ M^max E F + M^max E F :=
      Nat.add_le_add ((hE M hM).trans (Nat.pow_le_pow_right h (le_max_left _ _)))
        ((hF M hM).trans (Nat.pow_le_pow_right h (le_max_right _ _)))
    _ ≤ _ := by rw [← Nat.mul_two]; gcongr

theorem gain (hf : Cost f) (hg : Cost g) (hh : Cost h) :
    Cost (fun M => gainCost (f M) (g M) (h M)) :=
  ((((const 8).mul hf).add (((const 512).mul (hf.pow 2)).mul hh)).add
    (((const 8).mul hf).mul hg)).add
    ((((const 16).mul hf).mul ((const 8).mul hf)).mul hh)

theorem step (d j : ℕ) (hf : Cost f) (hg : Cost g) :
    Cost (fun M => stepCost d j (f M) (g M)) :=
  (hf.mul hg).gain ((hg.pow (d-j+1)).mul (const (j+1)))
    ((const (tailCost d j)).mul (hg.pow (d-j+2)))

end Cost

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)


def Direction (e : Coordinates K) (d j : ℕ) (x : 𝓞 K) :=
  ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ f : 𝓞 K → ℝ,
    (Terms.monomials e d).Spans f → Large e L M f → Bound L j (M^E) (part d j f x)

theorem uniform {I : Type} (S : Finset I) {d : ℕ} (j : I → ℕ) (x : I → 𝓞 K)
    (h : ∀ i ∈ S, Direction e d (j i) (x i)) :
    ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ f : 𝓞 K → ℝ,
      (Terms.monomials e d).Spans f → Large e L M f →
      ∀ i ∈ S, Bound L (j i) (M^E) (part d (j i) f (x i)) := by
  unfold Direction at h
  choose! u hu using h
  refine ⟨S.sup u,?_⟩
  intro M L hM hL f hf hm i hi
  have h' : M^(u i) ≤ M^S.sup u :=
    Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := u) hi)
  exact (hu i hi M L hM (h'.trans hL) f hf hm).mono h'

end SarnakK.PrimeTransfer.MarkWave.Weyl
