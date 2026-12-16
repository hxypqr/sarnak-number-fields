module

public import SarnakK.MixedKBundle

/-!
# Finite schedules and monotonicity of the row obstruction
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open Filter

theorem RowRelation.mono {e : Coordinates K} {r m : ℕ} {A : Stage e r}
    {S : Finset (𝓞 K)} {D E : ℝ}
    (h : RowRelation A S m D) (hle : D ≤ E) : RowRelation A S m E := by
  obtain ⟨w,hw,hb,x,hx,P,hp,he⟩ := h
  exact ⟨w,hw,fun i => (hb i).trans hle,x,hx,P,hp,fun t ht => (he t ht).trans hle⟩

theorem raise_rows {e : Coordinates K} {r D f q : ℕ} {A : Stage e r}
    {S : Finset (𝓞 K)} (hD : 0 < D) (hle : f ≤ q)
    (h : ∃ m : ℕ, 0 < m ∧ m ≤ D^f ∧ RowRelation A S m ((D:ℝ)^f)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ D^q ∧ RowRelation A S m ((D:ℝ)^q) := by
  obtain ⟨m,hm,hm',hr⟩ := h
  exact ⟨m,hm,hm'.trans (Nat.pow_le_pow_right hD hle),
    hr.mono (pow_le_pow_right₀ (by exact_mod_cast hD) hle)⟩

abbrev RankSchedule (r : ℕ) := Σ i : Fin r, Fin (i.val+1)

def rankMax {r : ℕ} (f : Fin r → ℕ) : ℕ := Finset.univ.sup f

theorem le_rankMax {r : ℕ} (f : Fin r → ℕ) (i : Fin r) : f i ≤ rankMax f :=
  Finset.le_sup (f:=f) (Finset.mem_univ i)

def rankRequests {r : ℕ} (p : ∀ i : Fin r, Fin (i.val+1) → LiftRequest) :
    RankSchedule r → LiftRequest := fun j => p j.1 j.2

end SarnakK.PrimeTransfer.ArchPeriod
