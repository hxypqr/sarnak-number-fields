module

public import SarnakK.SignBridgeFlatThresholds
public import SarnakK.SignBridgeFlatSlope

/-!
# Tracking all derivative estimates down to order zero
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Ω V J I ι : Type} [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    {A : Finset V} {μ : Measure Ω}
    {G H : Finset ((↥A × J) × (↥A × J))} {Y N C W e K ρ L : ℝ}

variable {κ : Type} [Fintype κ] {M S η : ℝ} {d n : ℕ}
    {P : ↥A → Jet ι κ} {Δ : ((↥A × J) × (↥A × J)) → ι → ℝ}

def cost (ι : Type) [Fintype ι] (K S M : ℝ) : ℕ → ℝ
  | 0 => M + 3*width ι K M
  | n+1 => M + cost ι K S (nextBound ι K S M) n

def Flat (P : Jet ι κ) (d : ℕ) (K R : ℝ) (a : κ → ℝ) : Prop :=
  (∀ z u, ‖u‖ ≤ K → |P z 0 Fin.elim0 u - a z| ≤ R) ∧
  ∀ n ≤ d, Level P (n+1) K R

omit [Fintype κ] in
theorem Flat.extend {Q : Jet ι κ} {a : κ → ℝ}
    (h : Flat Q d K S a) (hM : 0 ≤ M) (hS : 0 ≤ S) (hq : Level Q (d+2) K M) :
    Flat Q (d+1) K (M+S) a := by
  refine ⟨fun z u hu => (h.1 _ _ hu).trans (le_add_of_nonneg_left hM),?_⟩
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with rfl|hlt
  · exact fun z α u hu => (hq z α u hu).trans (le_add_of_nonneg_right hS)
  exact fun z α u hu => (h.2 n (by omega) z α u hu).trans (le_add_of_nonneg_left hM)

theorem cost_nonneg (ι : Type) [Fintype ι] (hK : 0 ≤ K) (hs : 0 ≤ S) (hm : 0 ≤ M)
    (d : ℕ) : 0 ≤ cost ι K S M d := by
  induction d generalizing M with
  | zero => simp only [cost,width]; positivity
  | succ d ih => exact add_nonneg hm (ih (nextBound_nonneg ι hK hs hm))

omit [Fintype κ] in
theorem Flat.start {Q : Jet ι κ} {a : Entries κ ι 0 → ℝ}
    (h : Near Q 0 K (3*width ι K M) a) (hK : 0 ≤ K) (hm : 0 ≤ M)
    (hq : Level Q 1 K M) (S : ℝ) :
    Flat Q 0 K (cost ι K S M 0) (fun z => a (z,Fin.elim0)) := by
  rw [cost]
  refine ⟨fun z u hu => (h z Fin.elim0 u hu).trans (le_add_of_nonneg_left hm),?_⟩
  intro n hn
  have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
  subst n
  exact fun z α u hu => (hq z α u hu).trans
    (le_add_of_nonneg_right (by unfold width; positivity))

end SarnakK.Flatten
