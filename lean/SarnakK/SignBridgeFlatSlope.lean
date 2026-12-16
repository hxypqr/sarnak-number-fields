module

public import SarnakK.SignBridgeFlatNear

/-!
# The scalar displacement condition and descent by one derivative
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

def NoSlope (G : Finset ((↥A × J) × (↥A × J)))
    (Δ : ((↥A × J) × (↥A × J)) → ι → ℝ) (Y N ρ S : ℝ) : Prop :=
  ∀ H ⊆ G, ρ*Y*N^2 ≤ (H.card:ℝ) →
    ∀ (b : ↥A → ℝ) (w : ι → ℝ) (R : ℝ), 1 ≤ R →
      (∀ g ∈ H, |b g.1.1 - b g.2.1 + ∑ j, w j * Δ g j| ≤ R) → ‖w‖ ≤ S*R

def Matches (H : Finset ((↥A × J) × (↥A × J)))
    (Δ : ((↥A × J) × (↥A × J)) → ι → ℝ)
    (P : ↥A → Jet ι κ) (d : ℕ) (K : ℝ) : Prop :=
  ∀ g ∈ H, ‖Δ g‖ ≤ K ∧
    ∀ z n, n ≤ d → ∀ α, |P g.1.1 z n α 0 - P g.2.1 z n α (-Δ g)| ≤ K

def Ends (H : Finset ((↥A × J) × (↥A × J))) (p : ↥A → Prop) : Prop :=
  ∀ g ∈ H, p g.1.1 ∧ p g.2.1

omit [Fintype κ] in
theorem NoSlope.bound (h : NoSlope G Δ Y N ρ S) (hs : H ⊆ G)
    (hh : ρ*Y*N^2 ≤ (H.card:ℝ)) (hk : 1 ≤ K) (hm : 0 ≤ M) (hn : n ≤ d)
    (hp : ∀ x, Along (P x) d) (hc : Matches H Δ P d K) {a : Entries κ ι (n+1) → ℝ}
    (ha : Ends H fun x => Near (P x) (n+1) K M a) (z : κ) (α : Fin (n+1) → ι) :
    |a (z,α)| ≤ S * width ι K M := by
  let w : ι → ℝ := fun j => a (z,Fin.cons j (Fin.tail α))
  have hw : ‖w‖ ≤ S * width ι K M := by
    refine h H hs hh (fun x => P x z n (Fin.tail α) 0) w _
      (hk.trans (width_le ι (zero_le_one.trans hk) hm)) ?_
    intro g hg
    exact (hp _).compare (P := P g.1.1) hn z (Fin.tail α) (ha g hg).2 (Δ g)
      (hc g hg).1 ((hc g hg).2 _ n hn _)
  have hh' := (norm_le_pi_norm w (α 0)).trans hw
  simpa only [w,Real.norm_eq_abs,Fin.cons_self_tail] using hh'

omit [Fintype κ] in
theorem NoSlope.descend (h : NoSlope G Δ Y N ρ S) (hs : H ⊆ G)
    (hh : ρ*Y*N^2 ≤ (H.card:ℝ)) (hk : 1 ≤ K) (hm : 0 ≤ M) (hn : n ≤ d)
    (hp : ∀ x, Along (P x) d) (hc : Matches H Δ P d K) {a : Entries κ ι (n+1) → ℝ}
    (ha : Ends H fun x => Near (P x) (n+1) K M a) :
    Ends H fun x => Level (P x) (n+1) K (M + S * width ι K M) := by
  have aux (x) (hx : Near (P x) (n+1) K M a) :
      Level (P x) (n+1) K (M + S * width ι K M) := by
    intro z α u hu
    refine le_trans ?_ (add_le_add (hx z α u hu) (h.bound hs hh hk hm hn hp hc ha z α))
    exact (le_of_eq (congrArg abs (sub_add_cancel _ _).symm)).trans (abs_add_le _ _)
  exact fun g hg => ⟨aux _ (ha g hg).1,aux _ (ha g hg).2⟩

end SarnakK.Flatten
