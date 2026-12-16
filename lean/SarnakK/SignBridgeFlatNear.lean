module

public import SarnakK.SignBridgeFlatJets

/-!
# From the next level bound to a common approximate derivative
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {ι κ : Type} [Fintype ι] [Fintype κ] {K M S : ℝ} {d n : ℕ} {P Q : Jet ι κ}

abbrev Entries (κ ι : Type) (n : ℕ) := κ × (Fin n → ι)

def values (P : Jet ι κ) (n : ℕ) (b : Entries κ ι n) := P b.1 n b.2 0

def Near (P : Jet ι κ) (n : ℕ) (K M : ℝ) (a : Entries κ ι n → ℝ) : Prop :=
  ∀ z α u, ‖u‖ ≤ K → |P z n α u - a (z,α)| ≤ M

omit [Fintype κ] in
theorem Along.variation (h : Along P d) (hn : n ≤ d) (hm : Level P (n+1) K M)
    (z : κ) (α : Fin n → ι) (u : ι → ℝ) (hu : ‖u‖ ≤ K) :
    |P z n α u - P z n α 0| ≤ Fintype.card ι*K*M := by
  have hv := h.linear hn z α 0 u hu (M := M)
    (fun _ x hx => by simpa using hm z _ x hx)
  simpa using hv

theorem Along.close (h : Along Q d) (hn : n ≤ d) (hk : 0 ≤ K) (hp : 0 ≤ M)
    (hm : Level Q (n+1) K M) (u : ι → ℝ) (hu : ‖u‖ ≤ K)
    (hc : ∀ z α, |P z n α 0 - Q z n α u| ≤ K) :
    ‖values P n - values Q n‖ ≤ width ι K M := by
  rw [pi_norm_le_iff_of_nonneg (hk.trans (width_le ι hk hp))]
  rintro ⟨z,α⟩
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact (abs_sub_le (P z n α 0) (Q z n α u) _).trans
    (add_le_add (hc _ _) (h.variation hn hm z α u hu))

theorem Along.near (h : Along P d) (hn : n ≤ d) (hk : 0 ≤ K)
    (hm : Level P (n+1) K M) {a : Entries κ ι n → ℝ}
    (ha : ‖values P n - a‖ ≤ 2 * width ι K M) :
    Near P n K (3 * width ι K M) a := by
  intro z α u hu
  have ht := (norm_le_pi_norm (values P n - a) (z,α)).trans ha
  rw [Pi.sub_apply,values,Real.norm_eq_abs] at ht
  refine (abs_sub_le (P z n α u) (P z n α 0) _).trans ?_
  refine (add_le_add (h.variation hn hm z α u hu) ht).trans ?_
  unfold width
  linarith only [hk]

omit [Fintype κ] in
theorem Along.compare (h : Along Q d) (hn : n ≤ d) (z : κ) (α : Fin n → ι)
    {a : Entries κ ι (n+1) → ℝ} (ha : Near Q (n+1) K M a)
    (u : ι → ℝ) (hu : ‖u‖ ≤ K) (hc : |P z n α 0 - Q z n α (-u)| ≤ K) :
    |P z n α 0 - Q z n α 0 + ∑ j, a (z,Fin.cons j α) * u j| ≤ width ι K M := by
  have hh := h.linear hn z α (fun j => a (z,Fin.cons j α)) (-u)
    (by rwa [norm_neg]) (fun j x hx => ha _ _ x hx)
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add] at hh
  refine le_trans ?_ (add_le_add hc hh)
  exact (le_of_eq (congrArg abs (by ring))).trans (abs_add_le _ _)

end SarnakK.Flatten
