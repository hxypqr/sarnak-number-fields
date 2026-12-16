module

public import SarnakK.RaisingBridgeNilInduction

/-!
# From a dimension reduction and the common-character estimate to top cells

The stage-dependent cut count and reciprocal accuracy are bounded
by the primary index at an explicitly controlled threshold. The
dimension induction is only invoked after fixing the letter list.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

def NilEndpoint (A : BallSupply K) (e : Coordinates K) (r s : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L c : ℝ, 1 < L → 0 < c → NilExclusion A e a b B J L 1 c r s

def ComparisonInput (A : BallSupply K) (e : Coordinates K) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ NilReduction A e a b ∧
    ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
      ∀ L : ℝ, 1 < L → ∀ R : ℕ, ArchInput A a b B J L R

theorem ComparisonInput.endpoint (h : ComparisonInput A e) (r s : ℕ) : NilEndpoint A e r s := by
  intro a ha
  obtain ⟨b,hb,red,harch⟩ := h a ha
  exact ⟨b,hb,fun B hB J hJ L c hL hc =>
    red.exclude ha hb hB hJ hL zero_lt_one hc (harch B hB J hJ L hL) r s⟩

variable {T : Finset Letter} {d : Grades} {r s : ℕ}

set_option maxHeartbeats 1100000 in
theorem NilEndpoint.no_dense (h : NilEndpoint A e r s) (hT : LetterBounds T d r s D) :
    TowerNoDense A e (weightedWaves e T d) := by
  intro a ha
  obtain ⟨b,hb,h'⟩ := h a ha
  refine ⟨b,hb,?_⟩
  intro B hB J hJ L hL
  obtain ⟨c,hc,hs⟩ := coordinate_spacing e
  obtain ⟨β,l,g⟩ := slide_geometry e
  obtain ⟨N,_,ht⟩ := h' B hB J hJ L c hL hc
  refine ⟨β,l,g,?_⟩
  intro k hk θ hθ hrate
  have ht₁ := TowerEventually.index (hrate.pow (fun m => (inv_pos.mpr (hθ m)).le) 2)
  have ht₂ : TowerEventually (fun m i => k m + 2*dK + D ≤ i) :=
    ⟨_,(hk.add (.const _)).add (.const _),fun _ _ h => h⟩
  have ht₃ := TowerEventually.of_fixed (dyadic_dominates N)
  obtain ⟨V,hV,hv⟩ := primary_threshold ha (ht₁.and (ht₂.and ht₃))
    (ht.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨V,hV,?_⟩
  intro m X hx i u H hw hgrid P hp hm hd
  obtain ⟨⟨h₁,h₂,h₃⟩,hno,hX⟩ := hv m X hx hw
  have hi : (i+1)^N ≤ 2^i := by exact_mod_cast h₃
  apply hno hw hgrid P hp hm (i+1) le_rfl hi
  refine (hT.mono (show D ≤ i+1 by omega)).of_dense g hs hX (by positivity : 0 < (2:ℕ)^u)
    hw.long (hθ m) (Nat.succ_pos _) (by omega) ?_ hd
  exact h₁.trans (Nat.cast_le.mpr (Nat.le_succ i))

theorem ComparisonInput.no_dense (h : ComparisonInput A e)
    (ht : IntegralLetters T) (d : Grades) : TowerNoDense A e (weightedWaves e T d) := by
  obtain ⟨s,D,hT⟩ := ht.bounds d
  exact (h.endpoint _ _).no_dense hT

theorem ComparisonInput.top_cells (h : ComparisonInput A e)
    (ha : ThinBall A) (ht : IntegralLetters T) (d : Grades) :
    TowerTopCells A e (weightedWaves e T d) :=
  (weighted_model e T d).tower_top_of_no_dense ha (h.no_dense ht d)

end SarnakK.PrimeTransfer
