module

public import SarnakK.RaisingBridgeReverse

/-!
# The preimage window and geometric pullback costs

The rounding error only needs a mass bound on the preimage. This
uses the harmonic annulus bound at radius hY/n. The actual upper
atom pullbacks use the stronger piecewise dictionary condition.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

variable {e : Coordinates K} {L Y C δ R : ℝ} {h n : ℕ}
    (G : AnnulusGrid e L Y h C δ)
    {U : Set (↥(cube e h) → ℂ)} {P : Finset (𝓞 K)}

theorem AnnulusGrid.preimage_window (hn : 0 < n) (hP : P ⊆ annulus K 2 n)
    (hs : ∀ j v, G.toGrid.site j v ∈ annulus K (4*L) (h*Y))
    (hm : harmonicMoment (annulus K (8*L) (h*Y/n)) (fun _ => 1) ≤ R^2)
    (hu : ∀ b ∈ U, ∀ v, ‖b v‖ ≤ 1) :
    ∃ T, Nonempty (AtomWindow T R) ∧
      ∀ p ∈ P, ∀ A ∈ G.words U, WaveCost T 1 (primePull p A) := by
  let T : Set (𝓞 K → ℂ) := {f | ∃ p ∈ P, ∃ A ∈ G.words U, primePull p A = f}
  refine ⟨T,atomWindow_of_cover _ ?_ hm ?_,
    fun p hp A hA => .atom ⟨p,hp,A,hA,rfl⟩⟩
  · rintro _ ⟨p,hp,_,⟨b,_,rfl⟩,rfl⟩ x hx
    rw [primePull,neg_eq_zero]
    by_contra he
    obtain ⟨j,v,hv⟩ := G.toGrid.write_covered b (p*x) he
    have hu' := hs j v
    rw [hv] at hu'
    have hn' : 0 < (n : ℝ) := by positivity
    rw [show (h:ℝ)*Y=n*(h*Y/n) by field_simp] at hu'
    apply hx
    rw [show 8*L=2*(4*L) by ring]
    exact annulus_divide (by norm_num) hn' (hP hp) hu'
  rintro _ ⟨p,hp,A,hA,rfl⟩ x
  rw [primePull,norm_neg]
  exact G.toGrid.atom_unit hu A hA _

theorem tight_pull_cost (e : Coordinates K) {L a : ℝ} (hL : 1 < L) (ha : 1 < a)
    (ha₂ : a ≤ 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ Y : ℝ in atTop, ∀ {h n N : ℕ} {C C' δ δ' c H : ℝ},
    N = n*h → (G : AnnulusGrid e (a^3*L) Y h C δ) →
    (G' : AnnulusGrid e L Y N C' δ') → 0 ≤ c → 0 < H →
    ((tiles e (M+1)).card : ℝ) * c ≤ H →
    ∀ (U : Set (↥(cube e h) → ℂ)) (B : Set (↥(cube e N) → ℂ)),
    ∀ p ∈ annulus K a n, PullPieces e G'.side p M c U B →
    ∀ A ∈ G'.words B, WaveCost (G.words U) H (primePull p A) := by
  obtain ⟨M,hM,hd⟩ := dilation_diameter e
  refine ⟨M,hM,?_⟩
  filter_upwards [tight_grid_pull e hL ha] with Y hY
  intro h n N C C' δ δ' c H hN G G' hc hH ht U B p hp hpieces
  have hp' : p ∈ annulus K 2 n :=
    annulus_widen (zero_lt_one.trans ha) ha₂ (Nat.cast_nonneg _) hp
  exact G.pull_cost G' hM.le hc hH ht (hd hN p hp') hpieces (hY hN G G' p hp)

end SarnakK.PrimeTransfer
