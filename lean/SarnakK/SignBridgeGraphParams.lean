module

public import SarnakK.SignBridgeGraphRoom
public import SarnakK.SignBridgeGraphReady
public import SarnakK.SignBridgeGraphSupply
public import SarnakK.RaisingBridgePrimaryBounds

/-!
# Primary and secondary thresholds for large-window graph extraction
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

/-- Limits at all three indices can be used at once, before the letters,
the moduli or the family of observables are specified. -/
theorem eventually_indices {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J : ℕ)
    {f g l : ℕ → Prop} (hf : ∀ᶠ i : ℕ in atTop, f i)
    (hg : ∀ᶠ u : ℕ in atTop, g u) (hl : ∀ᶠ D : ℕ in atTop, l D) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      ∀ D : ℕ, i+1 ≤ D → f i ∧ g u ∧ l D := by
  obtain ⟨I,hi⟩ := eventually_atTop.mp (hf.and hl)
  obtain ⟨U,hu⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop (((2^(2^(a*I+1) : ℕ) : ℕ) : ℝ)),
    eventually_ge_atTop (((2^(2^(U+1) : ℕ) : ℕ) : ℝ))] with X h₁ h₂
  intro i u H hw D hD
  have hm := hw.primary_index ha h₁
  exact ⟨(hi _ hm).1,hu _ (hw.large_index hb h₂),(hi _ (by omega : I ≤ D)).2⟩

set_option maxHeartbeats 1100000 in
theorem make_ready {A : BallSupply K} (hA : ThinBall A)
    (e : Coordinates K) {L β : ℝ} (hL : 1 < L) (hβ : 0 < β)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J : ℕ) (C₀ : ℝ) :
    ∃ R C M : ℝ, ∃ N : ℕ, 0 < N ∧ C₀*R < N ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^5 ≤ 2^i →
        Ready e A P J i u H N L X β R C M ((D:ℝ)^2)⁻¹ ((D:ℝ)^5)⁻¹ := by
  obtain ⟨R,N₀,hs₀⟩ := slide_geometry e
  obtain ⟨N,hgap⟩ := exists_nat_gt (max (16*R) (C₀*R))
  have hs : SlideGeometry e R N :=
    ⟨hs₀.pos,lt_of_le_of_lt (le_max_left _ _) hgap,hs₀.cap⟩
  have hn : 0 < N := Nat.cast_pos.mp
    (lt_trans (mul_pos (by norm_num) hs.pos) hs.gap)
  obtain ⟨C,hC,hc⟩ := annulus_card_bound e (2*(2*L)) (by linarith)
  obtain ⟨M,hM,hm⟩ := mark_room e (by linarith : 1 < 2*L) B J
  let T := 9*(M*(4*(2*L))^dK)*(1+C)*(1+(4*R+1)^dK)
  have ht := eventually_indices ha hb B J (eventually_ge_atTop (0:ℕ))
    (hA.enough.and (many_secondary A)) ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop T))
  refine ⟨R,C,M,N,hn,lt_of_le_of_lt (le_max_right _ _) hgap,?_⟩
  filter_upwards [ht,hc,hm,expanded_room e hL hβ R B J] with X h ht' hx hx'
  intro i u H hw P hp hmass D hD h₅
  obtain ⟨_,⟨⟨hpos,hsm,_⟩,hcard⟩,hT⟩ := h hw D hD
  obtain ⟨h₁,h₂,h₃⟩ := hx' hw
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hs,hx.1,zero_lt_one.trans hL,hβ.le,hC,hM.le,by positivity,by positivity,
    h₁,h₂,ht',hp,(hw.primary_mass hx.2.1 hp hmass).1,(hw.separated hb hx.2.1).ne,
    hw.long,hpos,hsm,(hx.2.2 hw).2,?_,?_,h₃⟩
  · rw [le_inv_mul_iff₀ (by positivity),mul_one]
    exact_mod_cast h₅.trans (hcard i (two_primary_le hw hb hx.2.1))
  · refine (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ ((D:ℝ)^5)⁻¹)).trans_eq ?_
    field_simp

end SarnakK.PrimeTransfer.MarkGraph
