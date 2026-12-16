module

public import SarnakK.RaisingBridgeFreezeCost
public import SarnakK.RaisingBridgeMarkedFirst

/-!
# Dimension descent whenever bounded horizontal relations persist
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

variable {r s m E : ℕ}

theorem horizontal_drop (e : Coordinates K) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r D m E : ℕ} {L X H β c C₀ : ℝ} {f : 𝓞 K → ℂ},
      0 < β → 0 < c → 1 ≤ H → 0 < X → 2 ≤ D → 2*dK ≤ D → E ≤ D^m → C ≤ D →
      2*boxOverlap K β c*C₀ ≤ D → (∑ n ∈ annulus K (2*L) X, ‖f n‖) ≤ C₀*X^dK →
      HorizontalFamily e f L X H β c r s D m E →
      NilFamily e f L X H β c r (kernelDegree s m) (D^freezeCost K m) := by
  obtain ⟨C,hC,h⟩ := horizontal_family_bound e s
  refine ⟨C,hC,?_⟩
  intro r D m E L X H β c C₀ f hβ hc hH hX hd hk hE hle ho hf hFam
  obtain ⟨hε,hε'⟩ := freeze_accuracy hd hle
  have hD : 0 < D := by omega
  obtain ⟨ι,inst,x,I,k,hk',w,ψ,g,hψ,hg,ht⟩ := h hβ hc hH (by positivity) hε hε' hFam
  obtain ⟨h₁,h₂,h₃,h₄⟩ := freeze_cost K m hd hk
  refine ⟨ι,inst,x,I,k,hk'.trans h₁,w,ψ,g,hψ.raise h₂,
    fun j => (hg j).mono le_rfl le_rfl (hE.trans h₃),?_⟩
  have hw : 0 ≤ windowTotal I L X f ψ g := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine freeze_surplus (by positivity) (by positivity) ?_ (by positivity) hw ho ?_ hf ht
  · unfold boxOverlap
    positivity
  exact_mod_cast h₄

theorem marked_horizontal_drop (hA : ThinBall A) (e : Coordinates K)
    (ha : 0 < a) (hb : 1 < b) (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c) (B J s : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ {r D m E : ℕ}, i+1 ≤ D → E ≤ D^m →
      HorizontalFamily e (markedSignal A P J u) L X H β c r s D m E →
      NilFamily e (markedSignal A P J u) L X H β c r (kernelDegree s m) (D^freezeCost K m) := by
  obtain ⟨C₀,_,h₀⟩ := marked_first_count A hA e hL ha hb B J
  obtain ⟨C,_,h⟩ := horizontal_drop e s
  have hi := (eventually_ge_atTop (2+2*dK)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max C (2*boxOverlap K β c*C₀))))
  filter_upwards [h₀,primary_eventually ha hi,eventually_gt_atTop (0:ℝ)] with X hsum hidx hx
  intro i u H hw P hp hm r D m E hd he
  obtain ⟨hi,hi'⟩ := hidx hw
  have hle : max C (2*boxOverlap K β c*C₀) ≤ (D:ℝ) :=
    hi'.trans (Nat.cast_le.mpr (by omega))
  have hH : 1 ≤ (H:ℝ) := by
    exact_mod_cast (show 1 ≤ H from lt_of_lt_of_le (by positivity) hw.long)
  exact h hβ hc hH hx (by omega) (by omega) he ((le_max_left _ _).trans hle)
    ((le_max_right _ _).trans hle) (hsum hw P hp hm)

theorem NilExclusion.horizontal
    (h : NilExclusion A e a b B J L β c r (kernelDegree s m))
    (hA : ThinBall A) (ha : 0 < a) (hb : 1 < b)
    (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i → ∀ E ≤ D^m,
      ¬HorizontalFamily e (markedSignal A P J u) L X H β c r s D m E := by
  obtain ⟨N,hN,h⟩ := h
  have hcost : 0 < freezeCost K m := by unfold freezeCost; omega
  refine ⟨freezeCost K m*N,by positivity,?_⟩
  filter_upwards [h,marked_horizontal_drop hA e ha hb hL hβ hc B J s] with X hex hdrop
  intro i u H hw hR P hp hm D hd hpow E he hFam
  rw [pow_mul] at hpow
  exact hex hw hR P hp hm _ (hd.trans (Nat.le_self_pow hcost.ne' D)) hpow
    (hdrop hw P hp hm hd he hFam)

end SarnakK.PrimeTransfer
