module

public import SarnakK.RaisingBridgeVerticalChoose

/-!
# A common vertical frequency with the horizontal exclusion unchanged

All complexity losses are applied before the graph is constructed.
The horizontal degree and height supplied as inputs are passed through
verbatim, since the polynomial trajectories are never altered in the
branch retaining the original group.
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


open VerticalLine OrdinaryLaw

def CenterLift (r s : ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∀ᶠ D : ℕ in atTop, ∀ {p : Presentation} {M : Realization p},
    p.dim = r+1 → NilSize M s D → ∀ j : Fin p.dim, (∀ i, i ≤ j) → CenterCertificate M j (D^d)

variable {r s t F E : ℕ}

theorem VerticalLine.order_pos (r s : ℕ) : 0 < order r s := by
  unfold order VerticalChart.modelOrder kernelOrder
  positivity

set_option maxHeartbeats 1200000 in
theorem NoHorizontalFamily.vertical {H C₀ : ℝ} {f : 𝓞 K → ℂ}
    (h : NoHorizontalFamily e f L X H β c r s D t F)
    (hx : 0 < X) (hc : 0 < c) (hβ : 0 < β) (hH : 1 ≤ H) (hd : 0 < D)
    (he : 2*D ≤ E)
    (ht : VerticalChart.Ready r s E)
    (ht' : VerticalChart.Ready r s (E^budget s))
    (hl : (PowerPath.integer_modulus s).choose ≤ E)
    (hcent : ∀ {p : Presentation} {M : Realization p}, p.dim = r+1 → NilSize M s D →
      ∀ j : Fin p.dim, (∀ i, i ≤ j) → CenterCertificate M j E)
    (ho : 2*boxOverlap K β c*C₀ ≤ E) (hf : (∑ n ∈ annulus K (2*L) X, ‖f n‖) ≤ C₀*X^dK) :
    VerticalFamily e f L X H β c r s (E^budget s) t F ∨
      NilFamily e f L X H β c r (verticalDegree r s) ((E^budget s)^order r s) := by
  obtain ⟨p,M,hr,hM,ι,inst,x,I,k,hk,hW,ψ,Z,g,hψ,hZ,hg,hno,htot⟩ := h
  let j : Fin p.dim := ⟨r,by omega⟩
  have hj (i : Fin p.dim) : i ≤ j := by
    change i.val ≤ r
    omega
  have hE : D ≤ E := by omega
  have hE' : D ≤ E^budget s := hE.trans (Nat.le_self_pow (budget_pos _).ne' _)
  have hmain : X^dK/E ≤ windowTotal I L X f ψ (fun i n => Z i (coords (g i) (rawTime e n))) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast he)).trans htot
  have hm : 2 * (∑ i, ∑ n ∈ annulus K (2*L) X with n ∈ I i, ‖f n‖) ≤ (E:ℝ)*X^dK := by
    have hp : 0 ≤ boxOverlap K β c := by unfold boxOverlap; positivity
    refine (mul_le_mul_of_nonneg_left ((hW.mass_bound hc hβ.le hH _ _).trans
      (mul_le_mul_of_nonneg_left hf hp)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ho (by positivity)
  have hg' : KernelGrowth.Good M s E :=
    ⟨hM.mono le_rfl hE,ht.two,ht.degree,by rw [hr]; exact ht.card⟩
  let u (i : ι) (n : 𝓞 K) := coords (g i) (rawTime e n)
  obtain ⟨Z',hZ',hchosen,hh⟩ := VerticalLine.choose hg' hj (hcent hr hM j hj)
    ht.interpolation hl hx.le hZ u (fun i => (hψ i).1) hm hmain
  have hp : 0 < E^budget s := hd.trans_le hE'
  rcases hchosen with ⟨w,hw⟩|⟨hs,l,hl',hle,hchar⟩
  · right
    have hle : E^budget s ≤ (E^budget s)^order r s := Nat.le_self_pow (order_pos _ _).ne' _
    have hu (i) : LatticeTrajectory e s (u i) :=
      latticeTrajectory_iff.mpr ⟨g i,hg i,fun _ => rfl⟩
    exact ⟨ι,inst,x,I,k,hk.trans (hE'.trans hle),hW,ψ,fun i => Z' i ∘ u i,
      hψ.raise (hE'.trans hle),fun i => VerticalLine.atom (hZ' i) (hw i) (hu i) hr ht',
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hle)).trans hh⟩
  left
  refine ⟨p,M,hr,hM.mono le_rfl hE',ι,inst,x,I,k,hk.trans hE',hW,ψ,Z',g,
    hψ.raise hE',hZ',hg,hno,j,hj,hs,l,hl',hle,hchar,?_⟩
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2))).trans hh

theorem marked_vertical_drop (hA : ThinBall A) (e : Coordinates K)
    (ha : 0 < a) (hb : 1 < b) (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c) (B J : ℕ)
    (hcent : CenterLift r s) :
    ∃ v : ℕ, 0 < v ∧ ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ {D t F : ℕ}, i+1 ≤ D → NoHorizontalFamily e (markedSignal A P J u) L X H β c r s D t F →
      VerticalFamily e (markedSignal A P J u) L X H β c r s (D^v) t F ∨
        NilFamily e (markedSignal A P J u) L X H β c r (verticalDegree r s) ((D^v)^order r s) := by
  obtain ⟨d,hd,hh⟩ := hcent
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hh.and (VerticalChart.ready r s))
  obtain ⟨C₀,_,h₀⟩ := marked_first_count A hA e hL ha hb B J
  have hi := (eventually_ge_atTop (n+2)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max (PowerPath.integer_modulus s).choose (2*boxOverlap K β c*C₀))))
  refine ⟨d*budget s,Nat.mul_pos (by omega) (budget_pos _),?_⟩
  filter_upwards [h₀,primary_eventually ha hi,eventually_gt_atTop (0:ℝ)] with X hsum hidx hx
  intro i u H hw P hp hm D t F hD hf
  obtain ⟨hi,hi'⟩ := hidx hw
  have hd' : 2 ≤ D := by omega
  have hp' : 0 < D := by omega
  have hle : 2*D ≤ D^d := (Nat.mul_le_mul_right D hd').trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right hp' hd)
  have hn' : n ≤ D^d := by omega
  have hi'' : max (PowerPath.integer_modulus s).choose (2*boxOverlap K β c*C₀) ≤ (↑(D^d):ℝ) :=
    hi'.trans (Nat.cast_le.mpr (by omega))
  have hH : 1 ≤ (H:ℝ) := by
    exact_mod_cast (show 1 ≤ H from lt_of_lt_of_le (by positivity) hw.long)
  rw [pow_mul]
  exact hf.vertical hx hc hβ hH hp' hle (hn _ hn').2
    (hn _ (hn'.trans (Nat.le_self_pow (budget_pos s).ne' _))).2 ((le_max_left _ _).trans hi'')
    (hn D (by omega)).1 ((le_max_right _ _).trans hi'') (hsum hw P hp hm)

end SarnakK.PrimeTransfer
