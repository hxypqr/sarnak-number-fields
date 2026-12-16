module

public import SarnakK.HeckeBridgeStart
public import SarnakK.HeckeBridgeExplicit

/-!
# Splitting the late marks only at the final length

A positive pairing on the product of the two full ranges lets us first
select a dyadic scale and then a substantial angular cell there. The
level argument uses only tests from the last dictionary, regardless of
how many earlier changes of length were made.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)

def BallSupply.TerminalWaves {J : ℕ} {M R δ : ℝ}
    (d : Parameters J (2 * (M+1)) R δ) (ξ c C G L X : ℝ)
    (D t u : ℕ) (B : Set Test) : Prop :=
  ∀ F ∈ B, ∀ i ∈ Finset.Ico t (D*t), ∀ P, A.Cell i ξ c P →
    2 * G^2 ≤ liftCutoff d G * (P.card : ℝ) ∧
    WaveWitness d P (annulus K (4 * L) (X / ((2^i : ℕ) : ℝ)))
      (Finset.Ico u (D*u)) (fun r => A.T (2^r)) F C G (atomCutoff d C) (liftCutoff d G)

set_option maxHeartbeats 2800000 in
theorem BallSupply.terminal_bound_bounded (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ M R Y κ : ℝ, 0 < M ∧ 0 < R ∧ 0 < Y ∧ 0 < κ ∧ ∃ D₀ N : ℕ, 1 < D₀ ∧
    ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, 2 ≤ J → ∀ d : Parameters J (2 * (M+1)) R δ,
    ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 < c ∧
    c⁻¹ ≤ κ * (1+ξ⁻¹)^Module.finrank ℝ (mixedEmbedding.mixedSpace K) * δ⁻¹ ∧
    ∀ C G : ℝ, 0 ≤ C → 0 ≤ G →
    ∀ D t u : ℕ, D₀ ≤ D → N ≤ t → D*t ≤ u →
    ∀ X : ℝ, Y ≤ X / ((2^u : ℕ) : ℝ) → normCeiling K (D*u)^4 ≤ X / ((2^u : ℕ) : ℝ) →
    ∀ B : Set Test, A.TerminalWaves d ξ c C G L X D t u B →
    ∀ F ∈ B, (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2*L) X, F n = 0) →
      totalPair (dyadicRange A.T D t) (dyadicRange A.T D u) 1 F < 2 * δ := by
  have hl := zero_lt_one.trans hL
  have h₄ : 1 < 4*L := by linarith
  obtain ⟨R,hR,hinput⟩ := annulus_harmonic_bound e (L := 2*L) (by linarith)
  obtain ⟨M,hM,hbottom⟩ := annulus_harmonic_bound e h₄
  obtain ⟨D₀,N₀,hD₀,hvar⟩ := A.range_variance e h₄ zero_lt_one
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (hinput.and (hbottom.and hvar))
  obtain ⟨_,_,hpieces⟩ := A.dyadic_lower
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 hpieces
  obtain ⟨κ,hκ,N₂,hselect⟩ := A.select_cell_bounded
  refine ⟨M,R,max 1 Y,κ*(2*(M+1)*M),hM,hR,zero_lt_one.trans_le (le_max_left _ _),
    by positivity,D₀,N₀+N₁+N₂+1,hD₀,?_⟩
  intro δ hδ J hJ d ξ hξ
  obtain ⟨c,hc,hsize,hN₂⟩ := hselect ξ M δ hξ hM hδ
  refine ⟨c,hc,hsize.trans_eq (by ring),?_⟩
  intro C G hC hG
  obtain ⟨hv,hv',hτ,hτ',herr⟩ := explicit_cutoffs d (by positivity) hR C hG
  intro D t u hD ht hu X hX hceil B hwave F hF hnorm hout
  have hwide := hD₀.trans_le hD
  have htu := (Nat.le_mul_of_pos_left t hwide.le).trans hu
  have hpos : 0 < X := by
    have hpos' : 0 < X / ((2^u : ℕ) : ℝ) :=
      zero_lt_one.trans_le ((le_max_left _ _).trans hX)
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < ((2^u : ℕ) : ℝ))).mp hpos'
  have hxy := (le_max_right _ _).trans hX
  have hle : X / ((2^u : ℕ) : ℝ) ≤ X := div_le_self hpos.le
    (by exact_mod_cast (show 1 ≤ (2:ℕ)^u from one_le_pow₀ (by decide)))
  have hen := (energy_on_window F _ hout hnorm).trans (hY X (hxy.trans hle)).1
  have hf : (Function.support F).Finite :=
    (annulus K (2*L) X).finite_toSet.subset fun x hx =>
      Classical.byContradiction fun h => hx (hout x h)
  have hne (s : ℕ) (hs : t ≤ s) : (Finset.Ico s (D*s)).Nonempty :=
    Finset.nonempty_Ico.mpr (by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hwide (by omega : 0 < s))
  have hpiece (s : ℕ) (hs : t ≤ s) (i : ℕ) (hi : i ∈ Finset.Ico s (D*s)) :
      (A.T (2^i)).Nonempty := by
    have hi' := (Finset.mem_Ico.mp hi).1
    exact (hN₁ i (by omega)).1
  by_contra! hbig
  obtain ⟨i,hi,hlarge⟩ := select_first_total (R := fun i => A.T (2^i)) (hne t le_rfl)
    (hpiece t le_rfl) (dyadic_pairwise A.T A.inj A.bounds _)
    (dyadic_prime A.T A.bounds _) (dyadicRange A.T D u) F hf
  have hit := (Finset.mem_Ico.mp hi).1
  have hiu := (Finset.mem_Ico.mp hi).2.trans_le hu
  have hlow : X / ((2^u : ℕ) : ℝ) ≤ X / ((2^i : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hpos.le (by positivity)
      (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hiu.le))
  obtain ⟨hone,hvar'⟩ := (hY _ (hxy.trans hlow)).2
  have hvq := hvar' D u u hD (by omega) le_rfl (hceil.trans hlow)
  rw [one_pow] at hvq
  have hq := dyadic_prime A.T A.bounds (Finset.Ico u (D*u))
  have hd := A.before_range (D := D) hiu
  obtain ⟨P,hP,hgain⟩ := hN₂ i (by omega) L X hl _ hq hd hone hvq F hnorm hout
    (hbig.trans hlarge)
  obtain ⟨hcard,W,hstart,hbot,htop,hlift⟩ := hwave F hF i hi P hP
  obtain ⟨f⟩ := family_of_lifts (d := d) (b := R⁻¹) hP.2.1 hP.prime hP.inj hP.comparable
    hC hR le_rfl W hstart hbot hv.le hv' htop hτ.le hτ' hG hcard herr hlift
  exact hgain.not_ge (marked_amplification (Q := fun r => A.T (2^r)) (d := d)
    (hne u htu) (hpiece u htu) (dyadic_pairwise A.T A.inj A.bounds _) hq hM.le hR
    (by omega : 1 ≤ J) hone hvq hf hen hP.prime (fun p hp => hd p (hP.1 hp)) f).le

theorem BallSupply.terminal_bound (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ M R Y : ℝ, 0 < M ∧ 0 < R ∧ 0 < Y ∧ ∃ D₀ N : ℕ, 1 < D₀ ∧
    ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, 2 ≤ J → ∀ d : Parameters J (2 * (M+1)) R δ,
    ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 < c ∧ ∀ C G : ℝ, 0 ≤ C → 0 ≤ G →
    ∀ D t u : ℕ, D₀ ≤ D → N ≤ t → D*t ≤ u →
    ∀ X : ℝ, Y ≤ X / ((2^u : ℕ) : ℝ) → normCeiling K (D*u)^4 ≤ X / ((2^u : ℕ) : ℝ) →
    ∀ B : Set Test, A.TerminalWaves d ξ c C G L X D t u B →
    ∀ F ∈ B, (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2*L) X, F n = 0) →
      totalPair (dyadicRange A.T D t) (dyadicRange A.T D u) 1 F < 2 * δ := by
  obtain ⟨M,R,Y,κ,hM,hR,hY,_,D,N,hD,h⟩ := A.terminal_bound_bounded e hL
  refine ⟨M,R,Y,hM,hR,hY,D,N,hD,?_⟩
  intro δ hδ J hJ d ξ hξ
  obtain ⟨c,hc,_,hbound⟩ := h δ hδ J hJ d ξ hξ
  exact ⟨c,hc,hbound⟩

end SarnakK.Hecke
