module

public import SarnakK.SignBridgeLineCutoff

/-!
# Short progression detection with a fixed global order
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Short PrimeClasses


set_option maxHeartbeats 1800000 in
theorem short_probe (A : BallSupply K) (e : Coordinates K)
    (hv : CentredCounts e 2) (hpat : ShortPatterns e) {s : ℕ} (hs : 0 < s) :
  ∀ {C : ℝ}, 1 ≤ C → ∀ {u : ℕ → ℕ}, TowerBound u → (∀ n, 0 < u n) →
    ∀ {η : ℕ → ℝ}, RealTowerBound (fun n => (η n)⁻¹) → (∀ n, 0 < η n) →
    ∃ z : ℕ → ℕ, TowerBound z ∧ (∀ n, 0 < z n) ∧
    ∀ n i : ℕ, z n ≤ i →
      ∀ {S : Set (𝓞 K → ℂ)} {k : ℕ} {τ : ℝ}
        {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ}
        {W : Set (↥(cube e (2^i*h)) → ℂ)},
      A.Cell i ξ (u n : ℝ)⁻¹ P → (i+1)^7 ≤ h → h ≤ (i+1)^19 →
      LocalProbe e S k P (2^i*h) s (u n : ℝ)⁻¹ (η n) →
      GlobalProbe e (2^i*h) (2^s) W (z n : ℝ)⁻¹ τ →
      DetectRows (cubeClasses e P (2^i*h)) (cutRows e S k P (2^i*h))
        W (u n : ℝ)⁻¹ τ (ratio K i) (C*u n) := by
  intro a ha u hu hp η hη he
  obtain ⟨C,L,hC,hL,hline⟩ := line_comparison e A s hs
  obtain ⟨D,hD,hD'⟩ := centred_first_moment e hv (show 1 ≤ (C:ℝ) by exact_mod_cast hC)
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.1 hD'
  let ε n := (4*demand (a*u n) L (η n) (u n:ℝ)⁻¹)⁻¹
  have hε : RealTowerBound (fun n => (ε n)⁻¹) := inverse_demand ha hL hu hη he
  have ha' := zero_lt_one.trans_le ha
  have hup (n) : 0 < (u n:ℝ) := Nat.cast_pos.mpr (hp n)
  have hε' (n) : 0 < ε n := inv_pos.mpr (mul_pos (by norm_num)
    (demand_pos (mul_pos ha' (hup n)) hL (he n) (inv_pos.mpr (hup n))))
  obtain ⟨k,R,_,hR,hk',hR',hk,hfit,hkR⟩ := select_scale hD hs hC hε hε'
  obtain ⟨T,H,hT,hH,hH',hest⟩ := estimates_of_patterns hpat hs hC hR hR' hkR hε hε'
  obtain ⟨J,hJ,hJ',hcost⟩ := crossing_threshold dK (2^s) hε hH hε' hH'
  obtain ⟨z,hz,hz',hcut⟩ := cutoff hR hJ hJ' dK (2^s) C i₀ hT
  refine ⟨z,hz,hz',?_⟩
  intro n i hi S b τ P hP ξ h W hcell hlo hhi hloc hglob F hF hstrong
  obtain ⟨hj,hi',hi₀',ht,hc,hroom,hr⟩ := hcut n i hi
  have hih : i ≤ h := ((Nat.le_succ i).trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)).trans hlo
  have hh : 0 < h := hi'.trans hih
  have hN : 0 < 2^i*h := by positivity
  have := modRing_finite K (show 0 < period (2^i*h) by unfold period; positivity)
  let _ := Fintype.ofFinite (ModRing K (period (2^i*h)))
  obtain ⟨hb,hp'⟩ := hline (2^i)
  refine hglob F hF ((inv_anti₀ (Nat.cast_pos.mpr (hJ' n)) (Nat.cast_le.mpr hj)).trans ?_)
  refine global_of_lines hs (hk' n) hi' hh hhi (hfit n) (hR' n) (hJ' n) hroom
    (hr.trans hih) hL hD.le (hH' n).le (inv_pos.mpr (hup n)) (mul_pos ha' (hup n))
    (he n) (ε := ε n) rfl (hk n) (hcost n) hcell (hcell.1.trans hb) (hi₀ i hi₀')
    (hest n i ht) ?_ hloc hF hstrong
  intro j hji p f
  exact hp' (hc.trans hih) (hfit n) hji p.val (hcell.1 p.property) (hk' n) f

end SarnakK.PrimeTransfer.MarkWave
