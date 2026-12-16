module

public import SarnakK.SignBridgeLongProbe
public import SarnakK.RowSignZero

/-!
# One common global Gowers order for long and short sides
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open NumberField Hecke DifferenceLaw
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

private theorem box_gain (e : Coordinates K) (s : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, 0 < N → ∀ f : 𝓞 K → ℂ, ∀ z : ℕ, 0 < z →
      (z:ℝ)⁻¹ ≤ complexBoxUniformity (cube e N) (s+1) f →
      ((L*z:ℕ):ℝ)⁻¹ ≤ complexBoxUniformity (cube e N) (s+2) f := by
  let a := dK * (s+2)
  let L : ℕ := 2^a * (s+2)^a
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro N hN f z hz hu
  have hq : 0 < 2*N := by positivity
  have := modRing_finite K hq
  let _ := Fintype.ofFinite (ModRing K (2*N))
  let B := cube e N
  let ρ := (reduceMod K (2*N)).toAddMonoidHom
  let F := extendZero B ρ f
  have hB : PreservesDiff B ρ := preservesDiff_cube e le_rfl
  let p := (2:ℕ)^(s+1)
  have hp : 0 < p := by unfold p; positivity
  have hc : (Fintype.card (ModRing K (2*N)):ℝ)^(s+2) ≤
      (L:ℝ) * (cubesIn B (s+1)).card := by
    rw [card_modRing]
    norm_cast
    unfold L a
    rw [← pow_mul,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (cubesIn_scale_le e (s+1) N hN)
  have h₀ : 0 < ((cubesIn B (s+1)).card:ℝ) := by
    have hB' : 0 < B.card := by unfold B; rw [card_cube]; positivity
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty (Finset.card_pos.mp hB') _)
  have h₁ : (((L*z:ℕ):ℝ)⁻¹)^p ≤ gowersPower s F := by
    have hpow := pow_le_pow_left₀ (by positivity) hu p
    rw [show p = (2:ℕ)^(s+1) from rfl,complexBoxUniformity_pow hB,le_div_iff₀ h₀] at hpow
    unfold F
    rw [complexPower_extendZero hB,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
    rw [← mul_assoc,mul_comm _ (L:ℝ)]
    refine (mul_le_mul_of_nonneg_right ?_ h₀.le).trans hpow
    have hp' : (L:ℝ) ≤ L^p := by exact_mod_cast Nat.le_self_pow hp.ne' L
    refine (mul_le_mul_of_nonneg_right hp' (by positivity)).trans_eq ?_
    rw [← mul_pow,Nat.cast_mul L z,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have h₂ := ((pow_le_pow_left₀ (by positivity) h₁ 2).trans
    (gowersPower_sq_le s F)).trans (complexPower_extendZero_le hB (s+1) f)
  rw [← pow_mul,show p*2 = (2:ℕ)^(s+2) from (pow_succ 2 (s+1)).symm] at h₂
  have hpos : 0 ≤ complexBoxUniformity B (s+2) f :=
    Real.rpow_nonneg (div_nonneg (complexCubeSum_nonneg hB (s+1) f) (by positivity)) _
  by_contra! h
  exact (pow_lt_pow_left₀ h hpos (by positivity : (2:ℕ)^(s+2) ≠ 0)).not_ge h₂

theorem long_probe_succ (A : BallSupply K) (e : Coordinates K)
    {s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 1 ≤ C)
    {u : ℕ → ℕ} (hu : TowerBound u) (hp : ∀ n, 0 < u n)
    {η : ℕ → ℝ} (hη : RealTowerBound (fun n => (η n)⁻¹)) (he : ∀ n, 0 < η n) :
    ∃ z : ℕ → ℕ, TowerBound z ∧ (∀ n, 0 < z n) ∧
    ∀ n i : ℕ, z n ≤ i →
      ∀ {S : Set (𝓞 K → ℂ)} {k : ℕ} {τ : ℝ}
        {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ}
        {W : Set (↥(cube e (2^i*h)) → ℂ)},
      A.Cell i ξ (u n : ℝ)⁻¹ P → 2^i*(i+1)^7 ≤ h →
      LocalProbe e S k P (2^i*h) s (u n : ℝ)⁻¹ (η n) →
      GlobalProbe e (2^i*h) (2^s) W (z n : ℝ)⁻¹ τ →
      DetectRows (cubeClasses e P (2^i*h)) (cutRows e S k P (2^i*h))
        W (u n : ℝ)⁻¹ τ (ratio K i) (C*u n) := by
  obtain ⟨z,hz,hzp,hdet⟩ := long_probe A e hs hC hu hp hη he
  have hpow : 2 ≤ (2:ℕ)^s := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  have hr : 0 < rank s := by unfold rank; omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hm' : 2^s = m+2 := by unfold rank at hm; omega
  obtain ⟨L,hL,hgain⟩ := box_gain e m
  refine ⟨fun n => L*z n,(TowerBound.const L).mul hz,
    fun n => Nat.mul_pos hL (hzp n),?_⟩
  intro n i hi S k τ P hP ξ h W hcell hh hl hg
  have hzi : z n ≤ i := (Nat.le_mul_of_pos_left _ hL).trans hi
  refine hdet n i hzi hcell hh hl ?_
  intro F hF hU
  rw [hm] at hU
  apply hg F hF
  rw [hm']
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  exact hgain _ (by positivity) _ (z n) (hzp n) hU

end SarnakK.PrimeTransfer.MarkWave
