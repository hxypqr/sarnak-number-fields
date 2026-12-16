module

public import SarnakK.EdgeWindow

/-!
# Pointwise bounds for ambient and embedded prime weights
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K
open ColourMatrix Frequency
open scoped ContDiff

variable (U : BallSupply K) {Q : ℕ} {p : 𝓞 K}

theorem edge_log (hQ : 4 ≤ Q) (hp : p ∈ U.T Q) :
    Real.log ((Q:ℝ)^dK)/2 ≤ Real.log (Ideal.absNorm (Ideal.span {p}):ℝ) ∧
    Real.log (Ideal.absNorm (Ideal.span {p}):ℝ) ≤ 2*Real.log ((Q:ℝ)^dK) := by
  have hd : 0 < dK := Module.finrank_pos
  have hq : 4 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hX : 4 ≤ (Q:ℝ)^dK := hq.trans (le_self_pow₀ (by linarith) hd.ne')
  have ht : 0 < (Q:ℝ)^dK := by linarith
  have hl : Real.log 2 ≤ Real.log ((Q:ℝ)^dK)/2 := by
    have hw := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ (Q:ℝ)^dK by norm_num; exact hX)
    rw [Real.log_pow] at hw
    norm_num at hw
    rw [Real.log_pow]
    linarith
  obtain ⟨h₁,h₂⟩ := (U.bounds _ _ hp).2
  have h := Real.log_le_log (by positivity : 0 < (Q:ℝ)^dK/2)
    (show (Q:ℝ)^dK / 2 ≤ (Ideal.absNorm (Ideal.span {p}):ℝ) by linarith)
  have h' := Real.log_le_log (lt_of_lt_of_le (by positivity) h₁)
    (show (Ideal.absNorm (Ideal.span {p}):ℝ) ≤ 2*(Q:ℝ)^dK by linarith)
  rw [Real.log_div ht.ne' (by norm_num)] at h
  rw [Real.log_mul (by norm_num) ht.ne'] at h'
  constructor <;> linarith [Real.log_pos (by linarith : (1:ℝ) < (Q:ℝ)^dK)]

def edgeCap (d Q : ℕ) := 2 * Real.log ((Q:ℝ)^d)/(Q:ℝ)^d

theorem edge_caps (hQ : 4 ≤ Q) (hp : p ∈ U.T Q) :
    edgeAtom U Q p ∈ Set.Icc 0 (edgeCap dK Q) ∧
    edgeAtom U Q p ≤ Real.log (Ideal.absNorm (Ideal.span {p}):ℝ)/(Q:ℝ)^dK := by
  have hn : (1:ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hl := edge_log U hQ hp
  have h₀ := (half_pos (show 0 < Real.log ((Q:ℝ)^dK) by
    apply Real.log_pos
    exact one_lt_pow₀ (by exact_mod_cast (by omega : 1 < Q)) Module.finrank_pos.ne')).le.trans hl.1
  have hup : edgeAtom U Q p ≤ Real.log (Ideal.absNorm (Ideal.span {p}):ℝ)/(Q:ℝ)^dK :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right h₀ (windowBump_le_one _ _)) (by positivity)
  exact ⟨⟨div_nonneg (mul_nonneg h₀ (windowBump_nonneg _ _)) (by positivity),
    hup.trans (div_le_div_of_nonneg_right hl.2 (by positivity))⟩,hup⟩

end SarnakK.PrimeTransfer
