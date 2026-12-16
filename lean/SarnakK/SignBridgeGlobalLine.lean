module

public import SarnakK.SignBridgeLineDensity
public import SarnakK.SignBridgeLineUpper
public import SarnakK.SignBridgeProbeBalance
public import SarnakK.SignBridgeProductRoom

/-!
# A short progression witness forces a fixed global uniformity norm
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {A : BallSupply K} {P : Finset (𝓞 K)}
    {k s i h R J C : ℕ} {D ε L H t η a ξ c : ℝ}
    {S : Set (𝓞 K → ℂ)} {b : ℕ}

theorem global_nonneg (e : Coordinates K) {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (f : 𝓞 K → ℂ) : 0 ≤ complexBoxUniformity (cube e N) l f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have := modRing_finite K (show 0<2*N by omega)
  let _ := Fintype.ofFinite (ModRing K (2*N))
  unfold complexBoxUniformity
  exact Real.rpow_nonneg (div_nonneg (complexCubeSum_nonneg
    (preservesDiff_cube e le_rfl) m f) (by positivity)) _

def demand (a L η t : ℝ) := 8 * a * (L / (Real.log (3/2)/2)) * η⁻¹ * t⁻¹

theorem demand_pos (ha : 0 < a) (hl : 0 < L) (hη : 0 < η) (ht : 0 < t) :
    0 < demand a L η t := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  unfold demand
  positivity

set_option maxHeartbeats 1400000 in
theorem global_of_lines [∀ p, Fintype (PrimeAlphabet P p)]
    [Fintype (ModRing K (period (2^i*h)))]
    (hs : 0 < s) (hk : 0 < k) (hi : 1 ≤ i) (hh : 0 < h) (hu : h ≤ (i+1)^19)
    (hr : 4*(s*k)*C ≤ R) (hR : 0 < R) (hj : 0 < J)
    (hi' : (2*(20*dK*(J^(2^s))+1))^2 ≤ i)
    (hh' : R*((J^(2^s)+1)*(J^(2^s)).factorial) ≤ h)
    (hL : 0 < L) (hD : 0 ≤ D) (hH : 0 ≤ H) (ht : 0 < t) (ha : 0 < a) (hη : 0 < η)
    (he : ε = (4*demand a L η t)⁻¹)
    (hcost : 4^s*D ≤ ε*k)
    (hmodel : H * amplification dK (2^s) * (1+((2^s:ℕ):ℝ)) ≤ ε*J)
    (hcell : A.Cell i ξ c P) (hbox : P ⊆ primeBox e C (2^i))
    (hweight : (∑ α ∈ primeBox e C (2^i), principalMangoldt α) ≤ D * ((2^i:ℕ):ℝ)^dK)
    (hest : Estimates e (primeBox e C (2^i)) (2*(R*2^i)) (2^i) (s*k) s ε H)
    (hline : ∀ j : ℕ, j*R ≤ 2*h → ∀ p : ↥P, ∀ f : 𝓞 K → ℂ,
      sliceAverage (cube e (2^i*h)) p.val s f ≤ L * lineTest e (2^i*h) j s hk f p.val)
    (hlocal : LocalProbe e S b P (2^i*h) s t η)
    {F : ↥(cube e (2^i*h)) → ℂ} (hF : unit F)
    (hstrong : t/8 < a * density (ratio K i) (strong (cubeClasses e P (2^i*h))
      (cutRows e S b P (2^i*h)) F (t/8))) :
    (J:ℝ)⁻¹ ≤ complexBoxUniformity (cube e (2^i*h)) (2^s) (extendWord F) := by
  have hN : 0 < 2^i*h := by positivity
  obtain ⟨j,hj₀,hj₁,hj₂,fin,hslice⟩ := choose_label e
    (show 0 < (2:ℕ)^s by positivity) hj hR hi' hh hu hh' _ (extendWord_unit hF)
  have hd := demand_pos ha hL hη ht
  have he' : 0 ≤ ε := he.symm ▸ (by positivity : 0 ≤ (4*demand a L η t)⁻¹)
  have hl := line_detection hi hcell hs hk hbox hL ha hη ht hlocal hF hstrong
    (fun p => hline j hj₂ p _)
  have h₁ : 2^i*h ≤ j*(R*2^i) := by
    rw [← mul_assoc,mul_comm (j*R)]
    exact Nat.mul_le_mul_left _ hj₁
  have h₂ : j*(R*2^i) ≤ 2*(2^i*h) := by
    rw [← mul_assoc,mul_comm (j*R),mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hj₂
  have hz (x : 𝓞 K) (hx : x ∉ cube e (2^i*h)) : extendWord F x = 0 :=
    dite_eq_right hx
  have hf (x : 𝓞 K) : ‖extendWord F x‖ ≤ 1 := by
    by_cases hx : x ∈ cube e (2^i*h)
    · exact extendWord_unit hF _ hx
    rw [hz _ hx,norm_zero]
    exact zero_le_one
  have hup := lineMean_upper (by positivity : 0<2^i) hN hj₀ (by positivity : 0<R*2^i)
    h₁ h₂ hk hf hz (pattern_room hr hj₂) hD he' hH hweight hest
  exact force_norm hd hH (amplification_pos _ _).le (global_nonneg e hN (by positivity) _)
    hj (by positivity) he hl hup ((div_le_iff₀ (by positivity)).mpr hcost) hslice hmodel

end SarnakK.PrimeTransfer.MarkWave.Short
