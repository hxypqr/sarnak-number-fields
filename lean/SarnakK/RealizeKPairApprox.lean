module

public import SarnakK.RealizeKPairScalar

/-!
# A horizontal approximation from a smooth and a rational path

Rounding a single scalar at the first point absorbs the constant
of integration. Hence no step bound at the origin is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev MvPolynomial NumberField Lifting OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D E r q d a b L B : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem onCube_of_parts {α ρ f : 𝓞 K → ℝ} (hf : ∀ t, f t = α t + ρ t)
    {A : ℝ} (ha : 0 ≤ A) (hα : Increments e L A α) (hl : 0 < L)
    {P : MvPolynomial (Fin dK) ℤ} (hP : P.totalDegree ≤ r)
    (he : ∀ t, (d:ℝ) * ρ t = eval₂Hom (Int.castRingHom ℝ) (rawTime e t) P)
    (hd : 0 < d) (hd' : d ≤ B) (hb : 1 + (d:ℝ) * (dK * A) ≤ B) :
    OnCube e L r B f := by
  let c := (d:ℝ) * α (firstPoint e)
  let z := ⌊c⌋
  have hz : |c - z| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    have ht := Int.lt_floor_add_one c
    linarith
  refine ⟨d,P + C z,hd,hd',(totalDegree_add _ _).trans (by
    rw [totalDegree_C,max_eq_left (Nat.zero_le _)]; exact hP),?_⟩
  intro t ht
  let u := firstPoint e + t
  have h₀ : (d:ℝ) * f u - eval₂Hom (Int.castRingHom ℝ) (rawTime e u) (P + C z) =
      (c - z) + d * (α u - α (firstPoint e)) := by
    rw [map_add,← he,hf]
    simp only [eval₂Hom_C,Int.coe_castRingHom,c]
    ring
  rw [h₀]
  refine (abs_add_le _ _).trans ((add_le_add hz ?_).trans hb)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hα.total hl ha ht) (Nat.cast_nonneg _)

def scalarPower (s a b : ℕ) := (1+b*s)+(1+(a+2+b))+1

theorem scalar_bounds (hD : 2 ≤ D) (hk : dK ≤ D) (hd : d ≤ D^(1+b*s)) :
    d ≤ D^scalarPower s a b ∧
      1 + (d:ℝ) * (dK * (D:ℝ)^(a+2+b)) ≤ (D^scalarPower s a b:ℕ) := by
  have h₁ : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have h₂ : (2:ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨hd.trans (Nat.pow_le_pow_right (by omega) (by unfold scalarPower; omega)),?_⟩
  rw [Nat.cast_pow,scalarPower,pow_succ' (D:ℝ) ((1+b*s)+(1+(a+2+b)))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [two_mul]
  apply add_le_add (one_le_pow₀ h₁)
  rw [pow_add (D:ℝ) (1+b*s),pow_add (D:ℝ) 1 (a+2+b),pow_one]
  exact mul_le_mul (by exact_mod_cast hd)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))
    (by positivity) (by positivity)

theorem scalar_approx (h : NilSize M s D) (w : HorizontalForm M s (D^a))
    (hu : unitFactor p.dim s ≤ D) (hd : (s+1)^p.dim ≤ D) (hD : 2 ≤ D)
    (hk : dK ≤ D) (hf : fixedDen dK (s*(s*s)) ≤ D) (hL : D^b ≤ L)
    {ε γ : 𝓞 K → M.G} (hε : CharSteps e M L (D^b) ε)
    (hg : γ ∈ M.law.paths e s) (hq : 0 < q) (hq' : q ≤ D^b)
    (hr : RationalPath M.law.coord q γ) {f : 𝓞 K → ℝ}
    (he : ∀ t, f t = w.value (ε t) + w.value (γ t)) :
    OnCube e L (s*(s*s)) (D^scalarPower s a b) f := by
  have h₀ : 0 < D := by omega
  have hα := hε.increments h w hu hd h₀ hL
  obtain ⟨P,hP,hP'⟩ := rational_character h w hg hr
  have hd' : fixedDen dK (s*(s*s)) * q^s ≤ D^(1+b*s) := by
    rw [pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hq' _)
  obtain ⟨h₁,h₂⟩ := scalar_bounds (a := a) (K := K) hD hk hd'
  exact onCube_of_parts he (by positivity) hα ((pow_pos h₀ b).trans_le hL)
    hP hP' (Nat.mul_pos (fixedDen_pos _ _) (pow_pos hq _)) h₁ h₂

end SarnakK.PrimeTransfer.MarkWave.NilPair
