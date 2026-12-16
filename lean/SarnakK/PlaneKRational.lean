module

public import SarnakK.PlaneKLogarithmic
public import SarnakK.RaisingBridgeResidueSplit
public import SarnakK.RaisingBridgeBestPiece

/-!
# Absorbing the rational part of an additive phase into the window period
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open ColourMatrix Horizontal OrdinaryLaw

variable {e : Coordinates K} {m D : ℕ}

def rationalWave (e : Coordinates K) (p : MvPolynomial J ℤ) (m : ℕ) (n : 𝓞 K) : ℂ :=
  Circle.exp (2 * Real.pi * ((MvPolynomial.eval (e n) p:ℝ) / m))

theorem rationalWave_key (e : Coordinates K) (p : MvPolynomial J ℤ) (hm : 0 < m)
    (n : 𝓞 K) :
    rationalWave e p m n =
      (Circle.exp (2 * Real.pi * ((polyResidue e p hm n).val / (m:ℝ))):ℂ) := by
  obtain ⟨z,hz⟩ := polyResidue_integral e p hm n rfl
  rw [shifted_eval,show MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (rawTime e n) p =
    (MvPolynomial.eval (e n) p:ℝ) from cast_eval p (e n),sub_div] at hz
  rw [rationalWave,sub_eq_iff_eq_add.mp hz,mul_add,Circle.exp_add,Circle.exp_two_pi_mul_int,
    one_mul]

theorem rationalWave_piece (e : Coordinates K) (p : MvPolynomial J ℤ) (hm : 0 < m)
    {ψ : 𝓞 K → ℂ} (hp : PiecePeriod D ψ) :
    PiecePeriod (D*m) (fun n => ψ n * rationalWave e p m n) := by
  obtain ⟨hu,t,ht,ht',he⟩ := hp
  refine ⟨?_,t*m,by positivity,Nat.mul_le_mul_right _ ht',?_⟩
  · intro n
    dsimp only
    rw [norm_mul,rationalWave,Circle.norm_coe,mul_one]
    exact hu _
  intro x y hxy
  dsimp only
  rw [he x y (label_dvd (dvd_mul_right t m) hxy),rationalWave_key e p hm,
    rationalWave_key e p hm,polyResidue_period e p hm x y (label_dvd (dvd_mul_left m t) hxy)]

def PhaseApprox (e : Coordinates K) (z : 𝓞 K) (I : Set (𝓞 K)) (g : 𝓞 K → ℂ)
    (H : ℝ) (E : ℕ) (W : J → ℝ) : Prop :=
  ∃ (m : ℕ) (p : MvPolynomial J ℤ) (b : ℂ) (a : 𝓞 K → ℝ), 0 < m ∧ m ≤ E ∧ ‖b‖ ≤ 1 ∧
    (∀ n ∈ I, ∀ y ∈ I, |a y - a n| ≤ (E:ℝ)/H * ‖arch K y - arch K n‖) ∧
    ∀ n ∈ I, g n = b * rationalWave e p m n * localWave W z n * (Circle.exp (a n):ℂ)

theorem PhaseApprox.split {z : 𝓞 K} {I : Set (𝓞 K)} {g ψ : 𝓞 K → ℂ}
    {H : ℝ} {E : ℕ} {W : J → ℝ} (h : PhaseApprox e z I g H E W)
    (hp : PiecePeriod D ψ) :
    ∃ (φ r : 𝓞 K → ℂ), PiecePeriod (D*E) φ ∧
      (∀ n ∈ I, ‖r n‖ ≤ 1) ∧
      (∀ n ∈ I, ∀ y ∈ I, ‖r y - r n‖ ≤ (E:ℝ)/H * ‖arch K y - arch K n‖) ∧
      ∀ n ∈ I, ψ n * g n = φ n * (localWave W z n * r n) := by
  obtain ⟨m,p,b,a,hm,hE,hb,ha,he⟩ := h
  obtain ⟨hu,d,hd,hd',hh⟩ := rationalWave_piece e p hm hp
  refine ⟨fun n => ψ n * rationalWave e p m n,fun n => b * (Circle.exp (a n):ℂ),
    ⟨hu,d,hd,hd'.trans (Nat.mul_le_mul_left D hE),hh⟩,?_,?_,?_⟩
  · intro n _
    simpa only [norm_mul,Circle.norm_coe,mul_one] using hb
  · intro n hn y hy
    dsimp only
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans
      ((exp_dist _ _).trans (ha n hn y hy))
  intro n hn
  dsimp only
  rw [he n hn]
  ring

end SarnakK.PrimeTransfer.ArchPeriod
