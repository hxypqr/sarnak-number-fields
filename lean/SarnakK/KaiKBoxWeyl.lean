module

public import SarnakK.KaiKBoxRestore
public import SarnakK.PlaneKWeyl

/-!
# Weyl approximation on an affine cube in the original coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

/-- Choose a side large enough for the inverse theorem, small enough for
the edge extraction, and comparable with the natural scale up to D¹¹. -/
theorem cube_side {r : ℝ} {b D : ℕ} (hD : 2 ≤ D) (hr : (D:ℝ)^(b+10) ≤ r) :
    ∃ l : ℕ, D^b ≤ l ∧ (l:ℝ)*D^10 ≤ r ∧ r ≤ (D:ℝ)^11*l := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hd₀ : 0 < D := by omega
  let l := ⌊r/(D:ℝ)^10⌋₊
  rw [pow_add] at hr
  have h₀ := (le_div_iff₀ (show 0 < (D:ℝ)^10 by positivity)).mpr hr
  have h₁ : D^b ≤ l := Nat.le_floor (by simpa only [Nat.cast_pow] using h₀)
  have h₂ : 0 ≤ r/(D:ℝ)^10 := (by positivity : 0 ≤ (D:ℝ)^b).trans h₀
  have hl : (1:ℝ) ≤ l := Nat.one_le_cast.mpr (lt_of_lt_of_le (by positivity) h₁)
  refine ⟨l,h₁,(le_div_iff₀ (by positivity)).mp (Nat.floor_le h₂),?_⟩
  rw [show (D:ℝ)^11*l = ((D:ℝ)*l)*D^10 by ring, ← div_le_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le.trans (show (l:ℝ)+1 ≤ D*l by nlinarith)

theorem cube_rescale_eval (e : Coordinates K) (m t : G) (d : ℕ) (P : MvPolynomial J ℝ) :
    eval (rawTime e t) (rescale (rawTime e m) (d:ℝ) P) = eval (rawTime e (m+d*t)) P := by
  rw [rescale_eval, map_add, ← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]

theorem CubeWeyl.restore (e : Coordinates K) {s : ℕ} (hw : CubeWeyl e s) (c : ℕ) :
    ∃ u p : ℕ, 0 < u ∧ ∀ᶠ D : ℕ in atTop, ∀ {P : MvPolynomial J ℝ} {m : G} {l d : ℕ},
      P.totalDegree ≤ s → D^u ≤ l → 0 < d → d ≤ D^2 →
      ((D^10:ℕ):ℝ)⁻¹ < ‖𝔼 t : ↥(cube e l), (Circle.exp
        (2*Real.pi*eval (rawTime e (m+d*t.val)) P):ℂ)‖ →
      ∃ q : ℕ, 0 < q ∧ q ≤ D^p ∧ ∃ R : MvPolynomial J ℤ, R.totalDegree ≤ s ∧ ∀ y : V,
        ‖y-rawTime e m‖ ≤ (D:ℝ)^(c+1)*l →
        |(q:ℝ)*eval y P - eval₂Hom (Int.castRingHom ℝ) y R| ≤ (D:ℝ)^p := by
  obtain ⟨b,hb⟩ := hw
  refine ⟨b+1,restorePower s b c,by omega,?_⟩
  filter_upwards [hb, restore_cube e s b c, eventually_gt_atTop 0] with D hD hrestore hD₀
  intro P m l d hP hl hd hd' h
  have hl' : D^b ≤ l := (Nat.pow_le_pow_right hD₀ (Nat.le_succ b)).trans hl
  have hl₀ : D ≤ l := (Nat.le_self_pow (by omega : b+1 ≠ 0) _).trans hl
  rw [show (fun t : ↥(cube e l) => (Circle.exp
        (2*Real.pi*eval (rawTime e (m+d*t.val)) P):ℂ)) =
      (fun t : ↥(cube e l) => (Circle.exp
        (2*Real.pi*eval (rawTime e t.val) (rescale (rawTime e m) (d:ℝ) P)):ℂ)) by
          simp only [cube_rescale_eval]] at h
  obtain ⟨N,Q,hN,hN',hQ,hq⟩ := hD hl' ((rescale_degree _ _ _).trans hP) h
  refine hrestore (a := 0) hP hl₀ hd hd' hN hN' hQ ?_
  intro t ht
  rw [zero_add, ← cube_rescale_eval]
  exact hq _ (cube_raw e ht)

end SarnakK.PrimeTransfer.MarkGraph
