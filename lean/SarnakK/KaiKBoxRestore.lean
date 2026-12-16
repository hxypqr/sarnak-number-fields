module

public import SarnakK.KaiKBoxEnlarge

/-!
# Uniform restoration of polynomial relations to the original variable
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

def restorePower (s b c : ℕ) := 1 + b + 2*s + (c+1)*s

set_option maxHeartbeats 1000000 in
/-- A translated-cube relation gives one integral polynomial on the
entire comparison ball. The exponent is independent of the coefficients,
the center, the ambient scale and the choice of edge. -/
theorem restore_cube (e : Coordinates K) (s b c : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ {P : MvPolynomial J ℝ} {m a : G} {l d N : ℕ}
      {Q : MvPolynomial J ℤ}, P.totalDegree ≤ s → D ≤ l → 0 < d → d ≤ D^2 →
      0 < N → N ≤ D^b → Q.totalDegree ≤ s →
      (∀ t ∈ cube e l, |(N:ℝ)*eval (rawTime e (m+d*t)) P -
        eval₂Hom (Int.castRingHom ℝ) (rawTime e (a+t)) Q| ≤ ((D^b:ℕ):ℝ)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ D^restorePower s b c ∧
        ∃ R : MvPolynomial J ℤ, R.totalDegree ≤ s ∧ ∀ y : V,
          ‖y-rawTime e m‖ ≤ (D:ℝ)^(c+1)*l →
          |(q:ℝ)*eval y P - eval₂Hom (Int.castRingHom ℝ) y R| ≤ (D:ℝ)^restorePower s b c := by
  obtain ⟨A,hA,hgrow⟩ := cube_enlarge e s
  filter_upwards [eventually_ge_atTop (s+1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with D hD hA'
  intro P m a l d N Q hP hl hd hd' hN hN' hQ h
  have hD₀ : 0 < D := by omega
  have hD₁ : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hD₀
  have hD₂ : A ≤ D := hA'
  obtain ⟨R,hR,he⟩ := clear_cube e a m d s Q hQ
  let q := N*d^s
  have hq : q ≤ D^restorePower s b c := by
    calc
      q ≤ D^b*(D^2)^s := Nat.mul_le_mul hN' (Nat.pow_le_pow_left hd' _)
      _ = D^(b+2*s) := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right hD₀ (by unfold restorePower; omega)
  refine ⟨q, by unfold q; positivity, hq, R,hR,?_⟩
  let F := C (q:ℝ) * P - MvPolynomial.map (Int.castRingHom ℝ) R
  have hf : F.totalDegree ≤ s := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_C, zero_add]
      exact hP
    · exact Finset.sup_le fun _ hm =>
        (le_totalDegree (support_map_subset (Int.castRingHom ℝ) R hm)).trans hR
  have hf' (x : V) : eval x F = (q:ℝ)*eval x P - eval₂Hom (Int.castRingHom ℝ) x R := by
    rw [show F = C (q:ℝ) * P - MvPolynomial.map (Int.castRingHom ℝ) R from rfl,
      map_sub,map_mul,eval_C,eval_map]
    rfl
  have hb (t) (ht : t ∈ cube e l) :
      |eval (rawTime e (m+d*t)) F| ≤ (d:ℝ)^s * D^b := by
    rw [hf', he, show (q:ℝ) = (d:ℝ)^s*N by simp [q,mul_comm], mul_assoc, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^s)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_pow] using h t ht) (by positivity)
  intro y hy
  rw [← hf']
  refine (hgrow hf (hD.trans hl) hd (by positivity) (one_le_pow₀ hD₁) hb y hy).trans ?_
  calc
    _ ≤ (D:ℝ) * (((D:ℝ)^2)^s * D^b) * ((D:ℝ)^(c+1))^s := by
      gcongr
      exact_mod_cast hd'
    _ = _ := by
      unfold restorePower
      rw [pow_add,pow_add,pow_add,pow_one,pow_mul,pow_mul]
      ring

end SarnakK.PrimeTransfer.MarkGraph
