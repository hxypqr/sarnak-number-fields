module

public import SarnakK.MixedKCoordinate
public import SarnakK.RowSignModel

/-!
# High central derivatives furnished by a lifted two-step model
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open Flatten Filter MvPolynomial SimLift OrdinaryLaw
open scoped ContDiff

variable {r s k : ℕ} {H L T X : ℝ} {Z S : Finset (𝓞 K)} {e : Coordinates K}
    {A : Stage e r} {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

def chartModel (A : Stage e r) (S : Finset (𝓞 K)) (T : ℝ) (x : ↥Z) (u : J → ℝ) :=
  if x.val ∈ S then A.g x.val (chartTime e x.val T u) else 0

theorem chartModel_eq {x : ↥Z} (hx : x.val ∈ S) (u : J → ℝ) :
    chartModel A S T x u = A.g x.val (chartTime e x.val T u) := ite_eq_left hx

theorem chartModel_smooth (hm : Model A S z H) (T : ℝ) (x : ↥Z) :
    ContDiff ℝ ∞ (chartModel A S T x) := by
  by_cases hx : x.val ∈ S
  · have hh (j : Fin r) : ContDiff ℝ ∞ (fun u => (chartModel A S T x u).1 j) := by
      obtain ⟨P,_,_,hp⟩ := hm.horizontal x.val hx j
      simp only [chartModel_eq hx,hp]
      exact smooth_eval P (chartTime_smooth e x.val T)
    have hz : ContDiff ℝ ∞ (fun u => (chartModel A S T x u).2) := by
      simp only [chartModel_eq hx,(hm.central _ hx).2]
      exact smooth_eval _ (chartTime_smooth e x.val T)
    exact (contDiff_pi.mpr hh).prodMk hz
  change ContDiff ℝ ∞ (fun u => chartModel A S T x u)
  simp only [chartModel,hx,ite_false]
  exact contDiff_const

set_option maxHeartbeats 1400000 in
theorem mixed_vertex (e : Coordinates K) (L : ℝ) (s k r : ℕ) :
    let l := mixedOrder k s
    ∀ᶠ X : ℝ in atTop, ∀ {T : ℝ}, 1 ≤ T → X ≤ T^2 →
    ∀ {Z S : Finset (𝓞 K)} {A : Stage e r} {z : 𝓞 K → MvPolynomial J ℝ} {H : ℝ}
      {x : ↥Z}, A.d = s → H ≤ X^k → Model A S z H →
      x.val ∈ S → x.val ∈ annulus K L X →
      (∀ a, a ≠ 0 → |(z x.val).coeff a| ≤ X^k) →
    ∀ W : Fin r → J → ℝ,
      Level (hessianJet (corrected A.law W (chartModel A S T x))) (l+1) T
        (jetSize A.law W (l+2) (X^k)⁻¹) := by
  intro l
  filter_upwards [mixed_coordinate e L s k] with X h
  intro T ht hX Z S A z H x hs hH hm hx ha hz W
  have hb := h ht hX _ ha
  have hh (j : Fin r) :
      let f := fun u => (chartModel A S T x u).1 j
      (∀ β u, ‖u‖ ≤ T → |ordered f (l+2) β u| ≤ (X^k)⁻¹) ∧
      (∀ γ u, ‖u‖ ≤ T → T*|ordered f (l+3) γ u| ≤ (X^k)⁻¹) := by
    obtain ⟨P,hd,hp,he⟩ := hm.horizontal x.val hx j
    simp only [chartModel_eq hx,he]
    exact hb P (hd.trans hs.le) (fun a _ => (hp a).trans hH)
  apply hessian_corrected (chartModel_smooth hm _ _) _ (fun j => (hh j).1) (fun j => (hh j).2)
  obtain ⟨hd,he⟩ := hm.central x.val hx
  simp only [chartModel_eq hx,he]
  intro γ u hu
  exact (le_mul_of_one_le_left (abs_nonneg _) ht).trans ((hb _ (hd.trans hs.le) hz).2 γ u hu)

theorem mixed_vertex_size {D : ℝ} {p n : ℕ} {W : Fin r → J → ℝ} {law : SkewLaw r}
    (hD : 1 ≤ D) (hc : 1 + (r:ℝ)*(((n:ℝ)+2)*dK) ≤ D)
    (hX : 1 ≤ X) (hs : law.scale ≤ D^p) (hW : ‖W‖ ≤ X^k) :
    jetSize law W n (X^k)⁻¹ ≤ D^(p+1) := by
  have hx := one_le_pow₀ hX (n:=k)
  have h₀ : 0 < X^k := zero_lt_one.trans_le hx
  have hd := one_le_pow₀ hD (n:=p)
  have h₁ := (inv_le_one_of_one_le₀ hx).trans hd
  have h₂ : size law W * (X^k)⁻¹ ≤ D^p*dK := by
    rw [size,Fintype.card_fin,mul_assoc,mul_assoc]
    refine mul_le_mul hs ?_ (by positivity) (zero_le_one.trans hd)
    rw [← div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one h₀).mpr hW)
  unfold jetSize
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    h₂ (by positivity : 0 ≤ (n:ℝ)+2)) (by positivity : 0 ≤ (r:ℝ)))).trans ?_
  rw [pow_succ]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hd))

end SarnakK.PrimeTransfer.ArchPeriod
