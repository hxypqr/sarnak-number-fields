module

public import SarnakK.MixedKFlatten
public import SarnakK.MixedKJet

/-!
# Choosing the scale for a central comparison after derivative descent
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}

open Flatten

def gaugePower (t i : ℕ) := 1+i + (t+i+i) + 1

def mixedPower (t l : ℕ) :=
  slopePower t l + (1+t) + gaugePower t (gaugePower t t) + (1+derivativePower t l+t)

def relationPower (r t l : ℕ) := mixedPower t l * (20+12*r) + 1

variable {t i l : ℕ} {X D S : ℝ} {L : SkewLaw r}

theorem gauge_price (hD : 2 ≤ D) (hs : Power D t L.scale) (hx : Power D i X) :
    Power D (gaugePower t i) (cost L X) := by
  have h : Power D 1 2 := ⟨by norm_num,by simpa⟩
  rw [cost,sq,← mul_assoc L.scale]
  exact (h.mul hx).add ((hs.mul hx).mul hx) hD

theorem mixed_price (hD : 2 ≤ D) (hs : L.scale ≤ D^t)
    (hd : (Fintype.card ι:ℝ) ≤ D) (hS : 0 ≤ S) (hS' : S ≤ D^t) (l : ℕ) :
    2*L.scale ≤ D^mixedPower t l ∧
    cost L (cost L (D^t)) ≤ D^mixedPower t l ∧
    (Fintype.card ι:ℝ)*(D^derivativePower t l * S) ≤ D^mixedPower t l := by
  have h : Power D 1 2 := ⟨by norm_num,by simpa⟩
  have h₀ : 0 < D := by linarith
  have h₁ : 1 ≤ D := by linarith
  have hw : Power D t L.scale := ⟨L.pos,hs⟩
  have hi : Power D 1 (Fintype.card ι:ℝ) := ⟨by positivity,by simpa⟩
  have ht : Power D t (D^t) := ⟨by positivity,le_rfl⟩
  have hj : Power D (derivativePower t l) (D^derivativePower t l) := ⟨by positivity,le_rfl⟩
  rw [← mul_assoc (Fintype.card ι:ℝ)]
  refine ⟨(h.mul hw).2.trans ?_,(gauge_price hD hw (gauge_price hD hw ht)).2.trans ?_,
    ((hi.mul hj).mul (show Power D t S from ⟨hS,hS'⟩)).2.trans ?_⟩ <;>
    apply pow_le_pow_right₀ h₁ <;> unfold mixedPower <;> omega

theorem mixed_bound {N : ℕ} (hD : 2 ≤ (N:ℝ)) :
    2*(threshold (N^mixedPower t l) r:ℝ) ≤ (N:ℝ)^relationPower r t l ∧
    (threshold (N^mixedPower t l) r:ℝ)+1 ≤ (N:ℝ)^relationPower r t l := by
  have he : (threshold (N^mixedPower t l) r:ℝ) = (N:ℝ)^(mixedPower t l * (20+12*r)) := by
    unfold threshold denominator
    push_cast
    rw [pow_mul (N:ℝ) (mixedPower t l),← pow_mul ((N:ℝ)^mixedPower t l) 12 r,← pow_add,← pow_add]
    congr 1
    omega
  rw [he,relationPower,pow_succ,mul_comm 2]
  have h : 1 ≤ (N:ℝ) := by linarith
  have hp := one_le_pow₀ h (n:=mixedPower t l * (20+12*r))
  exact ⟨mul_le_mul_of_nonneg_left hD (by positivity),by
    linarith [mul_le_mul_of_nonneg_left hD (zero_le_one.trans hp)]⟩

theorem Compared.subset {A I : Type} {F H : Finset ((A × I) × (A × I))}
    {W : Fin r → ι → ℝ} {g : A → (ι → ℝ) → (Fin r → ℝ) × ℝ}
    {Δ : ((A × I) × (A × I)) → ι → ℝ} (h : Compared F L W g Δ S) (hh : H ⊆ F) :
    Compared H L W g Δ S := fun e he => h e (hh he)

end SarnakK.MixedCentral
