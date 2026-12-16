module

public import SarnakK.SignBridgeFlatMain

/-!
# Explicit power bounds for all losses in the derivative descent
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {D C L m K S M x y ρ : ℝ} {i j k s t d : ℕ}

def densityPower (t : ℕ) : ℕ → ℕ
  | 0 => t
  | n+1 => densityPower (2*t+1) n

theorem density_power (hd : 1 ≤ D) (hc : 0 < C) (hl : 0 < L) (hm : 0 < m)
    (hb : 8*C*(m*L)^2 ≤ D) (hr : (D^t)⁻¹ ≤ ρ) (d : ℕ) :
    (D^densityPower t d)⁻¹ ≤ density C L m ρ d := by
  have hp : 0 < D := by linarith
  induction d generalizing t ρ with
  | zero => exact hr
  | succ n ih =>
    apply ih (t:=2*t+1)
    apply le_min
    · exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ hd (by omega : t ≤ 2*t+1))).trans hr
    · calc
        _ = ((D^t)⁻¹)^2 / D := by rw [pow_succ,mul_comm 2 t,pow_mul]; field_simp
        _ ≤ _ := by gcongr

def Power (D : ℝ) (i : ℕ) (x : ℝ) := 0 ≤ x ∧ x ≤ D^i

theorem Power.mul (a : Power D i x) (b : Power D j y) : Power D (i+j) (x*y) := by
  rw [Power,pow_add]
  exact ⟨mul_nonneg a.1 b.1, mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩

theorem Power.add (a : Power D i x) (b : Power D j y) (hd : 2 ≤ D) :
    Power D (i+j+1) (x+y) := by
  have h : 1 ≤ D := by linarith
  refine ⟨add_nonneg a.1 b.1,?_⟩
  have hx := a.2.trans (pow_le_pow_right₀ h (Nat.le_add_right i j))
  have hy := b.2.trans (pow_le_pow_right₀ h (Nat.le_add_left j i))
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ D^(i+j))]

def widthPower (k t : ℕ) := k+(1+k+t)+1
def stepPower (k s t : ℕ) :=
  1+widthPower k t + (s+widthPower k (1+widthPower k t)) + 1

def costPower (k s t : ℕ) : ℕ → ℕ
  | 0 => t+(1+widthPower k t)+1
  | n+1 => t+costPower k s (stepPower k s t) n+1

theorem width_power (ι : Type) [Fintype ι] (hd : 2 ≤ D)
    (hi : (Fintype.card ι:ℝ) ≤ D) (hk : Power D k K) (hm : Power D t M) :
    Power D (widthPower k t) (width ι K M) := by
  have h : Power D 1 (Fintype.card ι:ℝ) := ⟨by positivity,by simpa using hi⟩
  exact hk.add ((h.mul hk).mul hm) hd

theorem cost_power (ι : Type) [Fintype ι] (hd : 3 ≤ D)
    (hi : (Fintype.card ι:ℝ) ≤ D) (hk : Power D k K) (hs : Power D s S)
    (hm : Power D t M) (d : ℕ) :
    Power D (costPower k s t d) (cost ι K S M d) := by
  have hd' : 2 ≤ D := by linarith
  have h : Power D 1 3 := ⟨by norm_num,by simpa using hd⟩
  induction d generalizing t M with
  | zero => exact hm.add (h.mul (width_power ι hd' hi hk hm)) hd'
  | succ n ih =>
    have hx := h.mul (width_power ι hd' hi hk hm)
    have hy : Power D (stepPower k s t) (nextBound ι K S M) :=
      hx.add (hs.mul (width_power ι hd' hi hk hx)) hd'
    exact hm.add (ih hy) hd'

end SarnakK.Flatten
