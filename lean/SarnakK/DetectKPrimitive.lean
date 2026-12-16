module

public import SarnakK.DetectKDifference
public import SarnakK.RaisingBridgeRealPath

/-!
# A discrete polynomial primitive along each basis direction

Summation by parts in rising factorials lowers the degree of the
unknown summand at each step. The identities hold at all integers,
so no extension from the positive orthant is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Malcev.Terms OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d n : ℕ} {f g : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)

def rising : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, x => rising k x * (x+k)

theorem rising_delta (k : ℕ) (x : ℝ) :
    rising (k+1) (x+1) - rising (k+1) x = (k+1:ℝ) * rising k (x+1) := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    change rising (k+1) (x+1) * (x+1+(↑(k+1):ℝ)) -
      rising (k+1) x * (x+(↑(k+1):ℝ)) = ((↑(k+1):ℝ)+1) * rising (k+1) (x+1)
    rw [Nat.cast_succ]
    have h := congrArg (fun y : ℝ => y*(x+(k+1:ℝ))) ih
    have ht : rising (k+1) (x+1) = rising k (x+1)*(x+1+k) := rfl
    linarith only [h,congrArg (fun y : ℝ => y*(k+1:ℝ)) ht]

theorem rising_spans (e : Coordinates K) (j : J) (k : ℕ) :
    (monomials e k).Spans (fun x => rising k (rawTime e x j)) := by
  induction k with
  | zero => exact monomial_constant e 0 1
  | succ k ih =>
    exact ih.times ((rawTime_spans e j).plus (monomial_constant e 1 k))

theorem minus_spans (hf : (monomials e d).Spans f) (hg : (monomials e d).Spans g) :
    (monomials e d).Spans (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.plus (hg.scalar (-1))

theorem raw_step (e : Coordinates K) (j : J) (x : 𝓞 K) :
    rawTime e (x+timeBasis e j) j = rawTime e x j + 1 := by
  change (e (x+timeBasis e j) j : ℝ) = (e x j : ℝ) + 1
  simp [timeBasis]

theorem weighted_primitive (j : J) (hf : (monomials e d).Spans f) (k : ℕ) :
    ∃ F, (monomials e (k+1+d)).Spans F ∧ ∀ x, F (x+timeBasis e j) - F x =
      rising k (rawTime e x j + 1) * f x := by
  induction d generalizing k f with
  | zero =>
    have h := DegreeDrop.first hf (timeBasis e j)
    have hs := ((rising_spans e j (k+1)).times hf).scalar ((k+1:ℝ)⁻¹)
    refine ⟨_,hs,fun x => ?_⟩
    rw [raw_step,sub_eq_zero.mp (h.vanish (by decide) x),← mul_sub,← sub_mul,
      rising_delta,mul_assoc,inv_mul_cancel_left₀ (by positivity)]
  | succ d ih =>
    have h := DegreeDrop.first hf (timeBasis e j)
    obtain ⟨G,hG,he⟩ := ih h.span (k+1)
    have hp := ((rising_spans e j (k+1)).times hf)
    have ht := (minus_spans hp (hG.raise (by omega))).scalar ((k+1:ℝ)⁻¹)
    refine ⟨_,ht,fun x => ?_⟩
    rw [raw_step,← mul_sub]
    apply mul_left_cancel₀ (by positivity : (k+1:ℝ) ≠ 0)
    rw [mul_inv_cancel_left₀ (by positivity)]
    have hh := congrArg (fun y : ℝ => y * f x) (rising_delta k (rawTime e x j))
    linarith only [hh,he x]

theorem primitive (j : J) (hf : (monomials e d).Spans f) :
    ∃ F, (monomials e (d+1)).Spans F ∧ ∀ x, F (x+timeBasis e j) - F x = f x := by
  obtain ⟨F,hF,he⟩ := weighted_primitive j hf 0
  exact ⟨F,hF.raise (by omega),fun x => by simpa only [rising,one_mul] using he x⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
