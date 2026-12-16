module

public import SarnakK.SignBridgeSigned

/-!
# Inserting a uniform row in the harmonic space

A row address is an injection. Multiplication by the local norm,
divided by the total number of addresses, converts the harmonic
pairing back to an unweighted average on the retained addresses.
The zero address contributes nothing in either convention.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField BigOperators

variable {K I : Type} [Field K] [NumberField K] [Fintype I]
variable (χ : I ↪ 𝓞 K) (V : Finset (𝓞 K)) (f : I → ℝ)

def initial (n : 𝓞 K) : ℂ :=
  if n ∈ V then
    ∑ i : I, if χ i = n then
      ((OrdinaryLaw.mass n * f i / Fintype.card I : ℝ) : ℂ) else 0
  else 0

theorem initial_address (i : I) :
    initial χ V f (χ i) =
      if χ i ∈ V then ((OrdinaryLaw.mass (χ i) * f i / Fintype.card I : ℝ) : ℂ) else 0 := by
  simp [initial,χ.injective.eq_iff]

theorem initial_inWindow : InWindow V (initial χ V f) := by
  constructor
  · intro n
    rw [initial]
    split
    · rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by split <;> simp
    · rfl
  · simp [initial,OrdinaryLaw.mass]
  · intro n hn
    simp [initial,hn]

theorem initial_image (n : 𝓞 K) (hn : n ∉ Finset.univ.image χ) : initial χ V f n = 0 := by
  have he (i : I) : χ i ≠ n := fun hi => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
  simp [initial,he]

variable {Ω : Finset (𝓞 K)}

omit [NumberField K] in
theorem InWindow.enlarge {V : Finset (𝓞 K)} {A : 𝓞 K → ℂ}
    (h : InWindow V A) (hv : V ⊆ Ω) : InWindow Ω A :=
  ⟨h.real,h.zero,fun n hn => h.outside n (mt (@hv n) hn)⟩

theorem pairing_initial (T : Finset (𝓞 K)) (hv : V ⊆ Ω) :
    (pairing Ω (top T) (initial χ V f)).re =
      𝔼 i : I, if χ i ∈ V then markAt T (χ i) * (weight .liouville (χ i) * f i) else 0 := by
  rw [pairing_eq _ ((initial_inWindow χ V f).enlarge hv).outside (initial_image χ V f)]
  unfold pairing PrimeTransfer.harmonic
  rw [Finset.sum_image χ.injective.injOn,Complex.re_sum,Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [initial_address]
  by_cases h : χ i ∈ V
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases hz : χ i = 0
    · simp [hz]
    have hp := (OrdinaryLaw.mass_pos hz).ne'
    have hc : normN (χ i) = (OrdinaryLaw.mass (χ i) : ℂ) := by
      simp only [normN,OrdinaryLaw.mass,Complex.ofReal_natCast]
    simp only [Harmonic.top]
    rw [hc,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
    rw [← mul_div_assoc,div_right_comm]
    congr 1
    field_simp
  · simp [h]

theorem energy_initial [Nonempty I] {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, |f i| ≤ 1) (hs : ∀ i, χ i ∈ V →
      OrdinaryLaw.mass (χ i) ≤ M * Fintype.card I) : testEnergy (initial χ V f) ≤ M := by
  unfold testEnergy
  rw [tsum_eq_sum (s := Finset.univ.image χ) (fun n hn => by simp [initial_image χ V f n hn]),
    Finset.sum_image χ.injective.injOn]
  have hN : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ _i : I, M / Fintype.card I := by
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖initial χ V f (χ i)‖^2 / OrdinaryLaw.mass (χ i) ≤ _
      rw [initial_address]
      by_cases h : χ i ∈ V
      · rw [ite_eq_left h,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow]
        by_cases hz : χ i = 0
        · simp [hz,OrdinaryLaw.mass]
          positivity
        have hp := OrdinaryLaw.mass_pos hz
        have hf : (f i)^2 ≤ 1 := by simpa using sq_le_sq.mpr ((hb i).trans_eq abs_one.symm)
        calc
          _ = (OrdinaryLaw.mass (χ i) * (f i)^2 / Fintype.card I) / Fintype.card I := by
            field_simp
          _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hN).mpr
            ((mul_le_of_le_one_right hp.le hf).trans (hs i h))) hN.le
      · rw [ite_eq_right h,norm_zero,zero_pow (by decide),zero_div]
        exact div_nonneg hM hN.le
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hN.ne']

end SarnakK.WeightedDescent.Harmonic
