module

public import SarnakK.KaiKCoordinates

/-!
# The fixed-lattice, fixed-dimension input in Theorem 12.1 of Kai
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K E I J : Type} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Fintype I]
local notation "dK" => Module.finrank ℚ K

namespace Kai

variable {d t : ℕ}

/-- For an integral element the simultaneous prime-ideal test is
equivalent to being a unit modulo the rational prime, even at ramification. -/
theorem test_primes (p : ℕ) (x : 𝓞 K) :
    IsUnit (reduceMod K p x) ↔
      ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → x ∉ P := by
  constructor
  · intro hx P hP hp hx'
    have h : Ideal.span {(p : 𝓞 K)} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    have hu := hx.map (Ideal.Quotient.factor h)
    rw [reduceMod,Ideal.Quotient.factor_mk] at hu
    let _ : Nontrivial (𝓞 K ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    exact hu.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr hx')
  intro h
  by_contra hx
  obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal (Ideal.span {reduceMod K p x})
    (mt Ideal.span_singleton_eq_top.mp hx)
  let _ := hP.isPrime
  refine h (Ideal.comap (reduceMod K p) P) (Ideal.IsPrime.comap _) ?_
    (Ideal.mem_comap.mpr (hle (Ideal.subset_span (Set.mem_singleton _))))
  rw [Ideal.mem_comap,reduceMod,Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))]
  exact Ideal.zero_mem _

/-- The prime-ideal local factor of (12.1), specialized to the unit ideal.
We set composite and nonprime indices to one for the product over ℕ. -/
def beta (b : Fin t → 𝓞 K) (L : Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((p:ℝ)^dK / (Nat.card (ModRing K p)ˣ:ℝ)) ^ t *
      𝔼 z : Fin d → ZMod p,
        if ∀ j, ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P →
            b j + L j (lift z) ∉ P then (1:ℝ) else 0
  else 1

theorem beta_eq (b : Fin t → 𝓞 K) (L : Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K) :
    beta b L = factor b L := by
  funext p
  simp only [beta,factor,test_primes]

/-- A simultaneous prime count in exactly d integer coordinates for
exactly t affine-linear maps. The error is expressed before normalization. -/
def Estimate (e : Coordinates K) (d t A N : ℕ) (C : ℝ) : Prop :=
  ∀ (b : Fin t → 𝓞 K) (L : Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K),
    (∀ j, (∀ k, |(e (b j) k:ℝ)| / N ≤ Real.log N ^ A) ∧
      ∀ i : Fin d, ∀ k, |(e (L j (Pi.single i 1)) k:ℝ)| ≤ Real.log N ^ A) →
    (∀ j k, j ≠ k →
      Finite (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k))))) →
    ∀ Ω : Set (Fin d → ℝ), Convex ℝ Ω → MeasurableSet Ω →
    (∀ y ∈ Ω, ∀ i, |y i| ≤ N) →
    ∀ D : Finset (Fin d → ℤ), (∀ x, x ∈ D ↔ (fun i => (x i:ℝ)) ∈ Ω) →
      |(∑ x ∈ D, ∏ j, principalMangoldt (b j + L j x)) -
        volume.real Ω * ((dedekindZeta_residue K)⁻¹ ^ t * (∏' p, beta b L p))| ≤
        C * (N:ℝ)^d / Real.log N ^ A

/-- External statement used here. W. Kai, *Linear patterns of prime
elements in number fields*, arXiv:2306.16983, Theorem 12.1 and Remark
12.2, for the single ideal 𝓞 K, a fixed basis, and integral exponents.
Both the threshold and the error constant may depend on d, t, K, A and e.
All forms and regions are quantified after choosing N. -/
def Simultaneous (e : Coordinates K) : Prop :=
  ∀ d t A : ℕ, 2 ≤ d → 2 ≤ t → 2 ≤ A →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Estimate e d t A N C

/-- One extra logarithmic power absorbs the implicit constant at each
fixed pair of dimensions without restricting the allowed coefficients. -/
theorem Simultaneous.unit {e : Coordinates K} (h : Simultaneous e)
    {A : ℕ} (hd : 2 ≤ d) (ht : 2 ≤ t) (hA : 2 ≤ A) :
    ∀ᶠ N : ℕ in atTop, Estimate e d t A N 1 := by
  obtain ⟨C,_,h'⟩ := h d t (A+1) hd ht (by omega)
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h',hl.eventually (eventually_ge_atTop C),
    hl.eventually (eventually_ge_atTop 1)] with N hN hC hlog
  intro b L hH hL Ω hc hm hb D hD
  have he := pow_le_pow_right₀ hlog (Nat.le_succ A)
  refine (hN b L (fun j => ⟨fun k => ((hH j).1 k).trans he,
    fun i k => ((hH j).2 i k).trans he⟩) hL Ω hc hm hb D hD).trans ?_
  have hp := zero_lt_one.trans_le hlog
  calc
    _ ≤ Real.log N * (N:ℝ)^d / Real.log N ^ (A+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
        (by positivity)
    _ = _ := by rw [one_mul,pow_succ']; field_simp

/-- The same error bound and onset now work simultaneously for the
finitely many dimensions and numbers of forms used at a fixed order. -/
theorem Simultaneous.uniform {e : Coordinates K} (h : Simultaneous e)
    {A : ℕ} (hA : 2 ≤ A) (m n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ Set.Icc 2 m, ∀ t ∈ Set.Icc 2 n, Estimate e d t A N 1 := by
  refine (eventually_all_finite (Set.finite_Icc 2 m)).mpr fun d hd => ?_
  exact (eventually_all_finite (Set.finite_Icc 2 n)).mpr fun t ht => h.unit hd.1 ht.1 hA

end Kai
end SarnakK.PrimeClasses
