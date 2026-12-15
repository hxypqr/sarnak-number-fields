module

public import SarnakK.BoxPositive
public import SarnakK.EulerTail

/-!
# Prime models on boxes at fixed cutoff

The input is the mixed moment formula after summing over the residue
classes at a fixed cutoff. Each vertex is assigned either the principal
von Mangoldt weight or the model. Expansion gives an exact alternating
sum, including cubes with coincident vertices. The Euler tails tend to
one, so the common term cancels.

The side length tends to infinity first. The conclusion does not require
a quantitative error term uniform in the cutoff.
-/

@[expose] public section
noncomputable section
namespace SarnakK

open Filter Topology LocalFactor
open scoped Classical NumberField BigOperators

section Expansion
variable {G : Type} [AddCommGroup G]

/-- The vertices in S carry f. The other vertices carry g. -/
def mixedCubeMoment (B : Finset G) (m : ℕ) (f g : G → ℝ)
    (S : Finset (Finset (Fin m))) : ℝ :=
  (∑ p ∈ cubesIn B m, (∏ v ∈ S, f (cubeVertex B m p v)) *
      ∏ v ∈ Sᶜ, g (cubeVertex B m p v)) / ((cubesIn B m).card : ℝ)

/-- Exact expansion with T the set of model vertices. -/
theorem boxUniformity_sub_pow (B : Finset G) {m : ℕ} (hm : 0 < m) (f g : G → ℝ) :
    boxUniformity B m (fun x => f x - g x) ^ (2 ^ m : ℕ) =
      ∑ T : Finset (Finset (Fin m)), (-1 : ℝ) ^ T.card * mixedCubeMoment B m f g Tᶜ := by
  rw [boxUniformity_pow B hm]
  simp only [Finset.prod_sub, Finset.powerset_univ, ← Finset.compl_eq_univ_sdiff]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [mixedCubeMoment, compl_compl, ← mul_div_assoc, Finset.mul_sum]
  simp only [mul_assoc]

private theorem alternating_cube_sum (m : ℕ) (L : ℝ) :
    (∑ T : Finset (Finset (Fin m)), (-1 : ℝ) ^ T.card * L) = 0 := by
  have h : (∑ T : Finset (Finset (Fin m)), (-1 : ℝ) ^ T.card) = 0 := by
    simpa using (Finset.prod_sub (fun _ : Finset (Fin m) => (1 : ℝ))
      (fun _ => 1) Finset.univ).symm
  rw [← Finset.sum_mul, h, zero_mul]

/-- A finite bound for a moving cutoff. A common approximation with
error E costs at most one copy of E for each subset of the vertices. -/
theorem boxUniformity_sub_pow_le (B : Finset G) {m : ℕ} (hm : 0 < m)
    (f g : G → ℝ) {L E : ℝ}
    (h : ∀ S : Finset (Finset (Fin m)), |mixedCubeMoment B m f g S - L| ≤ E) :
    boxUniformity B m (fun x => f x - g x) ^ (2 ^ m : ℕ) ≤
      ((2 ^ (2 ^ m : ℕ) : ℕ) : ℝ) * E := by
  rw [boxUniformity_sub_pow B hm]
  calc
    _ = ∑ T : Finset (Finset (Fin m)),
        ((-1 : ℝ) ^ T.card * mixedCubeMoment B m f g Tᶜ - (-1 : ℝ) ^ T.card * L) := by
      rw [Finset.sum_sub_distrib, alternating_cube_sum, sub_zero]
    _ ≤ ∑ _T : Finset (Finset (Fin m)), E := by
      refine Finset.sum_le_sum fun T _ => ?_
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h Tᶜ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_finset,
        Fintype.card_finset, Fintype.card_fin]

end Expansion

variable (K : Type) [Field K] [NumberField K]

/-- For a prime power the distinct ideal factors form a singleton.
The value is the logarithm of the norm of that prime ideal. -/
def principalMangoldt {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  if x = 0 then 0 else
    let S := (principalFactors x).toFinset
    if S.card = 1 then ∑ I ∈ S, Real.log (I.absNorm : ℝ) else 0

/-- Normalized unit indicator at a rational prime. -/
def primeModelFactor (x : 𝓞 K) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    (1 - bad (reduceMod K p x)) / (1 - density (ModRing K p))
  else 1

def primeModel (w : ℕ) (x : 𝓞 K) : ℝ :=
  (NumberField.dedekindZeta_residue K)⁻¹ *
    ∏ p ∈ Finset.range (w + 1), primeModelFactor K x p

/-- Small primes see all vertices, larger primes only the Mangoldt vertices. -/
def primeModelMain (m w : ℕ) (S : Finset (Finset (Fin m))) : ℝ :=
  (NumberField.dedekindZeta_residue K)⁻¹ ^ (2 ^ m : ℕ) *
    (∏ p ∈ Finset.range (w + 1), primeFactor K (Finset.univ : Finset (Finset (Fin m))) p) *
    eulerTail K S w

/-- The remaining analytic input at fixed w, including the empty set and
the singleton cases. The denominator is the exact number of cubes in B P. -/
def PrimeMixedInput (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (Finset (Fin m)),
    Tendsto (fun P : ℝ => mixedCubeMoment (B P) m principalMangoldt (primeModel K w) S)
      atTop (𝓝 (primeModelMain K m w S))

/-- All mixed main terms have the same limit, independently of S. -/
theorem primeModelMain_tendsto (m : ℕ) (S : Finset (Finset (Fin m))) :
    Tendsto (fun w => primeModelMain K m w S) atTop
      (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ (2 ^ m : ℕ) *
        ∏' p : ℕ, primeFactor K (Finset.univ : Finset (Finset (Fin m))) p)) := by
  let V : Finset (Finset (Fin m)) := Finset.univ
  have h : Tendsto (fun w : ℕ => ∏ p ∈ Finset.range (w + 1), primeFactor K V p)
      atTop (𝓝 (∏' p : ℕ, primeFactor K V p)) :=
    (multipliable_primeFactor K V).tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [primeModelMain, V, mul_one] using
    (h.const_mul ((NumberField.dedekindZeta_residue K)⁻¹ ^ (2 ^ m : ℕ))).mul
      (eulerTail_tendsto K S)

/-- Finite-scale version. A uniform mixed-moment error δ gives a bound
for the Gowers power even if the cutoff varies with the side length. -/
theorem primeModel_uniform_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℕ in atTop, ∀ (B : Finset (𝓞 K)) (δ : ℝ),
      (∀ S : Finset (Finset (Fin m)),
        |mixedCubeMoment B m principalMangoldt (primeModel K w) S - primeModelMain K m w S| ≤ δ) →
      boxUniformity B m (fun x => principalMangoldt x - primeModel K w x) ^ (2 ^ m : ℕ) ≤
        ((2 ^ (2 ^ m : ℕ) : ℕ) : ℝ) * (δ + C / w) := by
  let V : Finset (Finset (Fin m)) := Finset.univ
  let r := (NumberField.dedekindZeta_residue K)⁻¹ ^ (2 ^ m : ℕ)
  let L (w : ℕ) := r * ∏ p ∈ Finset.range (w + 1), primeFactor K V p
  let M := r * ∏' p : ℕ, primeFactor K V p
  have ht : Tendsto L atTop (𝓝 M) :=
    ((multipliable_primeFactor K V).tendsto_prod_tprod_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul r
  obtain ⟨C, hC, htail⟩ := eulerTail_rate K m
  refine ⟨(|M| + 1) * C, by positivity, ?_⟩
  filter_upwards [htail, (tendsto_order.mp ht.abs).2 (|M| + 1) (by linarith)] with w hw hL
  intro B δ h
  apply boxUniformity_sub_pow_le B (by omega : 0 < m) _ _ (L := L w)
  intro S
  refine (abs_sub_le _ (primeModelMain K m w S) _).trans (add_le_add (h S) ?_)
  have heq : primeModelMain K m w S - L w = L w * (eulerTail K S w - 1) := by
    change L w * eulerTail K S w - L w = _
    ring
  rw [heq, abs_mul, mul_div_assoc]
  exact mul_le_mul hL.le (hw S) (abs_nonneg _) (by positivity)

theorem primeModel_regular (B : ℝ → Finset (𝓞 K)) (m : ℕ) (hm : 2 ≤ m)
    (h : PrimeMixedInput K B m) :
    RegularLocal (fun w P => boxUniformity (B P) m
      (fun x => principalMangoldt x - primeModel K w x)) := by
  let V : Finset (Finset (Finset (Fin m))) := Finset.univ
  have hout : Tendsto (fun w => ∑ T ∈ V, (-1 : ℝ) ^ T.card * primeModelMain K m w Tᶜ)
      atTop (𝓝 0) := by
    simpa only [V, alternating_cube_sum] using tendsto_finsetSum V
      (fun T _ => (primeModelMain_tendsto K m Tᶜ).const_mul ((-1 : ℝ) ^ T.card))
  intro ε hε
  have hp := pow_pos hε (2 ^ m : ℕ)
  filter_upwards [(tendsto_order.mp hout).2 _ hp, eventually_ge_atTop (2 : ℕ)] with w hw hw₂
  have hin := tendsto_finsetSum V (fun T _ =>
    (h w hw₂ Tᶜ).const_mul ((-1 : ℝ) ^ T.card))
  filter_upwards [(tendsto_order.mp hin).2 _ hw] with P hP
  have hm' : 0 < m := by omega
  rw [abs_of_nonneg (boxUniformity_nonneg _ hm' _)]
  by_contra! hbad
  have hpow := pow_le_pow_left₀ hε.le hbad (2 ^ m : ℕ)
  rw [boxUniformity_sub_pow _ hm'] at hpow
  exact (not_lt_of_ge hpow) hP

/-- The large-box threshold may depend on the cutoff w. -/
theorem primeModel_iterated_limit (B : ℝ → Finset (𝓞 K)) (m : ℕ) (hm : 2 ≤ m)
    (h : PrimeMixedInput K B m) :
    Tendsto (fun w => limsup (fun P => boxUniformity (B P) m
      (fun x => principalMangoldt x - primeModel K w x)) atTop) atTop (𝓝 0) :=
  tendsto_limsup_of_regularLocal (primeModel_regular K B m hm h)

end SarnakK
