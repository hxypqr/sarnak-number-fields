module

public import SarnakK.EmptyClass

/-!
# Singleton prime moments from two independent forms

For one vertex, take two copies of the entire parameter domain. The
two evaluations are in disjoint variables. Their local factors and
global count are squares, with nonnegative square roots even when a
local obstruction occurs. The two kernel indices are in
`KaiForms.one_vertex_index`.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses
open LocalFactor KaiForms Filter Topology
open scoped Classical BigOperators NumberField

variable {m : ℕ} (K : Type) [Field K] [NumberField K]

def pairMoment (B : Finset (𝓞 K)) (w : ℕ) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) : ℝ :=
  let D := latticeDomain K B w b
  let f (z : CubeSpace (𝓞 K) m) :=
    principalMangoldt (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z))
  (∑ z ∈ D ×ˢ D, f z.1 * f z.2) / ((cubesIn B m).card : ℝ) ^ 2

theorem pairMoment_sq (B : Finset (𝓞 K)) (w : ℕ) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) :
    pairMoment K B w v b = latticeMoment K B w {v} b ^ 2 := by
  simp only [pairMoment, latticeMoment, Finset.prod_singleton, div_pow]
  simp only [sq, Finset.sum_product, Finset.sum_mul_sum]

def pairFactor (w : ℕ) (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    let a : CubeSpace (ModRing K p) m :=
      (reduceMod K p b.1, fun i => reduceMod K p (b.2 i))
    let f (z : CubeSpace (ModRing K p) m) :=
      (1 - bad (form v (a + (classModulus w : ModRing K p) • z))) /
      (1 - density (ModRing K p))
    𝔼 z : CubeSpace (ModRing K p) m × CubeSpace (ModRing K p) m, f z.1 * f z.2
  else 1

private theorem pair_mean_sq {X : Type} [Fintype X] (f : X → ℝ) :
    (𝔼 z : X × X, f z.1 * f z.2) = (𝔼 x, f x) ^ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type, sq, div_mul_div_comm, Finset.sum_mul_sum]

theorem pairFactor_sq (w : ℕ) (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m) (p : ℕ) :
    pairFactor K w v b p = latticeFactor K w {v} b p ^ 2 := by
  by_cases hp : p.Prime
  · let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    rw [pairFactor, dite_eq_left hp, latticeFactor, dite_eq_left hp]
    simp only [classBeta, Finset.prod_singleton]
    let a : CubeSpace (ModRing K p) m :=
      (reduceMod K p b.1, fun i => reduceMod K p (b.2 i))
    exact pair_mean_sq (fun z : CubeSpace (ModRing K p) m =>
      (1 - bad (form v (a + (classModulus w : ModRing K p) • z))) /
      (1 - density (ModRing K p)))
  · simp [pairFactor, latticeFactor, hp]

theorem pairFactor_product (w : ℕ) (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m) :
    (∏' p, pairFactor K w v b p) = (∏' p, latticeFactor K w {v} b p) ^ 2 := by
  have ht : (fun n : ℕ => latticeFactor K w {v} b (n + (w + 1))) =
      fun n : ℕ => primeFactor K {v} (n + (w + 1)) :=
    funext fun _ => latticeFactor_tail K w {v} b (by omega)
  have hm : Multipliable (latticeFactor K w {v} b) := by
    apply Multipliable.comp_nat_add (k := w+1)
    rw [ht]
    exact multipliable_primeFactor_tail K {v} w
  simp only [pairFactor_sq]
  exact hm.tprod_pow 2

private theorem log_norm_nonneg (I : Ideal (𝓞 K)) : 0 ≤ Real.log (I.absNorm : ℝ) := by
  by_cases h : I.absNorm = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

private theorem mangoldt_nonneg (x : 𝓞 K) : 0 ≤ principalMangoldt x := by
  unfold principalMangoldt
  split
  · exact le_rfl
  · dsimp only
    split
    · exact Finset.sum_nonneg fun I _ => log_norm_nonneg K I
    · exact le_rfl

theorem latticeMoment_nonneg (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) : 0 ≤ latticeMoment K B w S b := by
  unfold latticeMoment
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => mangoldt_nonneg K _) (by positivity)

theorem latticeFactor_nonneg (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) (p : ℕ) : 0 ≤ latticeFactor K w S b p := by
  by_cases hp : p.Prime
  · let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    have h (x : ModRing K p) : bad x ≤ 1 := by unfold bad; split <;> norm_num
    have hd : density (ModRing K p) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun x _ => h x
    rw [latticeFactor, dite_eq_left hp]
    exact Finset.expect_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      div_nonneg (sub_nonneg.mpr (h _)) (sub_nonneg.mpr hd)
  · simp [latticeFactor, hp]

/-- All sums in this input involve at least two forms. For a single
vertex the two forms are evaluated on the product of independent copies. -/
def KaiTwoFormInput (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w →
    (∀ S : Finset (Finset (Fin m)), 2 ≤ S.card → ∀ b : CubeSpace (𝓞 K) m,
      Tendsto (fun P => latticeMoment K (B P) w S b) atTop
        (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ S.card *
          (∏' p, latticeFactor K w S b p) /
          (classModulus w : ℝ) ^ (Module.finrank ℚ K * (m+1))))) ∧
    (∀ (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m),
      Tendsto (fun P => pairMoment K (B P) w v b) atTop
        (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ 2 *
          (∏' p, pairFactor K w v b p) /
          ((classModulus w : ℝ) ^ (Module.finrank ℚ K * (m+1))) ^ 2)))

theorem nonempty_of_twoForms (B : ℝ → Finset (𝓞 K)) (m : ℕ) (h : KaiTwoFormInput K B m) :
    KaiNonemptyInput K B m := by
  intro w hw S hs b
  by_cases hS : 2 ≤ S.card
  · exact (h w hw).1 S hS b
  have hp := Finset.card_pos.mpr hs
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  rw [Finset.card_singleton, pow_one]
  let c := (NumberField.dedekindZeta_residue K)⁻¹ * (∏' p, latticeFactor K w {v} b p) /
    (classModulus w : ℝ) ^ (Module.finrank ℚ K * (m+1))
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (inv_nonneg.mpr (NumberField.dedekindZeta_residue_pos K).le)
      (tprod_nonneg (latticeFactor_nonneg K w {v} b))) (by positivity)
  have ht : Tendsto (fun P => latticeMoment K (B P) w {v} b ^ 2) atTop (𝓝 (c ^ 2)) := by
    simpa only [c, div_pow, mul_pow, pairMoment_sq, pairFactor_product] using (h w hw).2 v b
  have hroot := (Real.continuous_sqrt.tendsto _).comp ht
  rw [Real.sqrt_sq hc] at hroot
  exact hroot.congr' (Eventually.of_forall fun P =>
    Real.sqrt_sq (latticeMoment_nonneg K (B P) w {v} b))

theorem prime_translated_cubes_of_twoForms (e : Coordinates K) {h : ℝ → ℕ}
    (hh : Tendsto h atTop atTop) (a : ℝ → 𝓞 K) (hm : 2 ≤ m)
    (hprime : KaiTwoFormInput K (translateWindow (fun R => cube e (h R + 1)) a) m) :
    Tendsto (fun w => limsup (fun P => boxUniformity
      (translateWindow (fun R => cube e (h R + 1)) a P) m
      (fun x => principalMangoldt x - primeModel K w x)) atTop) atTop (𝓝 0) :=
  prime_translated_cubes_of_nonempty e hh a hm (nonempty_of_twoForms K _ _ hprime)

end SarnakK.PrimeClasses
