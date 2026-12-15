module

public import SarnakK.PrimeModel
public import SarnakK.KaiForms
public import SarnakK.ProductAverage
public import SarnakK.LatticeMean

/-!
# Recover mixed cube moments from the prime theorem in fixed residue classes

The analytic input below counts only the vertices carrying a von Mangoldt
weight. All model values are supplied by the residue vector. Averaging the
small-prime factors pays exactly one local factor for the *full* vertex set
at each small prime, even when the set of prime vertices is empty.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses
open LocalFactor KaiForms Filter Topology
open scoped Classical BigOperators NumberField

abbrev Small (w : ℕ) := ↥((Finset.range (w+1)).filter Nat.Prime)

variable {m w : ℕ}

theorem small_prime (p : Small w) : p.val.Prime := (Finset.mem_filter.mp p.property).2

private theorem prod_small (w : ℕ) (f : ℕ → ℝ) (hf : ∀ p : ℕ, ¬p.Prime → f p = 1) :
    (∏ p ∈ Finset.range (w+1), f p) = ∏ p : Small w, f p.val := by
  let t := (Finset.range (w+1)).filter Nat.Prime
  have h : ∏ p ∈ t, f p = ∏ p ∈ Finset.range (w+1), f p :=
    Finset.prod_subset (Finset.filter_subset _ _) (fun p hp hnot =>
      hf p (fun h => hnot (Finset.mem_filter.mpr ⟨hp,h⟩)))
  exact h.symm.trans (Finset.prod_attach t f).symm

variable (K : Type) [Field K] [NumberField K]

local instance finiteRing (p : Small w) : Fintype (ModRing K p.val) :=
  @Fintype.ofFinite _ (modRing_finite K (small_prime p).pos)

abbrev Residues (w m : ℕ) := ∀ p : Small w, CubeSpace (ModRing K p.val) m

/-- The class count is q to the number of integral coordinates. -/
theorem card_residues (w m : ℕ) :
    Fintype.card (Residues K w m) =
      (∏ p : Small w, p.val) ^ (Module.finrank ℚ K * (m+1)) := by
  unfold Residues
  rw [Fintype.card_pi, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold CubeSpace
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_modRing,
    pow_mul, pow_succ']

def residueOf (w : ℕ) (B : Finset (𝓞 K)) (m : ℕ) (x : B × (Fin m → B)) :
    Residues K w m := fun p =>
  (reduceMod K p.val x.1, fun j => reduceMod K p.val ((x.2 j : 𝓞 K) - x.1))

def value (p : Small w) (a : CubeSpace (ModRing K p.val) m) (v : Finset (Fin m)) : ℝ :=
  (1 - bad (form v a)) / (1 - density (ModRing K p.val))

def factor (S : Finset (Finset (Fin m))) (a : Residues K w m) : ℝ :=
  ∏ p : Small w, ∏ v ∈ S, value K p (a p) v

theorem model_on_cube (w : ℕ) (B : Finset (𝓞 K)) (x : B × (Fin m → B))
    (S : Finset (Finset (Fin m))) :
    (∏ v ∈ S, primeModel K w (cubeVertex B m x v)) =
      (NumberField.dedekindZeta_residue K)⁻¹ ^ S.card * factor K S (residueOf K w B m x) := by
  have h (v : Finset (Fin m)) :
      primeModel K w (cubeVertex B m x v) = (NumberField.dedekindZeta_residue K)⁻¹ *
        ∏ p : Small w, value K p (residueOf K w B m x p) v := by
    unfold primeModel
    rw [prod_small w _ (fun p hp => by simp [primeModelFactor, hp])]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [primeModelFactor, dite_eq_left (small_prime p)]
    have he : reduceMod K p.val (cubeVertex B m x v) =
        form v (residueOf K w B m x p) :=
      vertex_reduce K p.val v ((x.1 : 𝓞 K), fun j => (x.2 j : 𝓞 K) - x.1)
    rw [he]
    rfl
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_comm (s := S)]
  rfl

theorem factor_average (w : ℕ) (S : Finset (Finset (Fin m))) :
    (𝔼 a : Residues K w m, factor K S a) = ∏ p ∈ Finset.range (w+1), primeFactor K S p := by
  unfold factor
  rw [expect_prod_coords (Z := fun p : Small w => CubeSpace (ModRing K p.val) m)
    (fun p a => ∏ v ∈ S, value K p a v)]
  rw [prod_small w _ (fun p hp => by simp [primeFactor, hp])]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [primeFactor, dite_eq_left (small_prime p)]
  rfl

theorem factor_compl (S : Finset (Finset (Fin m))) (a : Residues K w m) :
    factor K S a * factor K Sᶜ a = factor K Finset.univ a := by
  unfold factor
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => Finset.prod_mul_prod_compl _ _

def primeClassMoment (B : Finset (𝓞 K)) (S : Finset (Finset (Fin m)))
    (a : Residues K w m) : ℝ :=
  (∑ x ∈ cubesIn B m, if residueOf K w B m x = a then
    ∏ v ∈ S, principalMangoldt (cubeVertex B m x v) else 0) / (cubesIn B m).card

theorem decompose (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m))) :
    mixedCubeMoment B m principalMangoldt (primeModel K w) S =
      ∑ a : Residues K w m, primeClassMoment K B S a *
        ((NumberField.dedekindZeta_residue K)⁻¹ ^ Sᶜ.card * factor K Sᶜ a) := by
  unfold mixedCubeMoment primeClassMoment
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, model_on_cube]

/-- Fixed-residue input. This is a statement about the prime weights alone,
with no Gowers norms or model weights on the left. The empty set requires
the underlying lattice count in each fixed class. -/
def KaiClassInput (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ (S : Finset (Finset (Fin m))) (a : Residues K w m),
    Tendsto (fun P => primeClassMoment K (B P) S a) atTop
      (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ S.card * factor K S a *
        eulerTail K S w / (Fintype.card (Residues K w m) : ℝ)))

theorem mixed_of_classes (B : ℝ → Finset (𝓞 K)) (m : ℕ) (h : KaiClassInput K B m) :
    PrimeMixedInput K B m := by
  intro w hw S
  let c := (NumberField.dedekindZeta_residue K)⁻¹
  let T := eulerTail K S w
  let N := (Fintype.card (Residues K w m) : ℝ)
  have hcard : S.card + Sᶜ.card = 2 ^ m := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using Finset.card_add_card_compl S
  have heq (a : Residues K w m) :
      c ^ S.card * factor K S a * T / N * (c ^ Sᶜ.card * factor K Sᶜ a) =
        c ^ (2 ^ m : ℕ) * (factor K Finset.univ a / N) * T := by
    rw [← hcard, pow_add, ← factor_compl K S a]
    ring
  have main := tendsto_finsetSum (Finset.univ : Finset (Residues K w m)) (fun a _ =>
    (h w hw S a).mul_const (c ^ Sᶜ.card * factor K Sᶜ a))
  have hs : (∑ a : Residues K w m, c ^ S.card * factor K S a * T / N *
       (c ^ Sᶜ.card * factor K Sᶜ a)) = primeModelMain K m w S := by
    simp only [heq, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    unfold primeModelMain
    rw [← factor_average, Fintype.expect_eq_sum_div_card]
  rw [← hs]
  refine main.congr' (Eventually.of_forall fun P => ?_)
  exact (decompose K (B P) w S).symm

theorem prime_boxes_of_classes (B : ℝ → Finset (𝓞 K)) (m : ℕ) (hm : 2 ≤ m)
    (h : KaiClassInput K B m) :
    Tendsto (fun w => limsup (fun P => boxUniformity (B P) m
      (fun x => principalMangoldt x - primeModel K w x)) atTop) atTop (𝓝 0) :=
  primeModel_iterated_limit K B m hm (mixed_of_classes K B m h)

end SarnakK.PrimeClasses
