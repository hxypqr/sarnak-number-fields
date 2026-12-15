module

public import SarnakK.PrimeOnlyLimit
public import SarnakK.WordLimit
public import SarnakK.WeightedDescent

/-!
# The final marked correlation on a common residue period

This is the internal implication from a recovered dictionary, test
detection and the weighted exterior estimate to cancellation of the
full marked product. The two deletions use the same record and the
same prime ideals. The coefficients may depend on scale and prime.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology PrimeClasses
open scoped NumberField Classical BigOperators

namespace WeightedDescent

/-- Witnesses for a sequence of upper bounds on the marked test scores.
The pair of bands must work throughout each prescribed finite iteration. -/
structure Preparation (b : ℕ → ℝ) where
  E : ℕ → Type
  [normed : ∀ n, SeminormedAddCommGroup (E n)]
  [space : ∀ n, InnerProductSpace ℝ (E n)]
  x : ∀ n, E n
  d : ∀ n, E n →+ E n
  base : ∀ n, E n → Prop
  M : ℝ
  pos : 0 < M
  bound : ∀ᶠ n in atTop, ‖x n‖ ^ 2 ≤ M
  nonneg : ∀ᶠ n in atTop, 0 ≤ b n
  select : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, δ ≤ b i →
    ∃ A, base i A ∧ ‖A‖ ^ 2 ≤ M ∧ 3 * δ / 4 ≤ score (x i) (d i) A
  upper : ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∃ (U V N : E i → E i) (Test : ℕ → E i → Prop),
      (∀ a, base i a → Test 0 a) ∧
      ∀ n < m, ∀ a, Test n a → δ / 2 ≤ score (x i) (d i) a →
        Nonempty (Upper (x i) (d i) U V N a (Test (n+1)) ε)

theorem Preparation.decay {b : ℕ → ℝ} (P : Preparation b) : Tendsto b atTop (𝓝 0) := by
  let : ∀ n, SeminormedAddCommGroup (P.E n) := P.normed
  let : ∀ n, InnerProductSpace ℝ (P.E n) := P.space
  exact tendsto_zero P.x P.d P.base b P.pos P.bound P.nonneg P.select P.upper

end WeightedDescent

variable {K : Type} [Field K] [NumberField K] {ι : Type}

/-- A finite model at each scale. The dictionary encodes all the sites
needed for the chosen shifts. The exterior values can see the whole
residue. The tests for a word are fixed before the residue is sampled. -/
structure PrimeRecord (e : Coordinates K) (k : ℕ) where
  T : ℕ → Finset (𝓞 K)
  [inh : ∀ n, Nonempty ↥(T n)]
  p : ∀ n, ↥(T n) → Ideal (𝓞 K)
  [qsingle : ∀ n i, Fintype (𝓞 K ⧸ p n i)]
  [qall : ∀ n, Fintype (𝓞 K ⧸ (⨅ i, p n i))]
  J : ℕ → Type
  [codes : ∀ n, Fintype (J n)]
  [oneCode : ∀ n, Nonempty (J n)]
  f : ∀ n, J n → 𝓞 K → ℝ
  pick : ∀ n, (𝓞 K ⧸ (⨅ i, p n i)) → J n
  F : ∀ n, (𝓞 K ⧸ (⨅ i, p n i)) → 𝓞 K → ℝ
  u : ℕ → 𝓞 K → ℂ
  P : ℕ → ℕ
  H : ℕ → ℕ
  d : ℕ → ℝ
  r : ℕ → ℝ
  side : ℝ → ℕ
  offset : ℝ → 𝓞 K
  m : ℕ
  order : k ≤ m + 2
  large : Tendsto P atTop atTop
  diverges : Tendsto r atTop atTop
  grows : Tendsto side atTop atTop
  geometry : ∃ C : ℝ, ∀ᶠ n in atTop, PrimeScale e (T n)
    (translateWindow (fun R => cube e (side R + 1)) offset (r n))
    (cube e (P n)) (H n) (d n) C
  norms : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ i, p n i ≠ ⊥ ∧
    (Ideal.absNorm (p n i) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K
  coprime : ∀ᶠ n in atTop, Pairwise (fun i j => IsCoprime (p n i) (p n j))
  many : Tendsto (fun n => Fintype.card ↥(T n)) atTop atTop
  entropy : Tendsto (fun n => Real.log (Fintype.card (J n)) / Fintype.card ↥(T n)) atTop (𝓝 0)
  bounded : ∀ᶠ n in atTop, ∀ j x, |f n j x| ≤ 1
  amplitude : ∀ᶠ n in atTop, ∀ y ∈ T n, ‖u n y‖ ≤ 1
  fit : Tendsto (fun n => 𝔼 z, 𝔼 x ∈ cube e (P n), wordMark (p n) z x *
    (f n (pick n z) x + F n z x) ^ 2) atTop (𝓝 0)
  tests : ℕ → ℕ → Set (𝓞 K → ℂ)
  detect : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℕ,
    ∀ᶠ n in atTop, ∀ j, ∃ ψ ∈ tests c n, (∀ x, ‖ψ x‖ ≤ 1) ∧
      (η ≤ boxUniformity (cube e (P n)) (m+2) (f n j) →
        δ ≤ ‖𝔼 x ∈ cube e (P n), (f n j x : ℂ) * ψ x‖)
  upper : ∀ c : ℕ, ∃ b : ℕ → ℝ, Nonempty (WeightedDescent.Preparation b) ∧
    ∀ ψ : ∀ n, J n → 𝓞 K → ℂ, (∀ᶠ n in atTop, ∀ j, ψ n j ∈ tests c n) →
      ∀ᶠ n in atTop, (𝔼 z, ‖𝔼 x ∈ cube e (P n),
        (wordMark (p n) z x : ℂ) * ((F n z x : ℂ) * ψ n (pick n z) x)‖) ≤ b n

namespace PrimeRecord
variable {e : Coordinates K} {k : ℕ}

def rows (D : PrimeRecord e k) (s : Finset ι) (a : ι → 𝓞 K)
    (n : ℕ) (j : D.J n) (i : ↥(D.T n)) (x : ↥(cube e (D.P n))) : ℂ :=
  primeWord s a (D.u n) (D.f n j) i.val x.val

def marked (D : PrimeRecord e k) (s : Finset ι) (a : ι → 𝓞 K) (n : ℕ) : ℝ :=
  let _ := D.qall n
  𝔼 z : 𝓞 K ⧸ (⨅ i, D.p n i), ‖𝔼 i : ↥(D.T n), 𝔼 x : ↥(cube e (D.P n)),
    ((if Quotient.out z + x.val ∈ D.p n i then
      (Ideal.absNorm (D.p n i) : ℝ) else 0 : ℝ) : ℂ) * D.rows s a n (D.pick n z) i x‖

/-- Only the stated linear forms asymptotic for this family is used. -/
def Forms (D : PrimeRecord e k) : Prop :=
  KaiTwoFormInput K (translateWindow (fun R => cube e (D.side R + 1)) D.offset) k

theorem cancellation (s : Finset ι) (hs : 2 ≤ s.card)
    (j : ι) (hj : j ∈ s) (a : ι → 𝓞 K) (ha : a j = 0) (hinj : Set.InjOn a ↑s)
    (D : PrimeRecord e s.card) (hk : D.Forms) :
    Tendsto (D.marked s a) atTop (𝓝 0) := by
  let _ := D.inh
  let _ := D.qsingle
  let _ := D.qall
  let _ := D.codes
  let _ := D.oneCode
  obtain ⟨L, hL, hnorm⟩ := D.norms
  obtain ⟨C, hscale⟩ := D.geometry
  have hw := word_uniformity_limit e (D.m+2) (by omega) D.p D.f D.pick D.F
    hL D.large hnorm D.coprime D.many D.entropy D.bounded D.fit (by
      intro η hη
      obtain ⟨δ,hδ,c,hd⟩ := D.detect η hη
      obtain ⟨b,⟨prep⟩,hbound⟩ := D.upper c
      refine ⟨δ,hδ,D.tests c,hd,fun ψ hψ => ?_⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds prep.decay
        (Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => norm_nonneg _)
        (hbound ψ hψ))
  have hprime := prime_regular_of_twoForms e D.grows D.offset hs hk
  have hraw := prime_only_limit e s hs j hj a ha hinj _ hprime D.diverges D.H D.T
    (fun n => cube e (D.P n)) D.d hscale D.u D.amplitude
    (fun n z => D.f n (D.pick n z)) (D.bounded.mono fun n hn z => hn (D.pick n z))
    D.m D.order hw
  refine marked_average_limit e D.p (D.rows s a) hL D.large hnorm D.coprime ?_
    D.many D.entropy D.pick hraw
  filter_upwards [D.amplitude, D.bounded] with n hu hf
  exact fun v i x => primeWord_le s a _ _ _ _ (hu _ i.property) (hf v)

end PrimeRecord
end SarnakK
