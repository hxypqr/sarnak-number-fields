module

public import SarnakK.TerminalMatrix
public import SarnakK.OrbitOrders

/-!
# The common denominator on the component of a maximizing vertex

Reduce the actual real columns modulo the integer lattice. Integer
matrices act by sums of integer multiples on this torus. In particular
the adjugate supplies the inverse on the torsion group of interest.
We remove only edges with a rational colour dividing the maximal
denominator, regardless of residue degree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open Matrix
open scoped NumberField BigOperators

def modOne : ℝ →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

theorem modOne_zero (x : ℝ) : modOne x = 0 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  have h : modOne 0 = modOne x ↔ -(0 : ℝ) + x ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq
  rw [eq_comm, ← map_zero modOne, h, neg_zero, zero_add]
  constructor
  · rintro ⟨n, hn⟩
    change n • (1 : ℝ) = x at hn
    exact ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, show n • (1 : ℝ) = (n : ℝ) by simp [zsmul_eq_mul]⟩

variable {ι : Type}

def residue (u : ι → ℝ) : ι → AddCircle (1 : ℝ) :=
  fun i => modOne (u i)

theorem denominator_iff (n : ℤ) (u : ι → ℝ) :
    IntegralOver n u ↔ n • residue u = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    funext i
    change n • modOne (u i) = 0
    rw [← map_zsmul, zsmul_eq_mul]
    exact (modOne_zero _).mpr ⟨z i, congrFun hz i⟩
  · intro h
    have hi (i : ι) : ∃ k : ℤ, (n : ℝ) * u i = (k : ℝ) := by
      apply (modOne_zero _).mp
      rw [← zsmul_eq_mul, map_zsmul]
      exact congrFun h i
    choose z hz using hi
    exact ⟨z, funext hz⟩

theorem denominator_minimal (b : ℕ) (u : ι → ℝ) :
    IntegralOver (b : ℤ) u ↔ addOrderOf (residue u) ∣ b := by
  rw [denominator_iff, addOrderOf_dvd_iff_nsmul_eq_zero]
  simp

theorem IntegralOver.order_dvd {n : ℤ} {u : ι → ℝ} (h : IntegralOver n u) :
    addOrderOf (residue u) ∣ n.natAbs := by
  rw [← denominator_minimal, denominator_iff]
  have hz := (denominator_iff n u).mp h
  rcases le_total 0 n with hn | hn
  · rw [show (n.natAbs : ℤ) = n by omega]
    exact hz
  · rw [show (n.natAbs : ℤ) = -n by omega, neg_smul, hz, neg_zero]

variable [Fintype ι]

def torusAction (B : Matrix ι ι ℤ) :
    (ι → AddCircle (1 : ℝ)) →+ (ι → AddCircle (1 : ℝ)) where
  toFun x i := ∑ j, B i j • x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [smul_add, Finset.sum_add_distrib]

theorem torusAction_mul (B C : Matrix ι ι ℤ) (x : ι → AddCircle (1 : ℝ)) :
    torusAction (B * C) x = torusAction B (torusAction C x) := by
  funext i
  change (∑ j, (B * C) i j • x j) = ∑ k, B i k • ∑ j, C k j • x j
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem torusAction_residue (B : Matrix ι ι ℤ) (u : ι → ℝ) :
    torusAction B (residue u) = residue (applyReal B u) := by
  funext i
  change (∑ j, B i j • modOne (u j)) = modOne (∑ j, (B i j : ℝ) * u j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_zsmul, zsmul_eq_mul]

theorem torusAction_edge (Q P : Matrix ι ι ℤ) (u v : ι → ℝ) (b : ι → ℤ)
    (he : applyReal Q u - applyReal P v = column b) :
    torusAction Q (residue u) = torusAction P (residue v) := by
  rw [torusAction_residue, torusAction_residue]
  funext i
  change modOne (applyReal Q u i) = modOne (applyReal P v i)
  rw [← sub_eq_zero, ← map_sub, modOne_zero]
  exact ⟨b i, congrFun he i⟩

variable [DecidableEq ι]

theorem torusAction_scalar (n : ℤ) (x : ι → AddCircle (1 : ℝ)) :
    torusAction (n • (1 : Matrix ι ι ℤ)) x = n • x := by
  funext i
  change (∑ j, (n • (1 : Matrix ι ι ℤ) i j) • x j) = n • x i
  rw [Finset.sum_eq_single i]
  · simp [zsmul_eq_mul]
  · intro j _ hji
    simp [Matrix.one_apply, Ne.symm hji]
  · simp

theorem torusAction_adjugate (B : Matrix ι ι ℤ) (x : ι → AddCircle (1 : ℝ)) :
    torusAction B.adjugate (torusAction B x) = B.det • x ∧
    torusAction B (torusAction B.adjugate x) = B.det • x := by
  rw [← torusAction_mul, ← torusAction_mul, adjugate_mul, mul_adjugate, torusAction_scalar]
  exact ⟨rfl, rfl⟩

variable {K V : Type} [Field K] [NumberField K]
    {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}

theorem det_coprime_order (hA : ColourMatrix A d) {p : 𝓞 K} (hp : Prime (Ideal.span {p}))
    {b : ℕ} (hn : ¬ rationalBelow p ∣ b) : IsCoprime (A p).det (b : ℤ) := by
  have h := ((rationalBelow_spec hp).1.coprime_iff_not_dvd.mpr hn).isCoprime
  have hpow : IsCoprime ((rationalBelow p : ℤ) ^ (d * Fintype.card ι))
      ((b : ℤ) ^ 1) := h.pow
  obtain ⟨k, hk⟩ := hA.det_dvd hp
  rw [hk, pow_one] at hpow
  obtain ⟨s, t, hst⟩ := hpow
  refine ⟨s * k, t, ?_⟩
  rw [mul_assoc, mul_comm k]
  exact hst

def avoidsOrder (E : V → V → 𝓞 K → 𝓞 K → Prop) (b : ℕ) (x y : V) : Prop :=
  ∃ p q, E x y p q ∧ (¬ rationalBelow p ∣ b) ∧ (¬ rationalBelow q ∣ b)

/-- The maximal order is bounded by the determinant clearing its
initial column. Every remaining vertex in the component has precisely
the same set of positive denominators. -/
theorem terminal_component (hA : ColourMatrix A d)
    (E : V → V → 𝓞 K → 𝓞 K → Prop) (S : Finset V) (hne : S.Nonempty)
    (u : V → ι → ℝ) (n : V → ℤ) (hn : ∀ x ∈ S, n x ≠ 0)
    (hu : ∀ x ∈ S, IntegralOver (n x) (u x))
    (hend : ∀ x y p q, E x y p q → y ∈ S)
    (hpq : ∀ x y p q, E x y p q → Prime (Ideal.span {p}) ∧ Prime (Ideal.span {q}))
    (hedge : ∀ x y p q, E x y p q → ∃ z, applyReal (A q) (u x) - applyReal (A p) (u y) =
      column z) :
    ∃ o ∈ S, ∃ b : ℕ, 0 < b ∧ b ∣ (n o).natAbs ∧
      (∀ y ∈ S, addOrderOf (residue (u y)) ≤ b) ∧
      ∀ y, Relation.ReflTransGen (avoidsOrder E b) o y →
        y ∈ S ∧ ∀ m : ℕ, IntegralOver (m : ℤ) (u y) ↔ b ∣ m := by
  let L (p : 𝓞 K) := torusAction (A p)
  let D (p : 𝓞 K) := (A p).det
  have hfin (x : V) (hx : x ∈ S) : 0 < addOrderOf (residue (u x)) := by
    have hdiv := (hu x hx).order_dvd
    by_contra! hz
    rw [show addOrderOf (residue (u x)) = 0 by omega, zero_dvd_iff] at hdiv
    exact hn x hx (by omega)
  have he (x y : V) (p q : 𝓞 K) (e : E x y p q) :
      L q (residue (u x)) = L p (residue (u y)) := by
    obtain ⟨z, hz⟩ := hedge x y p q e
    exact torusAction_edge _ _ _ _ z hz
  obtain ⟨o, ho, b, hb, hor, hmax, hcomp⟩ :=
    OrbitOrders.maximal_component E D (fun x => residue (u x)) L S hne hfin hend he
      (fun p => torusAction (A p).adjugate)
      (fun p x => (torusAction_adjugate (A p) x).1)
      (fun p x => (torusAction_adjugate (A p) x).2)
  refine ⟨o, ho, b, hb, hor ▸ (hu o ho).order_dvd, hmax, ?_⟩
  intro y hy
  have hpath : Relation.ReflTransGen (OrbitOrders.retained E D b) o y := by
    induction hy with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨p, q, e, h₁, h₂⟩ := hstep
      obtain ⟨hp, hq⟩ := hpq _ _ p q e
      exact ih.tail ⟨p, q, e, hA.det_coprime_order hp h₁, hA.det_coprime_order hq h₂⟩
  obtain ⟨hyS, hyb⟩ := hcomp y hpath
  exact ⟨hyS, fun m => by rw [denominator_minimal, hyb]⟩

end SarnakK.ColourMatrix
