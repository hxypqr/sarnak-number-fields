module

public import SarnakK.RowBridgeRestrict
public import SarnakK.RowBridgeShare

/-!
# A row with its mark either exposed in public or frozen inside the sampled vector
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {B V I J : Type} [Fintype B] [Fintype V] [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)]

structure MarkedRow (B X V : Type) [Fintype B] [Fintype X] where
  base : B → V → ℝ
  mark : X → V → ℝ
  nonneg : ∀ a v, 0 ≤ base a v
  positive : ∀ x v, 0 ≤ mark x v
  mass : ∀ v, (𝔼 a, base a v) ≤ 1
  mean : ∀ v, (𝔼 x, mark x v) = 1

variable {X : Type} [Fintype X]

def MarkedRow.support (D : MarkedRow B X V) (x : X) : Finset V :=
  Finset.univ.filter fun v => D.mark x v ≠ 0

def MarkedRow.weight (D : MarkedRow B X V) (a : B) (x : X) (v : V) : ℝ :=
  D.base a v * D.mark x v

theorem MarkedRow.outside (D : MarkedRow B X V) (a : B) (x : X) (v : V)
    (hv : v ∉ D.support x) : D.weight a x v = 0 := by
  have he : D.mark x v = 0 := by simpa [support] using hv
  rw [weight,he,mul_zero]

theorem MarkedRow.total [Nonempty V] (D : MarkedRow B X V) :
    (𝔼 a, 𝔼 x, 𝔼 v, D.weight a x v) ≤ 1 := by
  have h (a : B) : (𝔼 x, 𝔼 v, D.weight a x v) = 𝔼 v, D.base a v := by
    rw [Finset.expect_comm]
    simp only [weight,← Finset.mul_expect,D.mean,mul_one]
  simp only [h]
  rw [Finset.expect_comm]
  exact (Finset.expect_le_expect fun v _ => D.mass v).trans_eq (Fintype.expect_const _)

variable [Nonempty V] [∀ i, Nonempty (Z i)]

def MarkedRow.external (D : MarkedRow B X V) (Z : I → Type) [∀ i, Fintype (Z i)]
    [∀ i, Nonempty (Z i)] (A : J → V → ℝ) (hA : ∀ j v, |A j v| ≤ 1) :
    FrozenBook (B × X) V I J Z where
  keep := ∅
  supp a _ := D.support a.2
  w a _ := D.weight a.1 a.2
  word _ _ := A
  nonneg a _ v := mul_nonneg (D.nonneg a.1 v) (D.positive a.2 v)
  outside a _ := D.outside a.1 a.2
  unit _ _ := hA
  weight_fixed _ _ _ := rfl
  words_fixed _ _ _ := rfl
  mass := by
    simp only [Fintype.expect_const]
    rw [← Finset.univ_product_univ,Finset.expect_product]
    exact D.total

def MarkedRow.internal (D : MarkedRow B (∀ i, Z i) V) (S : Finset I)
    (h : ∀ z u, D.mark (freeze S z u) = D.mark z)
    (A : J → V → ℝ) (hA : ∀ j v, |A j v| ≤ 1) : FrozenBook B V I J Z where
  keep := S
  supp _ z := D.support z
  w := D.weight
  word _ _ := A
  nonneg a z v := mul_nonneg (D.nonneg a v) (D.positive z v)
  outside := D.outside
  unit _ _ := hA
  weight_fixed a z u := by funext v; rw [weight,weight,h]
  words_fixed _ _ _ := rfl
  mass := D.total

variable (D : FrozenBook B V I J Z) (r : ∀ i, V → Z i)
    [Nonempty B] [Fintype J] [Nonempty J] [Nonempty I]

omit [Nonempty V] in
theorem FrozenBook.upper_prime (o : Option I)
    (hkeep : ∀ i, i ∈ D.keep ↔ o = some i)
    (hr : ∀ a z i, i ∉ D.keep → Function.Injective (fun x : ↥(D.supp a z) => r i x.val))
    {b t : ℝ} (hb₀ : 0 ≤ b) (ht : 0 < t) (hs : t * (4*b) ≤ 1/2)
    (hb : ∀ a z v i, D.w a z v / Fintype.card V *
      ((Fintype.card I : ℝ)⁻¹ * Fintype.card (Z i)) ≤ b) :
    ∃ g : B → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤ primeBudget (Fintype.card (J × J)) b t
        (if o.isSome then (Fintype.card I : ℝ)⁻¹ else 0) 1 ∧
      ∀ a z j k, loss (fun v => D.w a z v * primeDensity r (primeShare o) z v)
        (D.word a z j) (D.word a z k) ≤
        loss (D.w a z) (D.word a z j) (D.word a z k) + g a z := by
  have hm : (∑ i, primeShare o i) ≤ 1 := by
    rw [primeShare_sum]
    exact sub_le_self _ (by split <;> positivity)
  have hz (i : I) (hi : i ∈ D.keep) : primeShare o i = 0 :=
    ite_eq_left ((hkeep i).mp hi)
  have hh (a : B) (z : ∀ i, Z i) (i : I) :
      primeShare o i = 0 ∨ Function.Injective (fun x : ↥(D.supp a z) => r i x.val) :=
    if hi : i ∈ D.keep then Or.inl (hz i hi) else Or.inr (hr a z i hi)
  obtain ⟨g,hg,hpair⟩ := D.primes r (primeShare o) (primeShare_nonneg o) hm hz hh hb₀
    (fun a z v i => by
      unfold primeShare
      split
      · rw [zero_mul,mul_zero]
        exact hb₀
      · exact hb a z v.val i) ht hs
  rw [primeShare_sum,sub_sub_cancel] at hg
  exact ⟨g,hg,fun a z j k => sub_le_iff_le_add'.mp (abs_le.mp (hpair a z j k)).2⟩

end SarnakK.RecordFit
