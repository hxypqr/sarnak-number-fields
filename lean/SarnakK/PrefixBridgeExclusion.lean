module

public import SarnakK.PrefixBridgeSlots
public import SarnakK.SlotCRT

/-!
# Reading exclusion marks away from the chosen divisors

A record selects a cell and a first label in each slot. Its small
modulus uses only the unselected labels of those cells. The recorded
weight is invariant under units of that modulus. Reading it instead
on the common period recovers the full CRT model and its variance.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators Classical

section Fibres
variable {S : Type} (J : S → Type) (I : ∀ s, J s → Type) (A : Type)

def prefixRows : (Σ j : ∀ s, J s, A × (∀ s, I s (j s))) ≃
    A × (∀ s, Σ j, I s j) where
  toFun u := (u.2.1,fun s => ⟨u.1 s,u.2.2 s⟩)
  invFun w := ⟨fun s => (w.2 s).1,w.1,fun s => (w.2 s).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype S] [DecidableEq S] [Fintype A] [∀ s, Fintype (J s)]
    [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]

def tupleRecords (j : ∀ s, J s) : Finset (A × (∀ s, Σ j, I s j)) :=
  Finset.univ.filter fun u => (fun s => (u.2 s).1) = j

def prefixFibreEquiv (j : ∀ s, J s) : ↥(tupleRecords J I A j) ≃ A × (∀ s, I s (j s)) :=
  ((prefixRows J I A).symm.subtypeEquiv
    (p := fun u => u ∈ tupleRecords J I A j) (q := fun v => v.1 = j)
    (fun u => by simp [tupleRecords,prefixRows])).trans (Equiv.sigmaSubtype j)

theorem prefixFibre_record (j : ∀ s, J s) (u : ↥(tupleRecords J I A j)) :
    u.val = ((prefixFibreEquiv J I A j u).1,
      fun s => ⟨j s,(prefixFibreEquiv J I A j u).2 s⟩) :=
  congrArg Subtype.val ((prefixFibreEquiv J I A j).symm_apply_apply u).symm
end Fibres

section PublicSlot
variable {R C : Type} [CommRing R] [DecidableEq C] (P : C → Ideal R)
    (k : C) {q : Ideal R} (h : ∀ i, i ≠ k → q ≤ P i)

def exclusionRead (z : R ⧸ q) (i : C) : R ⧸ P i :=
  if hi : i ≠ k then Ideal.Quotient.factor (h i hi) z else 0

variable [Fintype C] [∀ i, Fintype (R ⧸ P i)]

def exclusionWeight (z : R ⧸ q) : ℝ :=
  U (fun i => (0 : R ⧸ P i)) k (exclusionRead P k h z)

theorem exclusionWeight_unit (u : R ⧸ q) (hu : IsUnit u) (z : R ⧸ q) :
    exclusionWeight P k h (u*z) = exclusionWeight P k h z := by
  refine U_congr _ _ _ _ fun i hi => ?_
  simp only [exclusionRead,dite_eq_left hi,map_mul]
  exact (hu.map (Ideal.Quotient.factor (h i hi))).mul_right_eq_zero

theorem exclusionWeight_factor {m : Ideal R} (hm : m ≤ q) (hp : ∀ i, m ≤ P i) (z : R ⧸ m) :
    exclusionWeight P k h (Ideal.Quotient.factor hm z) =
      U (fun i => (0 : R ⧸ P i)) k (fun i => Ideal.Quotient.factor (hp i) z) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine U_congr _ _ _ _ fun i hi => ?_
  simp only [exclusionRead,dite_eq_left hi,Ideal.Quotient.factor_mk]

end PublicSlot

section PrefixRow
variable {R S A : Type} [CommRing R] [Fintype S] {J : S → Type}
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    (P : Labels J I → Ideal R) [∀ l, Fintype (R ⧸ P l)]
    (p : ∀ s, J s → ℝ) (a : A → ℝ)

variable (u : A × (∀ s, Σ j, I s j)) {q : Ideal R}
    (h : ∀ s i, i ≠ (u.2 s).2 → q ≤ P ⟨s,⟨(u.2 s).1,i⟩⟩)

def exclusionLevel : Ideal R :=
  ⨅ s, ⨅ i : {i : I s (u.2 s).1 // i ≠ (u.2 s).2}, P ⟨s,⟨(u.2 s).1,i.val⟩⟩

omit [Fintype S] [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ l, Fintype (R ⧸ P l)] in
theorem exclusionLevel_le (s : S) (i : I s (u.2 s).1) (hi : i ≠ (u.2 s).2) :
    exclusionLevel P u ≤ P ⟨s,⟨(u.2 s).1,i⟩⟩ :=
  by
    unfold exclusionLevel
    refine iInf_le_of_le s ?_
    exact iInf_le (fun t : {k : I s (u.2 s).1 // k ≠ (u.2 s).2} =>
      P ⟨s,⟨(u.2 s).1,t.val⟩⟩) ⟨i,hi⟩

omit [Fintype S] [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ l, Fintype (R ⧸ P l)] in
theorem period_le_exclusionLevel : (⨅ l, P l) ≤ exclusionLevel P u :=
  le_iInf fun s => le_iInf fun i => iInf_le P ⟨s,⟨(u.2 s).1,i.val⟩⟩

omit [∀ l, Fintype (R ⧸ P l)] in
theorem exclusionLevel_coprime {m : Ideal R}
    (hc : ∀ s i, i ≠ (u.2 s).2 → IsCoprime m (P ⟨s,⟨(u.2 s).1,i⟩⟩)) :
    IsCoprime (exclusionLevel P u) m :=
  by
    apply IsCoprime.symm
    unfold exclusionLevel
    refine IdealLaw.coprime_all m _ fun s => ?_
    refine IdealLaw.coprime_all m _ fun i => ?_
    exact hc s i.val i.property

def quotientWeight (z : R ⧸ q) : ℝ :=
  a u.1 * ∏ s, (p s (u.2 s).1 *
    exclusionWeight (fun i => P ⟨s,⟨(u.2 s).1,i⟩⟩) (u.2 s).2 (h s) z /
      Fintype.card (I s (u.2 s).1))

theorem quotientWeight_unit (t : R ⧸ q) (ht : IsUnit t) (z : R ⧸ q) :
    quotientWeight P p a u h (t*z) = quotientWeight P p a u h z := by
  unfold quotientWeight
  exact congrArg (a u.1 * ·) (Finset.prod_congr rfl fun s _ => by
    rw [exclusionWeight_unit _ _ _ t ht])

theorem quotientWeight_factor {m : Ideal R} (hm : m ≤ q) (hp : ∀ l, m ≤ P l) (z : R ⧸ m) :
    quotientWeight P p a u h (Ideal.Quotient.factor hm z) =
      prefixAtom p (fun s j i => (0 : R ⧸ P ⟨s,⟨j,i⟩⟩)) a
        (fun s j i => Ideal.Quotient.factor (hp ⟨s,⟨j,i⟩⟩) z) u := by
  unfold quotientWeight prefixAtom
  refine congrArg (a u.1 * ·) (Finset.prod_congr rfl fun s _ => ?_)
  rw [exclusionWeight_factor _ _ _ hm (fun i => hp ⟨s,⟨(u.2 s).1,i⟩⟩)]
  rfl

theorem quotientWeight_nonneg [∀ l, Nontrivial (R ⧸ P l)]
    (ha : ∀ x, 0 ≤ a x) (hp : ∀ s j, 0 ≤ p s j) (z : R ⧸ q) :
    0 ≤ quotientWeight P p a u h z := by
  exact mul_nonneg (ha _) (Finset.prod_nonneg fun s _ =>
    div_nonneg (mul_nonneg (hp _ _) (U_nonneg _ _ _)) (Nat.cast_nonneg _))

variable [Fintype A] [DecidableEq S] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    [∀ s j, Nontrivial (I s j)] [∀ l, Nontrivial (R ⧸ P l)]
    [Fintype (R ⧸ ⨅ l, P l)]

set_option maxHeartbeats 1100000 in
theorem quotientWeight_variance (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (Q : A × (∀ s, Σ j, I s j) → Ideal R)
    (hle : ∀ u s i, i ≠ (u.2 s).2 → Q u ≤ P ⟨s,⟨(u.2 s).1,i⟩⟩)
    (hQ : ∀ u, (⨅ l, P l) ≤ Q u)
    (ha : ∑ x, a x = 1) (d η : S → ℝ)
    (hp : ∀ s, ∑ j, p s j = 1) (hp₀ : ∀ s j, 0 ≤ p s j)
    (hd : ∀ s, 0 ≤ d s) (hη : ∀ s, 0 ≤ η s)
    (hatom : ∀ s j i, p s j * Fintype.card (R ⧸ P ⟨s,⟨j,i⟩⟩) ≤ d s * Fintype.card (I s j))
    (hrecip : ∀ s j, ∑ i, (Fintype.card (R ⧸ P ⟨s,⟨j,i⟩⟩) : ℝ)⁻¹ ≤ η s)
    (hcost : ∑ s, (d s + 4 * η s) ≤ 1/2) :
    (𝔼 z : R ⧸ ⨅ l, P l, ((∑ u, quotientWeight P p a u (hle u)
      (Ideal.Quotient.factor (hQ u) z)) - 1)^2) ≤ 2 * ∑ s, (d s + 4 * η s) := by
  let E := (Ideal.quotientInfRingEquivPiQuotient P hP).toEquiv.trans
    (splitResidues (fun l => R ⧸ P l))
  refine prefixAtom_variance p (fun s j i => (0 : R ⧸ P ⟨s,⟨j,i⟩⟩)) a ha
    d η hp hp₀ hd hη hatom hrecip hcost E (Equiv.refl _) _ ?_
  intro z v
  refine (quotientWeight_factor P p a v (hle v) (hQ v) (fun l => iInf_le P l) z).trans ?_
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

end PrefixRow

end SarnakK.CellLaw