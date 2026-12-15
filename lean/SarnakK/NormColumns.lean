module

public import SarnakK.FormIntersection
public import SarnakK.ForbiddenColours
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Multiplicity of a prescribed ratio of column norms

A reduced ratio determines the two norms. Each entry in a competing
column has a rational colour occurring in the original column. Thus
there are at most Dℓ choices at every position, including ramified
primes and repetitions. This gives a direct bound without enumerating
partitions of the residue degrees.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open SarnakK.Forms
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

def columnNorm (A : List (𝓞 K)) : ℕ := Ideal.absNorm (Ideal.span {A.prod})

theorem column_dvd (A : List (𝓞 K)) (ha : ∀ p ∈ A, Prime (Ideal.span {p})) :
    columnNorm A ∣ belowProduct A ^ Module.finrank ℤ (𝓞 K) := by
  have h : (belowProduct A : 𝓞 K) ∈ Ideal.span {A.prod} :=
    Ideal.mem_span_singleton.mpr (divides_below_product A ha)
  rw [← Ideal.absNorm_span_natCast (S := 𝓞 K)]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)

theorem column_coprime (A B : List (𝓞 K))
    (ha : ∀ p ∈ A, Prime (Ideal.span {p})) (hb : ∀ p ∈ B, Prime (Ideal.span {p}))
    (h : ∀ p ∈ A, ∀ q ∈ B, rationalBelow p ≠ rationalBelow q) :
    Nat.Coprime (columnNorm A) (columnNorm B) :=
  Nat.Coprime.of_dvd (column_dvd A ha) (column_dvd B hb)
    ((below_product_coprime A B ha hb h).pow _ _)

theorem reduced_columns {a b x y : ℕ} (h : Nat.Coprime a b) (h' : Nat.Coprime x y)
    (he : a * y = x * b) : a = x ∧ b = y := by
  have hd {u v s t : ℕ} (hc : Nat.Coprime u v) (heq : u * t = s * v) : u ∣ s :=
    hc.dvd_mul_right.mp (heq ▸ dvd_mul_right u t)
  refine ⟨Nat.dvd_antisymm (hd h he) (hd h' he.symm), ?_⟩
  have he' : b * x = y * a := by rw [mul_comm, ← he, mul_comm]
  exact Nat.dvd_antisymm (hd h.symm he') (hd h'.symm he'.symm)

theorem colour_in_column {p : 𝓞 K} (hp : Prime (Ideal.span {p}))
    {A B : List (𝓞 K)} (hm : p ∈ B) (hb : columnNorm B = columnNorm A)
    (ha : ∀ q ∈ A, Prime (Ideal.span {q})) :
    rationalBelow p ∈ labelColours A := by
  by_contra hn
  have hmem {q : 𝓞 K} {L : List (𝓞 K)} (hq : q ∈ L) :
      rationalBelow q ∈ labelColours L := by
    induction L with
    | nil => simp at hq
    | cons y L ih =>
      rw [labelColours]
      rcases List.mem_cons.mp hq with rfl | h'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert.mpr (.inr (ih h'))
  have hc : Nat.Coprime (Ideal.absNorm (Ideal.span {p})) (columnNorm A) := by
    have hh := column_coprime [p] A (by simpa using hp) ha (by
      intro u hu q hq he
      have hu' : u = p := by simpa using hu
      subst u
      exact hn (he.symm ▸ hmem hq))
    simpa only [columnNorm, List.prod_singleton] using hh
  have hd : Ideal.absNorm (Ideal.span {p}) ∣ columnNorm A := by
    rw [← hb]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr (List.dvd_prod hm)))
  have h1 : Ideal.absNorm (Ideal.span {p}) = 1 := by
    rw [Nat.Coprime, Nat.gcd_eq_left hd] at hc
    exact hc
  exact (Ideal.isPrime_of_prime hp).ne_top (Ideal.absNorm_eq_one_iff.mp h1)

theorem fixed_length_bound {α : Type} (S : Finset α) (F : Finset (List α)) (n : ℕ)
    (hn : ∀ w ∈ F, w.length = n) (hs : ∀ w ∈ F, ∀ x ∈ w, x ∈ S) :
    F.card ≤ S.card ^ n := by
  let get (w : ↥F) (i : Fin n) : ↥S :=
    ⟨w.val[i.val]'(by rw [hn _ w.property]; exact i.isLt),
      hs _ w.property _ (List.getElem_mem _)⟩
  have hi : Function.Injective get := by
    intro w v he
    apply Subtype.ext
    apply List.ext_getElem ((hn _ w.property).trans (hn _ v.property).symm)
    intro i hw hv
    have hi : i < n := hw.trans_eq (hn _ w.property)
    exact congrArg Subtype.val (congrFun he ⟨i,hi⟩)
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective get hi

end SarnakK.Overlap
