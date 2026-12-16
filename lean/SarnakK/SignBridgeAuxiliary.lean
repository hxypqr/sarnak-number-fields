module

public import SarnakK.PairForms
public import SarnakK.SignBridgeLevel
public import SarnakK.SignBridgeWeights

/-!
# The finite list of auxiliary bands for an aligned level

The same list is used for every choice of test. It supplies three
different public periods, revealing the top marks, one auxiliary
band or all auxiliary bands respectively.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField PrimeTransfer
open scoped Classical BigOperators NumberField

structure AuxiliaryBands {K : Type} [Field K] [NumberField K]
    (α : Type) (H : ℕ) (T : Finset (𝓞 K)) where
  P : α → Finset (𝓞 K)
  present : ∀ i, (P i).Nonempty
  prime : ∀ i, ∀ x ∈ P i, Prime (Ideal.span {x})
  separated : Function.Injective (fun x : Σ i, ↥(P i) => Ideal.span ({x.2.val} : Set (𝓞 K)))
  comparable : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, OrdinaryLaw.mass y ≤ 2 * OrdinaryLaw.mass x
  side : ∀ i, ∀ x ∈ P i, IsCoprime (Ideal.span {(H : 𝓞 K)}) (Ideal.span {x})
  top : ∀ i, ∀ x ∈ P i, ∀ y ∈ T, IsCoprime (Ideal.span {x}) (Ideal.span {y})

namespace AuxiliaryBands

variable {K α : Type} [Field K] [NumberField K] {H : ℕ} {T : Finset (𝓞 K)}
    (U : AuxiliaryBands α H T)

abbrev Label := Σ i, ↥(U.P i)
def ideal (x : U.Label) := Ideal.span ({x.2.val} : Set (𝓞 K))
def index (i : α) (x : ↥(U.P i)) : U.Label := ⟨i,x⟩
def V (i : α) : ℝ := realMass (U.P i)

theorem V_pos (i : α) : 0 < U.V i := realMass_pos (U.present i) (U.prime i)

theorem prime_ideal (x : U.Label) : Prime (U.ideal x) := U.prime _ _ x.2.property

theorem coprime : Pairwise (fun x y => IsCoprime (U.ideal x) (U.ideal y)) := by
  intro x y hne
  exact prime_ideal_coprime (Ideal.isPrime_of_prime (U.prime_ideal x)) (U.prime_ideal x).ne_zero
    (Ideal.isPrime_of_prime (U.prime_ideal y)) (U.prime_ideal y).ne_zero (U.separated.ne hne)

theorem coprime_band (i : α) :
    Pairwise (fun x y => IsCoprime (U.ideal (U.index i x)) (U.ideal (U.index i y))) :=
  fun _ _ h => U.coprime (fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2))

theorem distinct {i j : α} (h : i ≠ j) (x : ↥(U.P i)) (y : ↥(U.P j)) :
    U.index i x ≠ U.index j y := fun e => h (congrArg Sigma.fst e)

abbrev single (x : U.Label) : Fintype (𝓞 K ⧸ U.ideal x) :=
  @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff _).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr (U.prime_ideal x).ne_zero))

def site (e : Coordinates K) (i : α) (n : 𝓞 K) (x : ↥(cube e H)) : ℝ :=
  (orderedMass (U.P i) 1 (n + x.val)).re - 1

theorem site_eq [∀ x, Fintype (𝓞 K ⧸ U.ideal x)] (e : Coordinates K) (i : α) :
    U.site e i = bandSite U.ideal (fun x : ↥(cube e H) => -x.val)
      (U.index i) (bandWeights (U.P i)) := by
  funext n x
  have h := congrArg Complex.re (bandSite_ordered U.ideal (U.index i) (fun _ => rfl)
    (U.present i) (U.prime i) (fun y : ↥(cube e H) => y.val) n x)
  simp only [Complex.ofReal_re,Complex.sub_re,Complex.one_re] at h
  exact h.symm

theorem cap [∀ x, Fintype (𝓞 K ⧸ U.ideal x)] (i : α) (x : ↥(U.P i)) :
    bandWeights (U.P i) x * Fintype.card (𝓞 K ⧸ U.ideal (U.index i x)) ≤ (U.V i)⁻¹ :=
  (bandWeights_cap U.ideal (U.index i) (fun _ => rfl) (U.prime i) x).le

def publicTop (H : ℕ) (T : Finset (𝓞 K)) :=
  exposedLevel (Ideal.span {(H : 𝓞 K)}) (fun y : ↥T => Ideal.span {y.val})

def publicOne (j : α) :=
  exposedLevel (Ideal.span {(H : 𝓞 K)}) (fun y => U.ideal (U.index j y))

def publicAll :=
  exposedLevel (Ideal.span {(H : 𝓞 K)}) U.ideal

theorem publicTop_coprime (x : U.Label) : IsCoprime (publicTop H T) (U.ideal x) :=
  exposedLevel_coprime _ _ (U.side x.1 x.2.val x.2.property)
    (fun y => (U.top x.1 x.2.val x.2.property y.val y.property).symm)

theorem publicOne_coprime {i j : α} (h : i ≠ j) (x : ↥(U.P i)) :
    IsCoprime (U.publicOne j) (U.ideal (U.index i x)) :=
  exposedLevel_coprime _ _ (U.side i x.val x.property) (fun y =>
    U.coprime (U.distinct h.symm y x))

theorem publicAll_coprime [Fintype α] {y : 𝓞 K} (hy : y ∈ T)
    (h : IsCoprime (Ideal.span {(H : 𝓞 K)}) (Ideal.span {y})) :
    IsCoprime U.publicAll (Ideal.span {y}) :=
  exposedLevel_coprime _ _ h (fun x => U.top x.1 x.2.val x.2.property y hy)

theorem publicTop_finite (hH : 0 < H)
    [∀ y : ↥T, Fintype (𝓞 K ⧸ Ideal.span ({y.val} : Set (𝓞 K)))] :
    Finite (𝓞 K ⧸ publicTop H T) := by
  have : Finite (ModRing K H) := modRing_finite K hH
  exact exposedLevel_finite _ _

theorem publicOne_finite (hH : 0 < H) (j : α) : Finite (𝓞 K ⧸ U.publicOne j) := by
  have : Finite (ModRing K H) := modRing_finite K hH
  let _ := U.single
  exact exposedLevel_finite _ _

theorem publicAll_finite [Fintype α] (hH : 0 < H) : Finite (𝓞 K ⧸ U.publicAll) := by
  have : Finite (ModRing K H) := modRing_finite K hH
  let _ := U.single
  exact exposedLevel_finite _ _

theorem publicAll_le (i : α) (x : ↥(U.P i)) : U.publicAll ≤ U.ideal (U.index i x) :=
  exposedLevel_right _ _ _

end AuxiliaryBands
end SarnakK.OrdinaryLaw
