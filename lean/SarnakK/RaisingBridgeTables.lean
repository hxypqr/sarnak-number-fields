module

public import SarnakK.RaisingBridgeOrigins
public import SarnakK.RaisingBridgePieces
public import SarnakK.RaisingBridgeRealization

/-!
# Encoding the sampled block starts by their lower dictionary tables

The prime alphabet is an actual ideal quotient paired with a finite
address table. The row chooses a quotient origin in its residue class,
then stores the offset and codes of the lower blocks used nearby.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    {h : ℕ} (hh : 0 < h) {T X V : Type}
    {P : Finset (𝓞 K)} {M H : ℝ}

abbrev PrimeAlphabet (P : Finset (𝓞 K)) (d : ↥P) := LatticeClass d.val

abbrev TableAlphabet (P : Finset (𝓞 K)) (h : ℕ) (M : ℝ) (T : Type) (_ : ↥P) :=
  TileMessage e h M T

def primeClasses (P : Finset (𝓞 K)) (z : V → 𝓞 K) (d : ↥P) (v : V) : PrimeAlphabet P d :=
  latticeClass d.val (z v)

def tableWords (P : Finset (𝓞 K)) (M : ℝ) (z : V → 𝓞 K)
    (f : T → ↥(cube e h) → ℂ) (hH : 0 ≤ H) (hf : ∀ j u, ‖f j u‖ ≤ H) :
    RowWords V (PrimeAlphabet P) (TableAlphabet e P h M T) H where
  q := primeClasses P z
  decode := fun d a v => tileDecode e hh f a.2 (rowDisplacement z d.val a.1 v)
  bound := fun _ _ _ => tileDecode_bound e hh f hH hf _ _

variable [Fintype X] [∀ d, Fintype (PrimeAlphabet P d)]
    {J : Finset (𝓞 K)} (b : ↥J → T) (z₀ : 𝓞 K) (y : X → 𝓞 K) (z : V → 𝓞 K)
    (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (h₁ : ∑ x, μ x = 1)
    (hne : P.Nonempty) (hP : ∀ p ∈ P, Prime (Ideal.span {p}))

def rowCenter (x : X) (d : ↥P) : 𝓞 K :=
  quotient d.val (y x + rowOrigin z d.val (latticeClass d.val (-y x))) - z₀

def tableLabels (M : ℝ) : LabelData X (PrimeAlphabet P) (TableAlphabet e P h M T) where
  p := μ
  w := fun d => primeWeight P d.val
  b := fun d x => latticeClass d.val (-y x)
  a := fun d x => tileMessage e hh M b (rowCenter z₀ y z x d)
  u := uniformResidue (PrimeAlphabet P)
  fallback := fun _ => (⟨position e h 0,tile_position e hh 0⟩, fun _ => none)
  hp := hμ
  hw := fun d => primeWeight_nonneg P d.val
  hu := by
    intro d v
    let _ : Nonempty (PrimeAlphabet P d) := ⟨v⟩
    unfold uniformResidue
    positivity
  pSum := h₁
  wSum := by
    rw [Finset.sum_coe_sort P (primeWeight P)]
    exact primeWeight_sum hne hP
  uSum := by
    intro d
    let _ : Nonempty (PrimeAlphabet P d) := ⟨latticeClass d.val 0⟩
    have hn : 0 < (Fintype.card (PrimeAlphabet P d) : ℝ) := by positivity
    unfold uniformResidue
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'

end SarnakK.PrimeTransfer
