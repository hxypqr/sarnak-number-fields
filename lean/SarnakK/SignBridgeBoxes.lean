module

public import SarnakK.SignBridgeEntries
public import SarnakK.SignBridgeLimits

/-!
# The four lists of weighted words

Each list is specified by a dyadic side, a regular window and a test
class with a polynomial net. The placement of the four lists in a
common Euclidean space is chosen only after the radius is fixed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke WeightedDescent
open scoped Classical NumberField

structure GramBoxes {K : Type} [Field K] [NumberField K] (e : Coordinates K) (P k : ℕ) where
  m : Fin 4 → ℕ
  side : ∀ a, P ≤ 2^m a
  A : Fin 4 → ℝ → Finset (𝓞 K)
  W : Fin 4 → ℝ → ℝ
  reg : ∀ a, RegularWindows (A a) (W a)
  S : ∀ a, Set (↥(cube e (2^m a)) → ℝ)
  one : ∀ a, (S a).Nonempty
  bounded : ∀ a, ∀ F ∈ S a, ∀ x, |F x| ≤ 1
  J : Fin 4 → Type
  [finite : ∀ a, Fintype (J a)]
  [nonempty : ∀ a, Nonempty (J a)]
  D : ∀ a, J a → ↥(cube e (2^m a)) → ℂ
  net : ∀ a, WordNet (S a) (D a) (wordMesh P)
  count : ∀ a, (Fintype.card (J a) : ℝ) ≤ (P:ℝ)^k

namespace GramBoxes
variable {K α β : Type} [Field K] [NumberField K] {e : Coordinates K}
    {P k : ℕ} {T : Finset (𝓞 K)} {B X : ℝ}

structure Placement (Z : GramBoxes e P k) (T : Finset (𝓞 K)) (X B : ℝ)
    (β : Type) [Fintype β] where
  z : ∀ a, ModRing K (2^Z.m a)
  s : Fin 4 → ℝ
  scale : ∀ a, (s a)^2 * ((Z.A a X).card + Z.W a X) ≤ B
  L : ∀ a, EuclideanSpace ℝ (↥(alignedClass (2^Z.m a) (Z.A a X) (z a)) ×
    ↥(cube e (2^Z.m a))) →ₗᵢ[ℝ] EuclideanSpace ℝ β
  R : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β
  act : ∀ a t, R (L a t) = L a
    (weightMap (alignedWeight e (2^Z.m a) (Z.A a X) T (z a)) t)

variable [Fintype β] {Z : GramBoxes e P k} (Y : Z.Placement T X B β)
    (V : ∀ a, AuxiliaryBands α (2^Z.m a) T)

def Placement.frame (a : Fin 4) : AlignedGram K α β :=
  (V a).frame e (Z.S a) (Z.A a X) (Y.z a) (Y.s a) (Y.L a) Y.R
    (Y.act a) (Z.one a) (Z.bounded a)

def Placement.families (a : Fin 4) : α → Set (EuclideanSpace ℝ β) :=
  (Y.frame V a).family

theorem Placement.gram [Fintype α] (f : EuclideanSpace ℝ β) (w : α → ℝ)
    {δ M F τ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ a i, w i ≤ (V a).V i)
    (hm : ∀ a, ∑ i, (V a).V i ≤ M) (hf : ‖f‖^2 ≤ F)
    (he : ∀ a, (V a).Entries e (Z.S a) (Z.A a X) (Z.W a X) B δ)
    (hb : 4 * (1 * ((B + δ * M) * F)) < (∑ i, w i) * τ^2) :
    GramBounds Finset.univ (Y.families V) f τ := by
  have h (a : Fin 4) :=
    he a (Y.z a) (Y.s a) (Y.scale a) (Y.L a) Y.R (Y.act a) (Z.one a) (Z.bounded a)
  exact AlignedGram.gram (Y.frame V) Finset.univ f w (fun a => (V a).V) hB hδ zero_le_one hτ
    (fun i _ => hw i) (fun a i _ => ((V a).V_pos i).le)
    (fun a i _ => by rw [one_mul]; exact hv a i) hm hf
    (fun a i _ => (h a).1 i) (fun a i _ j _ => (h a).2 i j) hb

end GramBoxes
end SarnakK.OrdinaryLaw
