module

public import SarnakK.HeckeBridgeDenominator
public import SarnakK.HeckeBridgeSubstitute

/-!
# Rational trajectory arithmetic over integral affine substitutions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
open MvPolynomial

variable {m q d D r : ℕ} {I J : Type}
variable {G H : Type} [Group G] [Group H] {X : G → I → ℝ} {Y : H → J → ℝ}
variable {K : Type} [Field K] [NumberField K]

def MapBound (D d : ℕ) (X : G → I → ℝ) (Y : H → J → ℝ) (f : G → H) : Prop :=
  ∀ j, ∃ F, PolynomialBound D d F ∧ ∀ x, Y (f x) j = F (X x)

def Related (X : G → I → ℝ) (m q : ℕ) (a b : G) := ∀ i, Cong m q (X a i) (X b i)

structure Laws (D d : ℕ) (X : G → I → ℝ) : Prop where
  pos : 0 < D
  zero : ∀ i, X 1 i = 0
  inv : MapBound D d X X (fun a => a⁻¹)
  mul : ∀ i, ∃ F, PolynomialBound D d F ∧ ∀ x y, X (x*y) i = F (Sum.elim (X x) (X y))

def cost (D d q : ℕ) := D*q^d

def productCost (D d q r : ℕ) := cost D d (q*r)

theorem cost_pos (hD : 0 < D) (hq : 0 < q) : 0 < cost D d q := by unfold cost; positivity

theorem productCost_pos (hD : 0 < D) (hq : 0 < q) (hr : 0 < r) : 0 < productCost D d q r :=
  cost_pos hD (Nat.mul_pos hq hr)

variable {a b x y : G}

omit [Group G] in
theorem Related.enlarge (h : Related X m q a b) (hd : q ∣ r) : Related X m r a b :=
  fun i => (h i).enlarge hd

omit [Group G] [Group H] in
theorem MapBound.eval {f : G → H} (h : MapBound D d X Y f) (hab : Related X m q a b) :
    Related Y m (cost D d q) (f a) (f b) := by
  intro j
  obtain ⟨F,hF,he⟩ := h j
  rw [he,he]
  exact hF.congr hab

theorem Laws.inverse (l : Laws D d X) (hab : Related X m q a b) :
    Related X m (cost D d q) a⁻¹ b⁻¹ :=
  l.inv.eval hab

theorem Laws.product (l : Laws D d X) (hab : Related X m q a b) (hxy : Related X m r x y) :
    Related X m (productCost D d q r) (a*x) (b*y) := by
  intro i
  obtain ⟨F,hF,he⟩ := l.mul i
  rw [he,he]
  exact hF.congr (Cong.pair (hab.enlarge (dvd_mul_right _ _)) (hxy.enlarge (dvd_mul_left _ _)))

/-- Congruence preservation with one fixed denominator, simultaneously
for all moduli. -/
def RationalPath (X : G → I → ℝ) (q : ℕ) (γ : 𝓞 K → G) : Prop :=
  ∀ {m : ℕ} {a b : 𝓞 K}, reduceMod K m a = reduceMod K m b → Related X m q (γ a) (γ b)

namespace RationalPath
variable {γ τ : 𝓞 K → G}

omit [Group G] in
theorem of_polynomials (e : Coordinates K)
    (h : ∀ i, ∃ F, PolynomialBound q d F ∧ ∀ t, X (γ t) i = F (fun j => (e t j:ℝ))) :
    RationalPath X q γ := by
  intro m a b hab i
  obtain ⟨F,hF,he⟩ := h i
  rw [he,he]
  simpa only [one_pow,mul_one] using hF.congr (lattice_congr e hab)

omit [Group G] in
theorem affine (h : RationalPath X q γ) (a p : 𝓞 K) :
    RationalPath X q (fun t => γ (a+p*t)) := by
  intro m x y hxy
  exact h (by rw [map_add,map_add,map_mul,map_mul,hxy])

omit [Group G] [Group H] in
theorem map (h : RationalPath X q γ) {f : G → H} (hf : MapBound D d X Y f) :
    RationalPath Y (cost D d q) (f ∘ γ) :=
  fun hxy => hf.eval (h hxy)

theorem inverse (h : RationalPath X q γ) (l : Laws D d X) :
    RationalPath X (cost D d q) (fun t => (γ t)⁻¹) :=
  fun hxy => l.inverse (h hxy)

theorem product (h : RationalPath X q γ) (hτ : RationalPath X r τ) (l : Laws D d X) :
    RationalPath X (productCost D d q r) (fun t => γ t * τ t) :=
  fun hxy => l.product (h hxy) (hτ hxy)

end RationalPath
end Lifting
end SarnakK.PrimeTransfer.MarkWave
