module

public import SarnakK.SignBridgeEmbed
public import SarnakK.SignBridgeBoxes
public import SarnakK.SignBridgeAtoms

/-!
# Writing a marked difference in the four-family Gram list

A representation of the unmarked harmonic coordinates by local real
words is enough. Subtracting and marking the test inserts the actual
auxiliary site row. No further compression of the marked words is
required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw Hecke
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {H : ℕ} {A T P Ω : Finset (𝓞 K)} {z : ModRing K H} {s : ℝ}
local notation "Test" => (𝓞 K → ℂ)

def Written (e : Coordinates K) (H : ℕ) (A : Finset (𝓞 K)) (z : ModRing K H) (s : ℝ)
    (X : Test) (F : 𝓞 K → ↥(cube e H) → ℝ) : Prop :=
  (∀ n, X n ≠ 0 → ∃ i ∈ alignedClass H A z, ∃ x ∈ cube e H, i+x = n) ∧
  ∀ i ∈ alignedClass H A z, ∀ x : ↥(cube e H),
    (X (i+x.val)).re * Real.sqrt (OrdinaryLaw.mass (i+x.val)) / OrdinaryLaw.mass (i+x.val) =
      s * F i x

variable {X : 𝓞 K → ℂ} {F : 𝓞 K → ↥(cube e H) → ℝ}

theorem Written.project_eq (h : Written e H A z s X F) (j : Addresses e H A z Ω) :
    project Ω X = j.lift (alignedVector e H A z s F) := by
  ext n
  change _ = write j.place (alignedVector e H A z s F) n
  by_cases hn : ∃ i, j.place i = n
  · obtain ⟨i,rfl⟩ := hn
    rw [write_inside]
    exact h.2 i.1.val i.1.property i.2
  have hx : X n.val = 0 := by
    by_contra he
    obtain ⟨i,hi,x,hx,he'⟩ := h.1 _ he
    exact hn ⟨(⟨i,hi⟩,⟨x,hx⟩),Subtype.ext he'⟩
  rw [write_outside _ _ _ hn]
  change (X n.val).re * Real.sqrt (OrdinaryLaw.mass n.val) / OrdinaryLaw.mass n.val = _
  simp [hx]

theorem Written.marked {α : Type} (h : Written e H A z s X F)
    (hr : ∀ n, (X n).im = 0) (V : AuxiliaryBands α H T) (i : α) :
    Written e H A z s (orderedMass (V.P i) 1 * X - X) (V.site e i * F) := by
  constructor
  · intro n hn
    exact h.1 n (fun hz => hn (by simp [hz]))
  intro n hn x
  simp only [Pi.sub_apply,Pi.mul_apply,Complex.sub_re,Complex.mul_re,hr,mul_zero,sub_zero,
    AuxiliaryBands.site]
  rw [← sub_one_mul, mul_assoc,mul_div_assoc,h.2 n hn x]
  ring

variable {k p : ℕ} {Z : GramBoxes e p k} {B r : ℝ}

structure Layout (Z : GramBoxes e p k) (r B : ℝ) (Ω : Finset (𝓞 K)) where
  z : ∀ a, ModRing K (2^Z.m a)
  s : Fin 4 → ℝ
  scale : ∀ a, (s a)^2 * ((Z.A a r).card + Z.W a r) ≤ B
  sites : ∀ a, Addresses e (2^Z.m a) (Z.A a r) (z a) Ω

namespace Layout
variable (Y : Layout Z r B Ω)

def placement (T : Finset (𝓞 K)) : Z.Placement T r B ↥Ω where
  z := Y.z
  s := Y.s
  scale := Y.scale
  L a := (Y.sites a).lift
  R := multiplier Ω T
  act a := (Y.sites a).act T

def contains (a : Fin 4) (X : Test) : Prop :=
  ∃ F, Written e (2^Z.m a) (Z.A a r) (Y.z a) (Y.s a) X F ∧
    ∀ n ∈ alignedClass (2^Z.m a) (Z.A a r) (Y.z a), F n ∈ Z.S a

theorem gram {α : Type} (V : ∀ a, AuxiliaryBands α (2^Z.m a) T) (i : α)
    {D : Set Test} {u c : ℝ} {a : Fin 4} (hc : u ≤ c) (hp : P = (V a).P i)
    (hr : ∀ X ∈ D, ∀ n, (X n).im = 0) (h : ∀ X ∈ D, Y.contains a X) :
    GramAtoms Ω T P D u c (fun t => (Y.placement T).families V t i) := by
  subst P
  refine ⟨a,1,zero_le_one,by rwa [one_mul],?_⟩
  intro X hx
  obtain ⟨F,hF,hmem⟩ := h X hx
  refine .atom ⟨F,hmem,?_⟩
  exact congrArg (multiplier Ω T) ((hF.marked (hr X hx) (V a) i).project_eq (Y.sites a))

end Layout
end SarnakK.WeightedDescent.Harmonic
