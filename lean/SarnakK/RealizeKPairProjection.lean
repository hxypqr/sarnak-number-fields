module

public import SarnakK.RealizeKPairHorizontal
public import SarnakK.RealizeKPairCode

/-!
# Polynomial alternatives for a rational subgroup of the pair

Either a projection is killed by an explicit horizontal polynomial,
or both projections are isomorphisms and the group graph has a code
in the uniformly bounded menu.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev KernelGrowth NumberField GraphLie Matrix
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p : Presentation}
    {M : Realization p} {s D b : ℕ} {j : Fin p.dim} {J : Subgroup (M.G × M.G)}

def projectionPower (r s b : ℕ) :=
  formPower r s (b * (r+r+1) * SmallKernel.exponent r)

structure Ready (r s D : ℕ) : Prop where
  two : 2 ≤ D
  degree : s+1 ≤ D
  card : (s+1)^(r+r) ≤ D
  threshold : sampleThreshold s ≤ D
  dim : r ≤ D
  interpolate : (integer_height (Fin r) s).choose ≤ D
  factorial : (r+1) * r.factorial ≤ D

open Filter in
theorem eventually_ready (r s : ℕ) : ∀ᶠ D in atTop, Ready r s D := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (s+1),
    eventually_ge_atTop ((s+1)^(r+r)),eventually_ge_atTop (sampleThreshold s),
    eventually_ge_atTop r,eventually_ge_atTop (integer_height (Fin r) s).choose,
    eventually_ge_atTop ((r+1) * r.factorial)] with D h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

def GraphOf (h : NilSize M s D) (J : Subgroup (M.G × M.G)) (B : ℕ) :=
  ∃ (c : GraphCode (Fin p.dim) B) (φ : M.G ≃* M.G),
    (∀ x y, (x,y) ∈ J ↔ φ y = x) ∧ Implements h φ (decode c) ∧
    (∃ Q, HasHeight Q B ∧ Implements h φ.symm Q)

theorem RationalPlane.alternative (e : Coordinates K) {h : NilSize M s D}
    (hp : RationalPlane h J (D^b)) (hb : 0 < b) (hd : Ready p.dim s D)
    (hj : ∀ i, i ≤ j) (hs : SingleCenter M j) (hf : Free M j J) :
    (∃ w : HorizontalForm M s (D^projectionPower p.dim s b), ∀ t : ↥J, w.value t.val.1 = 0) ∨
    (∃ w : HorizontalForm M s (D^projectionPower p.dim s b), ∀ t : ↥J, w.value t.val.2 = 0) ∨
    GraphOf h J (D^graphPower p.dim b) := by
  have hm : Good M s D := ⟨h,hd.two,hd.degree,hd.card⟩
  have ht : D ≤ (D^b)^(p.dim+p.dim+1) := (Nat.le_self_pow hb.ne' _).trans
    (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  obtain ⟨L,_,A,C,hB⟩ := hp.blocks
  have show_form (π : ↥J →* M.G) (Y : Matrix (Fin p.dim) L ℤ)
      (ha : ∀ i k, (Y i k).natAbs ≤ (D^b)^(p.dim+p.dim+1))
      (hr : ∀ x, (∃ t, π t = x) ↔ ∃ v, integerRows Y *ᵥ v = logarithm h x)
      (ho : ¬ Function.Surjective π) :
      ∃ w : HorizontalForm M s (D^projectionPower p.dim s b), ∀ t, w.value (π t) = 0 := by
    have he := projected_obstruction h π Y (hd.two.trans ht) (hd.dim.trans ht) ha hr ho
    rw [← pow_mul D b,← pow_mul] at he
    exact Obstruction.horizontal e hm hd.threshold hd.dim hd.interpolate he
  by_cases hl : OntoLeft J
  · by_cases hr : OntoRight J
    · exact Or.inr (Or.inr (hp.code (le_trans (by decide) hd.two) hd.factorial hj hs hl hr hf))
    right; left
    let π : ↥J →* M.G := (MonoidHom.snd M.G M.G).comp J.subtype
    apply show_form π C hB.right
    · intro y
      constructor
      · rintro ⟨t,rfl⟩
        obtain ⟨v,_,hv⟩ := (hB.range t.val.1 t.val.2).mp t.property
        exact ⟨v,hv⟩
      rintro ⟨v,hv⟩
      obtain ⟨x,hx⟩ := (logarithm h).surjective (integerRows A *ᵥ v)
      exact ⟨⟨(x,y),(hB.range _ _).mpr ⟨v,hx.symm,hv⟩⟩,rfl⟩
    intro he
    apply hr
    intro y
    obtain ⟨t,rfl⟩ := he y
    exact ⟨t.val.1,t.property⟩
  left
  let π : ↥J →* M.G := (MonoidHom.fst M.G M.G).comp J.subtype
  apply show_form π A hB.left
  · intro x
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨v,hv,_⟩ := (hB.range t.val.1 t.val.2).mp t.property
      exact ⟨v,hv⟩
    rintro ⟨v,hv⟩
    obtain ⟨y,hy⟩ := (logarithm h).surjective (integerRows C *ᵥ v)
    exact ⟨⟨(x,y),(hB.range _ _).mpr ⟨v,hv,hy.symm⟩⟩,rfl⟩
  intro he
  apply hl
  intro x
  obtain ⟨t,rfl⟩ := he x
  exact ⟨t.val.2,t.property⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
