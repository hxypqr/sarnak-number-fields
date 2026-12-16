module

public import SarnakK.LawEntropyResolved
public import SarnakK.LawEntropyRecode
public import SarnakK.PrefixBridgePublic

/-!
# Converting a fitted record to the prefix frame

The public period refines the seed modulus, every prefix label and
the dyadic alignment. The fit is reindexed on the prescribed cube
without changing the code, the envelope or the observation cost.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A G : EntropyState e R U} {Q : EntropyPublic A}

theorem EntropyRecord.rename {T : Finset (𝓞 K)} [t : ∀ j, Fintype (𝓞 K ⧸ principalRow T j)]
    {hn : ∀ j, principalRow T j ≠ ⊥} {δ : ℝ} (Z : EntropyRecord A G Q T hn δ)
    {T' : Finset (𝓞 K)} [t' : ∀ j, Fintype (𝓞 K ⧸ principalRow T' j)]
    (hn' : ∀ j, principalRow T' j ≠ ⊥) (hT : T = T')
    {ν : Measure (TimedOrbit K)} (hν : G.law = ν)
    {V : Type} [Fintype V] (v : V → 𝓞 K) (E : V ≃ G.V) (hv : ∀ x, G.site (E x) = v x) :
    Nonempty (PrefixFitData e ν T' v Q.W Q.ne hn' Z.Code δ Z.ε) := by
  subst T' ν
  have hinst := Subsingleton.elim t' t
  subst t'
  rw [show v = G.site ∘ E from (funext hv).symm]
  exact ⟨Z.data.recode E⟩

variable {H : EntropyHistory e R U} (C : EntropyLayout (EntropyHistory.start A) H)
    {B : Type} [Fintype B] {m : B → Ideal (𝓞 K)} (F : PrefixFrame C.slots.ideals m)
    (hc : C.Resolves) (hq : F.c ≤ A.q)
    (hw : ∀ x, F.W (Ideal.Quotient.mk F.c x) = A.value x)
    {ξ : ℝ} (lo : ∀ i, EntropySlice (H.state i) ξ)

def EntropyLayout.alignedPublic (j : C.slots.Tuple) (n : ℕ) :
    EntropyPublic (lo (C.baseIndex j)).state where
  q := prefixPublic F.c C.slots.period n
  ne := prefixPublic_ne F.hc F.period_ne n
  W := F.publicWeight n j
  refines := (le_inf (prefixPublic_start.trans hq) prefixPublic_cells).trans (hc () j)
  same x := by
    change F.publicWeight n j (Ideal.Quotient.mk _ x) = (H.state (C.baseIndex j)).value x
    rw [C.base_value]
    simp only [PrefixFrame.publicWeight,prefixUpperWeight,prefixCellWeight,
      Ideal.Quotient.factor_mk,hw]
    rfl

variable {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {A₀ : BallSupply K} (L : UpperBox e Ω R U A₀)

theorem EntropyLayout.top_data (j : C.slots.Tuple) (N k n : ℕ)
    {T : Finset (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    {hn : ∀ i, principalRow T i ≠ ⊥} {δ : ℝ}
    (Z : EntropyRecord (lo (C.baseIndex j)).state G
      (C.alignedPublic F hc hq hw lo j n) T hn δ)
    (hT : T = A₀.T N) (hν : G.law = (L.law (3*N*k) : Measure (TimedOrbit K)))
    (E : ↥(cube e (2^n)) ≃ G.V) (hv : ∀ x, G.site (E x) = x.val) :
    Nonempty (F.topData L N k n j Z.Code δ Z.ε) := by
  let _ := A₀.single N
  exact Z.rename (fun i => (A₀.bounds N i.val i.property).1.ne_zero)
    hT hν Subtype.val E hv

end SarnakK.OrdinaryLaw
