module

public import SarnakK.LawEntropyTransport
public import SarnakK.RecordFit

/-!
# Signed lower dictionaries for the two row tests

On an actual hit the representative equals the chosen lift of the
site's own class. Consequently the signed dictionary can be fixed even
before the starting residue is known. Only its selected index depends
on the state. Values on the complement of the row cost nothing.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K V J L : Type} [Field K] [NumberField K]
    {P q : Ideal (𝓞 K)} {a : 𝓞 K} {v : V → 𝓞 K} {u : J → 𝓞 K}
local notation "Y" => TimedOrbit K

def signedRow (C : RowCover P a v u) (w : J → ℝ) (x : V) : ℝ :=
  weight .liouville a * w (C.index x)

def signedPick (e : Coordinates K) (C : RowCover P a v u) (D : Finset (J → ℝ))
    (g : Y → J → ℝ) (hmem : ∀ y, g y ∈ D) (y : Y) : ↥D :=
  ⟨g (messageState e C.nonzero C.ne C.rep y),hmem _⟩

theorem signedRow_bound (C : RowCover P a v u) (w : J → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (x : V) : |signedRow C w x| ≤ 1 := by
  rw [signedRow,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one .liouville _)).trans (hw _)

theorem signedPick_atom [Fintype J] [Fintype (𝓞 K ⧸ P)]
    (e : Coordinates K) (C : RowCover P a v u) (D : Finset (J → ℝ))
    (g : Y → J → ℝ) (hmem : ∀ y, g y ∈ D) (hg : Measurable g) (w : ↥D) :
    MeasurableSet {y | signedPick e C D g hmem y = w} := by
  let m := messageState e C.nonzero C.ne C.rep
  have he : {y | signedPick e C D g hmem y = w} = (g ∘ m) ⁻¹' {w.val} := by
    ext y
    exact Subtype.ext_iff
  rw [he]
  exact hg.comp (measurable_messageState e C.nonzero C.ne C.rep) (measurableSet_singleton _)

theorem signedPick_value (e : Coordinates K) (C : RowCover P a v u) (D : Finset (J → ℝ))
    (g : Y → J → ℝ) (hmem : ∀ y, g y ∈ D) (y : Y) :
    signedRow C (signedPick e C D g hmem y).val = coverWord e C g y := rfl

def principalHit (e : Coordinates K) (hP : P ≠ ⊥) (y : Y) (x : 𝓞 K) : ℝ :=
  if readIdeal e P hP y.2 + Ideal.Quotient.mk P x = 0 then Ideal.absNorm P else 0

def extraAt (e : Coordinates K) (p : L → Ideal (𝓞 K)) (hn : ∀ l, p l ≠ ⊥)
    (F : (∀ l, 𝓞 K ⧸ p l) → ℝ) (y : Y) (x : 𝓞 K) : ℝ :=
  F (fun l => readRows e p hn y l + Ideal.Quotient.mk (p l) x)

def rowBillWeight (e : Coordinates K) (hq : q ≠ ⊥) (p : L → Ideal (𝓞 K)) (hn : ∀ l, p l ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (hP : P ≠ ⊥) (F : (∀ l, 𝓞 K ⧸ p l) → ℝ)
    (v : V → 𝓞 K) (y : Y) (i : V) : ℝ :=
  W (readIdeal e q hq y.2 + Ideal.Quotient.mk q (v i)) *
    principalHit e hP y (v i) * extraAt e p hn F y (v i)

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

theorem TimedSamples.principalHit_product {S : Type} [Fintype S] {I : S → Type}
    (h : TimedSamples e Ω R l μ) (p : (Σ s, I s) → Ideal (𝓞 K))
    [∀ j, Fintype (𝓞 K ⧸ p j)]
    (hn : ∀ j, p j ≠ ⊥) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (d : ∀ s, I s) (hd : rowModulus p d ≠ ⊥) :
    ∀ᵐ y ∂unitMass μ, ∀ x : 𝓞 K,
      principalHit e hd y x = ∏ s, hit (fun i => (0 : 𝓞 K ⧸ p ⟨s,i⟩)) (d s)
        (readRows e p hn y ⟨s,d s⟩ + Ideal.Quotient.mk _ x) := by
  have hle (s) : rowModulus p d ≤ p ⟨s,d s⟩ := iInf_le _ s
  apply unitMass_ae
  filter_upwards [ae_all_iff.mpr (fun s => h.readIdeal_factor hd (hn ⟨s,d s⟩) (hle s))]
    with y hy x
  change rowMark p d (readIdeal e (rowModulus p d) hd y.2 + Ideal.Quotient.mk _ x) = _
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (readIdeal e (rowModulus p d) hd y.2)
  rw [← hb,← map_add,← product_hits p hp d (b + x)]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hs : Ideal.Quotient.mk (p ⟨s,d s⟩) b = readRows e p hn y ⟨s,d s⟩ := by
    rw [← Ideal.Quotient.factor_mk (hle s),hb]
    exact hy s
  rw [map_add,hs]

end SarnakK.OrdinaryLaw
