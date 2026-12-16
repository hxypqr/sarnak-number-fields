module

public import SarnakK.RaisingBridgePreimage
public import SarnakK.RaisingBridgeMeshDensity
public import SarnakK.RaisingBridgeScaledCounts

/-!
# The local hypotheses and geometry of the annular lift

The slice dictionary consists of restrictions of translated lower
atoms, with the actual residue displacement. Its definition does
not mention a net, a choice of rounded input, or an entropy code.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

variable (e : Coordinates K) {h N : ℕ} (P : Finset (𝓞 K)) (M : ℝ)

abbrev cubePoints (N : ℕ) (v : ↥(cube e N)) := v.val

abbrev cubeClasses (N : ℕ) := primeClasses P (cubePoints e N)

def rowAtoms (hh : 0 < h) (N : ℕ) (U : Set (↥(cube e h) → ℂ))
    (d : ↥P) (r : PrimeAlphabet P d) : Set (Slice (cubeClasses e P N) d r → ℂ) :=
  {f | ∃ a, ∃ j : ↥(tiles e (M+1)), ∃ b ∈ U,
    tilePiece e hh (sliceShift P (cubePoints e N) d r) a j b = f}

def RowApproximation (hh : 0 < h)
    (U : Set (↥(cube e h) → ℂ)) (B : Set (↥(cube e N) → ℂ)) (t : ℝ) : Prop :=
  DirectionalApproximation (cubeClasses e P N) (fun d => primeWeight P d.val)
    (rowAtoms e P M hh N U) B t

variable {e P M} {L L' Y C C' δ δ' A D Z : ℝ}
    (G : AnnulusGrid e L Y h C δ) (G' : AnnulusGrid e L' Y N C' δ')

structure AnnularFrame [∀ d, Fintype (PrimeAlphabet P d)]
    (G : AnnulusGrid e L Y h C δ) (G' : AnnulusGrid e L' Y N C' δ')
    (M A D Z : ℝ) : Prop where
  diameter : ∀ d : ↥P, ∀ v w : ↥(cube e N), d.val ∣ v.val - w.val →
    quotient d.val (v.val - w.val) ∈ centredBox e (M*h)
  push : ∀ d : ↥P, ∀ j u, ∃ x v, G'.toGrid.site x v = d.val * G.toGrid.site j u
  counts : BlockCounts (cubeClasses e P N) A D
  density : ProductDensity (fun x : GridSet K L' Y => gridProb x)
    (fun d : ↥P => fun x => latticeClass d.val (-((N : 𝓞 K)*x.val)))
    (uniformResidue (PrimeAlphabet P)) Z

theorem primeAlphabetFintype (hP : ∀ p ∈ P, Prime (Ideal.span {p})) :
    Nonempty (∀ d, Fintype (PrimeAlphabet P d)) := by
  refine ⟨fun d => ?_⟩
  exact @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff (Ideal.span {d.val})).mp
    (mt Ideal.absNorm_eq_zero_iff.mp (hP d.val d.property).ne_zero))

set_option maxHeartbeats 1200000 in
theorem annular_frames (e : Coordinates K) {L a C' : ℝ}
    (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2) (hC' : 0 < C') :
    ∃ M c Z : ℝ, 0 < M ∧ 0 < c ∧ 0 < Z ∧
    ∃ n₀ : ℕ, ∀ᶠ Y : ℝ in atTop, ∀ {n h : ℕ} {C δ δ' : ℝ}, n₀ ≤ n →
      ∀ (G : AnnulusGrid e L Y h C δ) (G' : AnnulusGrid e (a^3*L) Y (n*h) C' δ')
        (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)],
      (∀ p ∈ P, Prime (Ideal.span {p})) →
      Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P →
      P ⊆ annulus K a n →
      (∀ d : ↥P, ((n*h : ℕ) : 𝓞 K) ∉ Ideal.span {d.val}) →
      (∏ d : ↥P, OrdinaryLaw.mass d.val) ≤ Y ^ dK →
      AnnularFrame (P := P) G G' M ((4*(n:ℝ)/h)^dK+c) (2^dK+c) Z := by
  obtain ⟨M,hM,hd⟩ := row_diameter e
  obtain ⟨c,hc,hct⟩ := eventual_scaled_counts e
  obtain ⟨Z,hZ,hden⟩ := eventual_grid_density e hC'
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (hct.and (eventually_gt_atTop (0 : ℕ)))
  refine ⟨M,c,Z,hM,hc,hZ,n₀,?_⟩
  filter_upwards [hden,tight_grid_push e hL ha] with Y hden' hpush
  intro n h C δ δ' hn G G' P _ hp hi hsub hmesh hprod
  have h₂ := Finset.Subset.trans hsub
    (annulus_widen (zero_lt_one.trans ha) ha₂ (Nat.cast_nonneg _))
  obtain ⟨hct',hn'⟩ := hn₀ _ hn
  refine ⟨?_,fun d => hpush G G' _ (hsub d.property),
    hct' G.side P hp hi h₂,hden' G' P hp hi hmesh hprod⟩
  intro d
  exact hd hn' (prime_sign (hp d.val d.property)).1
    (fun φ => (mem_annulus.mp (h₂ d.property) φ).1)

end SarnakK.PrimeTransfer
