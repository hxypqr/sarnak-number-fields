module

public import SarnakK.RaisingBridgeLate
public import SarnakK.HeckeBridgeCutCover

/-!
# Residue-slice words with affine cuts

A clipped piece of a lower wave is a wave evaluated in the quotient
coordinate, restricted by at most two extra half-spaces per field
coordinate. This removes table addresses from the one-cube problem.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


structure CutModel (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop where
  affine : AffineStable S
  unit : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1
  active : ∃ g ∈ S, ∃ x, g x ≠ 0
  codes : ∃ m : ℕ, CubeCodes e S m

def cutRows (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ) (P : Finset (𝓞 K)) (N : ℕ)
    (d : ↥P) (r : PrimeAlphabet P d) : Set (Slice (cubeClasses e P N) d r → ℂ) :=
  {u | ∃ f, CutWord S k f ∧ u = f ∘ sliceShift P (cubePoints e N) d r}

def CutApproximation (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k l : ℕ)
    (P : Finset (𝓞 K)) (N : ℕ) (t : ℝ) : Prop :=
  DirectionalApproximation (cubeClasses e P N) (fun d => primeWeight P d.val)
    (cutRows e S k P N) (cutWords e S l N) t

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {P : Finset (𝓞 K)}
    {k l N : ℕ} {t : ℝ}

theorem CutApproximation.rows (h : CutApproximation e S (k+2*dK) l P N t)
    (hs : AffineStable S) {n : ℕ} (hn : 0 < n) (M : ℝ) :
    RowApproximation e P M hn (cutWords e S k n) (cutWords e S l N) t := by
  intro f hf
  refine h f fun d r => (hf d r).mono ?_
  rintro _ ⟨a,j,b,hb,rfl⟩
  exact tilePiece_cut e hn hs _ a j hb

theorem CutModel.cut_active (m : CutModel e S) (v : ↥(cube e N)) :
    ∃ b ∈ cutWords e S k N, b v ≠ 0 := by
  obtain ⟨g,hg,x,hx⟩ := m.active
  have hc : (fun _ : 𝓞 K => -g x) ∈ S := by
    simpa only [zero_mul,add_zero] using m.affine 0 x g hg
  refine ⟨fun _ => -g x,⟨fun _ => -g x,⟨_,hc,fun _ => (0,0),?_⟩,fun _ => rfl⟩,neg_ne_zero.mpr hx⟩
  intro y
  simp [cutAt]

theorem CutModel.cover (m : CutModel e S) (k : ℕ) :
    ∃ r : ℕ, ∀ {ρ : ℝ}, 0 < ρ → ∀ᶠ h : ℕ in atTop, HasSignedCover (cutWords e S k h) h r ρ := by
  obtain ⟨s,hc⟩ := m.codes
  refine ⟨s+maskDegree dK*k+1,?_⟩
  intro ρ hρ
  have ht : Tendsto (fun h : ℕ => (h : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  filter_upwards [hc.cut m.affine m.unit k,(tendsto_order.mp ht).2 ρ hρ] with h hn hle
  exact HasSignedCover.weaken hn hle.le

def RoundedLift.enlarge {X Y : 𝓞 K → ℂ} {ε G G' : ℝ}
    (W : RoundedLift P X Y ε G) (hG : 0 ≤ G) (hg : G ≤ G') :
    RoundedLift P X Y ε G' :=
  { W with
    output := W.output.trans (pow_le_pow_left₀ hG hg _)
    pulls := fun p hp => (W.pulls p hp).trans (pow_le_pow_left₀ hG hg _) }

end SarnakK.PrimeTransfer
