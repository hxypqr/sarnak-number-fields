module

public import SarnakK.RaisingBridgeRestrict

/-!
# An annular grid restricted to a region

A region is a subset of the doubled address annulus of positive
relative cardinality. The sampling weight of the selected region has
a uniform positive lower bound, with no assumptions on its boundary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {e : Coordinates K} {J : Finset (𝓞 K)} {L Y C δ ρ : ℝ} {h : ℕ}

def meshInclusion (hJ : J ⊆ annulus K (2*L) Y) (j : ↥J) : GridSet K L Y :=
  ⟨j.val,hJ j.property⟩

theorem meshInclusion_injective (hJ : J ⊆ annulus K (2*L) Y) :
    Function.Injective (meshInclusion hJ) := fun _ _ h => Subtype.ext
    (congrArg (fun j : GridSet K L Y => j.val) h)

structure RegionGrid (e : Coordinates K) (J : Finset (𝓞 K)) (L Y : ℝ) (h : ℕ)
    (C δ ρ : ℝ) : Prop where
  full : AnnulusGrid e L Y h C δ
  sub : J ⊆ annulus K (2*L) Y
  pos : 0 < ρ
  lower : ρ ≤ retainedProb gridProb (meshInclusion sub)

theorem AnnulusGrid.region (G : AnnulusGrid e L Y h C δ) (hL : 0 < L)
    (hJ : J ⊆ annulus K (2*L) Y) {b : ℝ} (hb : 0 < b)
    (hcard : b * Y^dK ≤ (J.card : ℝ)) : RegionGrid e J L Y h C δ (b / ((2*L)^dK*C)) := by
  have hC := G.scale_pos.trans_le G.scale_upper
  have hY := G.large
  let w := ((2*L)*Y)⁻¹ ^ dK / C
  have hw (j : ↥J) : w ≤ gridProb (meshInclusion hJ j) :=
    (div_le_div_of_nonneg_left (by positivity) G.scale_pos G.scale_upper).trans
      (div_le_div_of_nonneg_right (gridWeight_bounds hL G.large (meshInclusion hJ j)).1
        G.scale_pos.le)
  refine ⟨G,hJ,by positivity,?_⟩
  calc
    _ = b*Y^dK*w := by
      unfold w
      rw [inv_pow,mul_pow (2*L) Y]
      field_simp
    _ ≤ (J.card : ℝ)*w := mul_le_mul_of_nonneg_right hcard (by unfold w; positivity)
    _ = ∑ _j : ↥J, w := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => hw j

variable (G : RegionGrid e J L Y h C δ ρ)

def RegionGrid.prob (j : ↥J) := restrictProb gridProb (meshInclusion G.sub) j
def RegionGrid.scale := gridScale K L Y * retainedProb gridProb (meshInclusion G.sub)

theorem RegionGrid.retained : 0 < retainedProb gridProb (meshInclusion G.sub) :=
  G.pos.trans_le G.lower

theorem RegionGrid.scale_upper : G.scale ≤ C := by
  have hu : retainedProb gridProb (meshInclusion G.sub) ≤ 1 :=
    (sum_at_embedding (meshInclusion_injective G.sub) gridProb
      (fun j => (G.full.prob_pos j).le)).trans_eq G.full.prob_sum
  exact (mul_le_of_le_one_right G.full.scale_pos.le hu).trans G.full.scale_upper

theorem RegionGrid.prob_pos (j : ↥J) : 0 < G.prob j :=
  div_pos (G.full.prob_pos _) G.retained

theorem RegionGrid.prob_sum : ∑ j, G.prob j = 1 := restrictProb_sum G.retained

def RegionGrid.toGrid : HarmonicGrid K ↥(cube e h) G.prob G.scale δ :=
  G.full.toGrid.restrict (meshInclusion_injective G.sub) G.retained

theorem RegionGrid.density {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {Z : ℝ} (hZ : 0 ≤ Z)
    (hd : ProductDensity (fun x : GridSet K L Y => gridProb x)
      (fun d : ↥P => fun x => latticeClass d.val (-((h : 𝓞 K)*x.val)))
      (uniformResidue (PrimeAlphabet P)) Z) :
    ProductDensity G.prob (fun d : ↥P => fun x => latticeClass d.val (-((h : 𝓞 K)*x.val)))
      (uniformResidue (PrimeAlphabet P)) (Z/ρ) :=
  hd.restrict (meshInclusion_injective G.sub) (fun x => (G.full.prob_pos x).le) G.pos hZ G.lower

end SarnakK.PrimeTransfer
