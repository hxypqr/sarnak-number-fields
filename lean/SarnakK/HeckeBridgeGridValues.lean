module

public import SarnakK.HeckeBridgePullGrid
public import SarnakK.HeckeBridgeTransport

/-!
# Coordinate growth from values on a short positive box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open OrdinaryLaw Malcev
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b p : 𝓞 K} {n h L : ℕ} {B R : ℝ} {f : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K

variable {I G : Type} [Fintype I] {X : G → I → ℝ} {g : 𝓞 K → G}

def GridValues (e : Coordinates K) (X : G → I → ℝ) (L : ℕ) (B : ℝ) (g : 𝓞 K → G) :=
  ∀ t, PositiveBox e L t → ‖X (g t)‖ ≤ B

def BoxValues (e : Coordinates K) (X : G → I → ℝ) (L : ℕ) (B : ℝ) (g : 𝓞 K → G) :=
  ∀ t, ‖rawTime e t‖ ≤ L → ‖X (g t)‖ ≤ B

def Profile (e : Coordinates K) (X : G → I → ℝ) (s : ℕ) (g : 𝓞 K → G) :=
  ∀ i, (Terms.monomials e s).Spans (fun t => X (g t) i)

theorem GridValues.box (hf : Profile e X d g) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (hb : 0 ≤ B) (hv : GridValues e X L B g) (hm : (m:ℝ) ≤ R*L) :
    BoxValues e X m (boxCost d dK R * B) g := by
  intro x hx
  have hn := pow_nonneg (growth_nonneg (d := d) hr) dK
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hn hb)).mpr (fun i => ?_)
  obtain ⟨f,hf',he⟩ := extends_real (hf i)
  have hs : Sampled d L B f := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := nodes_integral e hl y hy
    rw [he,← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (hv _ ht)
  have h := box_bound hf' hl hr hs (hx.trans hm)
  rw [he,Fintype.card_fin] at h
  simpa only [Real.norm_eq_abs,boxCost] using h

theorem BoxValues.grid (hv : BoxValues e X L B g) : GridValues e X L B g :=
  fun t ht => hv t ht.raw

variable [Group G]

def increment (e : Coordinates K) (g : 𝓞 K → G) (i : J) (t : 𝓞 K) :=
  g (t+timeBasis e i) * (g t)⁻¹

theorem increment_mem {U : Subgroup (𝓞 K → G)} (h : Bundle.HasGrades e U) (hg : g ∈ U)
    (i : J) : increment e g i ∈ U := by
  obtain ⟨_,_,_,h⟩ := h
  have hl := h.affine hg (timeBasis e i) 1
  simp only [one_mul,add_comm (timeBasis e i)] at hl
  exact U.mul_mem hl (U.inv_mem hg)

theorem box_step {t : 𝓞 K} (ht : PositiveBox e L t) (i : J) :
    PositiveBox e (L+1) (t+timeBasis e i) := by
  intro j
  obtain ⟨h,h'⟩ := ht j
  rw [map_add,Pi.add_apply,timeBasis,e.apply_symm_apply,Pi.single_apply]
  split <;> omega

theorem box_weaken {t : 𝓞 K} (ht : PositiveBox e L t) (hl : L ≤ m) :
    PositiveBox e m t := fun j => ⟨(ht j).1,(ht j).2.trans (Int.ofNat_le.mpr hl)⟩

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
