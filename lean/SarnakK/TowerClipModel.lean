module

public import SarnakK.TowerClipped

/-!
# Coding a clipped dictionary without losing polynomial entropy
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

open WeightedDescent.Harmonic
variable {k r h : ℕ}


theorem CutModel.clipped_model (model : CutModel e S) (r : ℕ) :
    CutModel e (clipped S r) := by
  have hu := clipped_unit (k := r) model.unit
  refine ⟨clipped_affine model.affine,hu,?_,?_⟩
  · obtain ⟨g,hg,h⟩ := model.active
    exact ⟨g,clipped_in hg,h⟩
  obtain ⟨m,hm⟩ := model.codes
  refine ⟨m+maskDegree dK*r,?_⟩
  filter_upwards [hm,eventually_ge_atTop 2] with h hc hh
  obtain ⟨J,hJ,hcard,w,hw⟩ := hc
  let _ := hJ
  let T := J × (Fin r → ↥(cutTraces e h))
  have hT : Fintype.card T ≤ h^(m+maskDegree dK*r) := by
    simp only [T,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,pow_mul]
    exact Nat.mul_le_mul hcard (Nat.pow_le_pow_left (cutTraces_polynomial e hh) r)
  have hd (a : T) : ∃ f : AdmissibleTests (clipped S r),
      ∀ v : ↥(cube e h), cutLabel e h (w a.1).val a.2 v = f.val v.val := by
    obtain ⟨g,hg,hg'⟩ := cutLabel_mem (w a.1).property.1 a.2
    exact ⟨⟨g,hg,hu g hg⟩,hg'⟩
  choose f hf using hd
  refine ⟨T,inferInstance,hT,f,?_⟩
  rintro ⟨u,⟨g,hg,q,hq⟩,hu'⟩
  obtain ⟨j,hj⟩ := hw ⟨g,hg,model.unit g hg⟩
  let a : T := (j,fun i => traceName e h (q i))
  refine ⟨a,?_⟩
  intro x hx
  change ‖u x - (f a).val x‖ ≤ _
  rw [← hf a ⟨x,hx⟩]
  simp only [hq,a,cutLabel,traceName,mem_cutTrace]
  split
  · exact hj _ hx
  simp

end SarnakK.PrimeTransfer
