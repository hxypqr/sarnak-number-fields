module

public import SarnakK.SignBridgeGraphPeriods
public import SarnakK.SignBridgeGraphObservers
public import SarnakK.SignBridgeGraphTrajectories
public import SarnakK.SignBridgeGraphBudget
public import SarnakK.SignBridgeGraphHeight

/-!
# Uniform codes for all periodic, cut polynomial nilsequence families
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

theorem decompose (f : AdmissibleTests (modelWords e p s D)) :
    ∃ (ψ : ↥(periodic K D)) (F : Observers p) (g : Orbit e p.dim s),
      ∀ x, f.val x = ψ.val x * F.val (g.val x) := by
  obtain ⟨ψ,hψ,F,g,hF,hg,he⟩ := f.property.1
  exact ⟨⟨_,hψ⟩,⟨_,hF⟩,⟨_,hg⟩,fun x => congrFun he x⟩

theorem product_error {z w x y : ℂ} (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖z*x-w*y‖ ≤ ‖z-w‖ + ‖x-y‖ := by
  rw [show z*x-w*y = (z-w)*x + w*(x-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx)
    (mul_le_of_le_one_left (norm_nonneg _) hw)

set_option maxHeartbeats 2300000 in
theorem height_cover (e : Coordinates K) (r s : ℕ) : HeightCover e r s := by
  obtain ⟨u,hu⟩ := orbit_bound (basisTerms e s) r s
  obtain ⟨a,ha⟩ := unit_names (Space r) 9
  obtain ⟨b,hb⟩ := unit_names ℂ 9
  obtain ⟨c,hc⟩ := unit_names (Coefficients e r s) (u+9)
  obtain ⟨m,hm⟩ := name_budget a b c dK (maskDegree dK)
  obtain ⟨H,hH⟩ := eventually_atTop.mp (hu.and hc)
  refine ⟨m,1,?_⟩
  filter_upwards [ha,hb,hm,eventually_ge_atTop H,eventually_ge_atTop 3]
    with D ht hz hsize h₁ hD
  intro h hh p M hr hM k hk
  rw [pow_one] at hh
  obtain ⟨⟨hh',hcost⟩,hnet⟩ := hH h (h₁.trans hh)
  subst r
  have hd : 1 ≤ D := by omega
  obtain ⟨U,iu,hU,q,hq⟩ := periodic_names K hd hz
  obtain ⟨V,iv,hV,n,hn⟩ := observer_names hM hd ht hz
  obtain ⟨W,iw,hW,w,hw⟩ := orbit_names hM le_rfl hh' (hcost D hh) hnet
  let _ := iu
  let _ := iv
  let _ := iw
  choose ψ F g he using (decompose (e := e) (p := p) (s := s) (D := D))
  let name (f : AdmissibleTests (modelWords e p s D)) :=
    (q (ψ f),n (F f),w (g f))
  have hcard : Fintype.card (U × V × W) ≤ h^(1+b*D^dK+(b*D^a+c)) := by
    rw [Fintype.card_prod,Fintype.card_prod,pow_add h _ (b*D^a+c),pow_add h (b*D^a)]
    exact Nat.mul_le_mul (hU.trans (Nat.pow_le_pow_left hh _))
      (Nat.mul_le_mul (hV.trans (Nat.pow_le_pow_left hh _)) hW)
  refine name_cuts (by omega : 2 ≤ h) (by positivity) model_affine model_unit
    (hsize k hk) hcard name ?_
  intro f f' heq x hx
  obtain ⟨hψ,hF,hg⟩ := (show q (ψ f) = q (ψ f') ∧ n (F f) = n (F f') ∧
      w (g f) = w (g f') by simpa only [name,Prod.mk.injEq] using heq)
  rw [he,he]
  refine (product_error ((ψ f').property.1 x) ((F f).property.unit _)).trans
    (le_trans (add_le_add (hq _ _ hψ x) ?_) (name_error hD hh))
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((F f').val ((g f).val x)) _).trans
    (add_le_add (hn _ _ hF _) (hw _ _ hg (F f').property x hx))

end SarnakK.PrimeTransfer.MarkGraph
