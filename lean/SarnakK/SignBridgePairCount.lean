module

public import SarnakK.SignBridgeSeam
public import SarnakK.SignBridgeFibre
public import SarnakK.SignBridgeConvolution

/-!
# Counting pairs of lattice samples at one fixed torus difference
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {C E : Type} [AddCommGroup C] [AddCommGroup E]

def net (e : Coordinates K) (q : ℕ) (π : 𝓞 K →+ C) := fibre (cube e q) π 0

theorem mem_net {e : Coordinates K} {q : ℕ} {π : 𝓞 K →+ C} {x : 𝓞 K} :
    x ∈ net e q π ↔ x ∈ cube e q ∧ π x = 0 := Finset.mem_filter

theorem net_nonempty (e : Coordinates K) {q : ℕ} (hq : 0 < q) (π : 𝓞 K →+ C) :
    (net e q π).Nonempty :=
  ⟨0,mem_net.mpr ⟨(mem_cube_coords e _ _).mpr (fun i => by simp [hq]),map_zero π⟩⟩

def draw (e : Coordinates K) {q : ℕ} (hq : 0 < q) (π : 𝓞 K →+ C) : Law (ModRing K q) :=
  ⟨↥(net e q π),inferInstance,(net_nonempty e hq π).to_subtype,fun i => reduceMod K q i.val⟩

theorem draw_card (e : Coordinates K) {q : ℕ} (hq : 0 < q) (π : 𝓞 K →+ C) :
    Fintype.card (draw e hq π).Index = (net e q π).card :=
  Fintype.card_coe _

theorem draw_injective (e : Coordinates K) {q : ℕ} (hq : 0 < q) (π : 𝓞 K →+ C) :
    Function.Injective (draw e hq π).atIndex :=
  fun i j he => Subtype.ext (injective_cube e q (mem_net.mp i.property).1
    (mem_net.mp j.property).1 he)

theorem count_le {G A T : Type} [Fintype T] (θ : Law G) (t : G)
    (B : Finset A) (F : θ.Index → T → A)
    (hF : ∀ i r, F i r ∈ B)
    (hi : ∀ i j r s, θ.atIndex i = t → θ.atIndex j = t → F i r = F j s → i = j ∧ r = s) :
    fibreCount θ t * Fintype.card T ≤ B.card := by
  rw [fibreCount,← Finset.card_univ,← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun z => F z.1 z.2) (fun z _ => hF _ _) ?_
  intro x hx y hy he
  have h := hi x.1 y.1 x.2 y.2 (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
    (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2 he
  exact Prod.ext h.1 h.2

theorem draw_pair_count (e : Coordinates K) {q D : ℕ} (hq : 0 < q)
    (π : 𝓞 K →+ C) (σ : 𝓞 K →+ E) [Fintype C] [Fintype E]
    (s : C × E → 𝓞 K) (hs : ∀ r i, (e (s r) i).natAbs ≤ D)
    (he : ∀ r, (π (s r),σ (s r)) = r) (t : ModRing K q) :
    fibreCount ((draw e hq π).pair (draw e hq σ) (·-·)) t * Fintype.card (C × E) ≤
      (q+4*D)^dK := by
  rw [← card_cube e]
  refine count_le _ _ _ (fun ij r => pack e D ij.1.val ij.2.val (s r))
    (fun ij r => pack_mem _ (mem_net.mp ij.1.property).1 (hs r)) ?_
  intro ij kl r u hi hk h
  obtain ⟨hx,hπ⟩ := mem_net.mp ij.1.property
  obtain ⟨hy,hσ⟩ := mem_net.mp ij.2.property
  obtain ⟨hx',hπ'⟩ := mem_net.mp kl.1.property
  obtain ⟨hy',hσ'⟩ := mem_net.mp kl.2.property
  obtain ⟨hd,ha⟩ := pack_eq hx hy hx' hy' (hs r) (hs u) (hi.trans hk.symm) h
  have hb : ij.2.val + s r = kl.2.val + s u := by
    linear_combination (norm := abel) ha - hd
  have h₁ := congrArg π ha
  have h₂ := congrArg σ hb
  rw [map_add,map_add,hπ,hπ',zero_add,zero_add] at h₁
  rw [map_add,map_add,hσ,hσ',zero_add,zero_add] at h₂
  have hr : r = u := (he r).symm.trans ((Prod.ext h₁ h₂).trans (he u))
  subst u
  exact ⟨Prod.ext (Subtype.ext (add_right_cancel ha)) (Subtype.ext (add_right_cancel hb)),rfl⟩

end SarnakK.DifferenceLaw
