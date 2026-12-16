module

public import SarnakK.CharBridgeRecKai
public import SarnakK.CharBridgeRecScore

/-! # Embedding cubes of a sparse set into the Mangoldt moment -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {G : Type} [AddCommGroup G] {B E : Finset G} {m : ℕ}

abbrev Cubes (B E : Finset G) (m : ℕ) :=
  Σ y : Fin m → ↥B, ↥(origins E (fun i => (y i).val))

theorem census_card (B E : Finset G) (m : ℕ) :
    census B E m = (Fintype.card (Cubes B E m) : ℝ) := by
  simp [census,Cubes,Fintype.card_sigma]

def place (h : E ⊆ B) (z : Cubes B E m) : ↥B × (Fin m → ↥B) :=
  (⟨z.2.val,h (origins_subset _ _ z.2.property)⟩,
   fun i => ⟨z.2.val+(z.1 i).val,h
     (by simpa using (mem_origins _ _ _).mp z.2.property {i})⟩)

theorem place_injective (h : E ⊆ B) : Function.Injective (place (m := m) h) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ he
  have he₁ : x.val = y.val := congrArg (fun a => a.1.val) he
  have he₂ : v = w := by
    funext i
    have he' : x.val + (v i).val = y.val + (w i).val :=
      congrArg (fun a => (a.2 i).val) he
    rw [he₁] at he'
    exact Subtype.ext (add_left_cancel he')
  subst w
  rw [show x = y from Subtype.ext he₁]

theorem place_vertex (h : E ⊆ B) (z : Cubes B E m) (s : Finset (Fin m)) :
    cubeVertex B m (place h z) s ∈ E := by
  simp only [cubeVertex,place,add_sub_cancel_left]
  exact (mem_origins _ _ _).mp z.2.property s

theorem census_weighted (h : E ⊆ B) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    {l : ℝ} (hl : 0 ≤ l) (he : ∀ x ∈ E, l ≤ f x) (m : ℕ) :
    l^(2^m) * census B E m ≤
      ∑ x ∈ cubesIn B m, ∏ v, f (cubeVertex B m x v) := by
  have h₀ : l^(2^m) * census B E m = ∑ _ : Cubes B E m, l^(2^m) := by
    rw [census_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  rw [h₀]
  refine Finset.sum_le_sum_of_injOn (place h) (place_injective h).injOn ?_ ?_ ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun s => h (place_vertex h y s)⟩
  · intro z _
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hl)
        (fun v _ => he _ (place_vertex h z v))
  · exact fun _ _ _ => Finset.prod_nonneg (fun _ _ => hf _)

open PrimeClasses

theorem kai_score (hk : QuantitativeKai e) (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ R : ℝ, 2^i ≤ R →
      ∀ E ⊆ centredBox e R, ∀ l : ℝ, 0 ≤ l → (∀ x ∈ E, l ≤ principalMangoldt x) →
        score (centredBox e R) E l m ≤ C := by
  obtain ⟨C,hC,h⟩ := weighted_cubes hk m hm
  refine ⟨⌈C⌉₊,Nat.ceil_pos.mpr hC,?_⟩
  filter_upwards [h] with i hi
  intro R hR E he l hl hp
  have hB : 0 < ((centredBox e R).card:ℝ) := by rw [centredBox_card]; positivity
  refine (div_le_iff₀ (pow_pos hB _)).mpr ?_
  exact (census_weighted he _ (mangoldt_nonneg K) hl hp m).trans
    ((hi R hR).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)))

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport