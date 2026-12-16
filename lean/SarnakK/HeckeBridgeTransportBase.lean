module

public import SarnakK.HeckeBridgeTransport
public import SarnakK.HeckeBridgeTransportChain

/-!
# Projected polynomial subgroups and the list of admissible base paths
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle
variable {e : Coordinates K} {P : Finset (𝓞 K)} {N : ℕ}
    {d : ↥P} {r : PrimeAlphabet P d}
    {S : Bundle K G B} {T : Bundle K H B}
    {ι : H →* G} {E R : 𝓞 K → G}
    {tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ)}
    {tests' : Set (↥(cube e N) → H ⧸ T.Γ → ℝ)}
    {F : ↥(cube e N) → G ⧸ S.Γ → ℝ}
local notation "W" => Slice (cubeClasses e P N) d r


open Transport

def image (T : Bundle K H B) : Subgroup (𝓞 K → B) where
  carrier := {x | T.Projected x}
  one_mem' := ⟨1,T.paths.one_mem,fun _ => T.φ.map_one⟩
  mul_mem' := by
    rintro x y ⟨f,hf,he⟩ ⟨g,hg,he'⟩
    exact ⟨f*g,T.paths.mul_mem hf hg,fun t => by simp only [Pi.mul_apply,map_mul,he,he']⟩
  inv_mem' := by
    rintro x ⟨f,hf,he⟩
    exact ⟨f⁻¹,T.paths.inv_mem hf,fun t => by simp only [Pi.inv_apply,map_inv,he]⟩

def rebase (T : Bundle K H B) (g : 𝓞 K → B) : Bundle K H B := { T with base := g }

def restrict (e : Coordinates K) (N : ℕ) (P : Finset (𝓞 K))
    (d : ↥P) (r : PrimeAlphabet P d) : (𝓞 K → B) →* (𝓞 K → B) where
  toFun f t := f (site (origin e N P d r) d.val t)
  map_mul' _ _ := rfl
  map_one' := rfl

omit [NumberField K] in
theorem project_mem {f : 𝓞 K → H} (hf : f ∈ T.paths) : T.φ ∘ f ∈ T.image :=
  ⟨f,hf,fun _ => rfl⟩

theorem image_stable (h : HasGrades e T.paths) :
    T.image.map (restrict e N P d r) ≤ T.image := by
  obtain ⟨_,_,_,h⟩ := h
  rintro _ ⟨a,⟨f,hf,he⟩,rfl⟩
  exact ⟨_,h.affine hf (origin e N P d r) d.val,fun t => he _⟩

variable {ε γ : 𝓞 K → G} {f : 𝓞 K → H} {s t w : Sizes (𝓞 K → B)}

theorem projected_decomposition (hi : Inclusion T S ι)
    (he : ε ∈ S.paths) (hr : γ ∈ S.paths) (hf : f ∈ T.paths)
    (hs : s.smooth (S.φ ∘ ε)) (hq : s.rational (S.φ ∘ γ))
    (hl : ∀ u, S.φ (ε u * ι (f u) * γ u) = S.base (site (origin e N P d r) d.val u)) :
    Admits S.image T.image s (restrict e N P d r S.base) ⟨S.φ ∘ ε,S.φ ∘ γ⟩ := by
  refine ⟨project_mem he,project_mem hr,hs,hq,?_⟩
  refine ⟨f,hf,?_⟩
  intro u
  change T.φ (f u) = (S.φ (ε u))⁻¹ * S.base (site (origin e N P d r) d.val u) * (S.φ (γ u))⁻¹
  rw [← hl,map_mul,map_mul,hi.projection,mul_assoc (S.φ (ε u)),inv_mul_cancel_left,mul_inv_cancel_right]

variable [∀ d, Fintype (PrimeAlphabet P d)] {m : ℕ} {ρ b : ℝ}

abbrev BaseList (S : Bundle K G B) (T : Bundle K H B) (e : Coordinates K) (P : Finset (𝓞 K))
    [∀ d, Fintype (PrimeAlphabet P d)] (N : ℕ) (s t w : Sizes (𝓞 K → B))
    (ρ b : ℝ) (m : ℕ) := Table ρ (restrict e N P) S.base (Admits S.image T.image s)
      (Admits T.image T.image w) (Admits ⊤ T.image t) m b

theorem base_list_of_chain {E : ℕ → Type} [∀ j, AddCommGroup (E j)]
    {s t : ℕ → Sizes (𝓞 K → B)} {F : ℕ → Subgroup (𝓞 K → B)}
    {m : ℕ → ℕ} {b : ℕ → ℝ} {n : ℕ}
    (c : Chain (E := E) (restrict e N P) ρ T.image F s t m b n)
    (hρ : 0 ≤ ρ) (h0 : F 0 = S.image) (hn : F n = T.image) (hx : S.Projected S.base) :
    Nonempty (BaseList S T e P N (s 0) (t n) (s n) ρ (spent m b n) (width m n)) := by
  have hf : S.base ∈ F 0 := by rw [h0]; exact hx
  have h := c.table hρ hf n le_rfl
  rwa [h0,hn] at h

theorem transport_base (z : BaseList S T e P N s t w ρ b m)
    (hs : ∀ x, t.smooth x → S.Projected x)
    (hr : ∀ x, t.rational x → S.Projected x)
    (he : ¬ z.exceptional d r)
    (hl : Admits S.image T.image s (restrict e N P d r S.base) ⟨S.φ ∘ ε,S.φ ∘ γ⟩) :
    ∃ i, Transported (T.rebase ((z.value i).modify S.base)) S d.val (origin e N P d r)
      ε γ (z.value i).left (z.value i).right := by
  obtain ⟨i,hi⟩ := z.cover d r he _ hl
  refine ⟨i,fun n => congrFun ((z.value i).reconstruct S.base) n,
    hs _ (z.good i).small,hr _ (z.good i).rat,?_,hi.right⟩
  have h := T.image.inv_mem hi.left
  rw [Pair.error_left] at h
  exact h

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
