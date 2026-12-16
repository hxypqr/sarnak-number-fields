module

public import SarnakK.HeckeBridgeNormalizeTest

/-!
# Undoing an affine normalization by polynomial extension on the full lattice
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


/-- The restriction of the three factors to the affine cube, recorded
on the whole integer lattice. This also records the restrictions needed
for estimates of the smooth and rational coefficients. -/
structure Restores (b : 𝓞 K) (q : ℕ) (a z : G) (ε γ : 𝓞 K → G) (g : 𝓞 K → H)
    (E R : 𝓞 K → G) (f : 𝓞 K → H) : Prop where
  left : ∀ t, E (b+(q:𝓞 K)*t) = a * ε t
  middle : ∀ t, f (b+(q:𝓞 K)*t) = g t
  right : ∀ t, R (b+(q:𝓞 K)*t) = γ t * z

variable {l ε γ : 𝓞 K → G} {g f : 𝓞 K → H} {b : 𝓞 K} {q : ℕ} {a z : G}

theorem restore_factors (hi : Inclusion T S ι) (h : HasGrades e S.paths)
    (ht : HasGrades e T.paths) (hc : ∀ x, (fun _ => x) ∈ S.paths)
    (hl : l ∈ S.paths) (hq : 0 < q)
    (he : ε ∈ S.paths) (hr : γ ∈ S.paths) (hg : g ∈ T.paths)
    (hd : ∀ t, renormalize l a z b q t = ε t * ι (g t) * γ t) :
    ∃ E ∈ S.paths, ∃ R ∈ S.paths, ∃ f ∈ T.paths,
      Restores b q a z ε γ g E R f ∧ ∀ n, l n = E n * ι (f n) * R n := by
  obtain ⟨_,_,_,h⟩ := h
  obtain ⟨_,_,_,ht⟩ := ht
  have hn : (q : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨E,hE,hE'⟩ := h.extend (S.paths.mul_mem (hc a) he) hn b
  obtain ⟨R,hR,hR'⟩ := h.extend (S.paths.mul_mem hr (hc z)) hn b
  obtain ⟨f,hf,hf'⟩ := ht.extend hg hn b
  refine ⟨E,hE,R,hR,f,hf,⟨hE',hf',hR'⟩,?_⟩
  suffices l = E * (ι ∘ f) * R from fun n => congrFun this n
  refine h.unique hl (S.paths.mul_mem (S.paths.mul_mem hE (hi.paths f hf)) hR) hn (b := b) ?_
  intro t
  rw [Pi.mul_apply,Pi.mul_apply,Function.comp_apply,hE',hR',hf',Pi.mul_apply,Pi.mul_apply,
    mul_assoc a (ε t),← mul_assoc _ (γ t) z,mul_assoc a,
    ← hd,renormalize]
  group

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
