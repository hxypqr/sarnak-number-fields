module

public import SarnakK.RealizeKPairSmooth
public import SarnakK.RealizeKPairRational

/-!
# Restored graph-subgroup factorization for a vertical pair

Every retained path lies in the original polynomial subgroup on
the full ring of integers. The rational path has common denominator
and congruence control for every modulus. Its value at zero is the
original lattice part and may be arbitrarily large.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D b L B B' : ℕ} {j : Fin p.dim}
    {g : 𝓞 K → M.G × M.G}

def Relation (e : Coordinates K) (M : Realization p) (j : Fin p.dim)
    (s L B : ℕ) (g : 𝓞 K → M.G × M.G) : Prop :=
  ∃ J : Subgroup (M.G × M.G),
    (∀ t, (M.law.axis j t,1) ∈ J → t = 0) ∧
    PlaneHeight B (Set.range fun x : ↥J => (square e M s).lieCoord (s*s) x.val) ∧
    ∃ ε ∈ (square e M s).paths, ∃ f ∈ (square e M s).paths, ∃ γ ∈ (square e M s).paths,
      ‖(square e M s).coord (ε 0)‖ ≤ 1 ∧ f 0 = 1 ∧ γ 0 ∈ M.lattice.prod M.lattice ∧
      (square e M s).smoothSteps L B ε ∧
      (∃ Q : ℕ, 0 < Q ∧ Q ≤ B ∧ RationalPath (square e M s).coord Q γ) ∧
      (∀ t, f t ∈ J) ∧ ∀ t, g t = ε t * f t * γ t

theorem Relation.mono (h : Relation e M j s L B g) (hb : B ≤ B') :
    Relation e M j s L B' g := by
  obtain ⟨J,hJ,hp,ε,hε,f,hf,γ,hγ,h₁,h₂,h₃,h₄,⟨Q,hq,hb',hr⟩,hc,he⟩ := h
  refine ⟨J,hJ,hp.mono hb,ε,hε,f,hf,γ,hγ,h₁,h₂,h₃,?_,⟨Q,hq,hb'.trans hb,hr⟩,hc,he⟩
  exact fun t ht i hi => (h₄ t ht i hi).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _))

def restoredPower (r s b : ℕ) := max (pairPower s+b) (rationalPower r s b)

theorem normalized_restore (h : NilSize M s D) (hd : 2 ≤ D)
    (hs : s+1 ≤ D) (hr : (s+1)^(p.dim+p.dim) ≤ D)
    (hf : (s*s).factorial ≤ D) (hl : D^b ≤ L) (hj : ∀ i, i ≤ j)
    (hn : Normalized e h j hj L (D^b) g) :
    Relation e M j s L (D^restoredPower p.dim s b) g := by
  obtain ⟨a,z,⟨ha,ha',hz,h₀⟩,J,hJ,hp,ε,hε,f,hf',γ,hγ,hε₀,hf₀,hγ₀,ht,hq,hfJ,he⟩ := hn
  change 𝓞 K → M.G × M.G at ε f γ
  have hD : 0 < D := by omega
  have h₁ : D^(pairPower s+b) ≤ D^restoredPower p.dim s b :=
    Nat.pow_le_pow_right hD (le_max_left _ _)
  have h₂ : D^rationalPower p.dim s b ≤ D^restoredPower p.dim s b :=
    Nat.pow_le_pow_right hD (le_max_right _ _)
  have h₃ : D^b ≤ D^(pairPower s+b) := Nat.pow_le_pow_right hD (Nat.le_add_left _ _)
  obtain ⟨Q,hQ,hQ',hQ''⟩ := restore_rational h hD hf hz hγ hq
  have hm := restore_smooth h hd hs hr ha ha' ht hl
  refine ⟨J,hJ,hp.mono (h₃.trans h₁),
    (fun t => a*ε t),(square e M s).paths.mul_mem ((square e M s).constant a) hε,
    f,hf',(fun t => γ t*z),(square e M s).paths.mul_mem hγ ((square e M s).constant z),
    ?_,hf₀,?_,?_,⟨Q,hQ,hQ'.trans h₂,hQ''⟩,hfJ,?_⟩
  · change ‖Sum.elim (M.law.coord (a*ε 0).1) (M.law.coord (a*ε 0).2)‖ ≤ 1
    change ε 0 = (1 : M.G × M.G) at hε₀
    rw [hε₀,mul_one]
    exact pair_norm ha ha'
  · change γ 0 * z ∈ M.lattice.prod M.lattice
    change γ 0 = (1 : M.G × M.G) at hγ₀
    rw [hγ₀,one_mul]
    exact hz
  · exact fun t ht i hi => (hm t ht i hi).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (Nat.cast_nonneg _))
  intro t
  have hx := he t
  change a⁻¹*g t*z⁻¹ = ε t*f t*γ t at hx
  calc
    _ = a*(a⁻¹*g t*z⁻¹)*z := by group
    _ = _ := by rw [hx]; simp only [mul_assoc]

end SarnakK.PrimeTransfer.MarkWave.NilPair
