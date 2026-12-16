module

public import SarnakK.DetectKGrid

/-!
# Descent of a central factorization from the integral cover

A scalar dilation of the chart leaves the logarithmic plane unchanged
as a set. Its height and the rational denominator do not increase.
Only the smooth budget has to be multiplied by the scale.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Clearing
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N b L Q B : ℕ}
    (h : Clearing X b)

local notation "T" => b ^ 3

theorem scale_lie (s : ℕ) (x : X.G) :
    h.cover.lieCoord s x = (((T:ℕ):ℝ)⁻¹) • X.lieCoord s x := by
  funext i
  change (∑ n ∈ Finset.range (s+1), h.cover.coord (x^(n+1)) i * (Interpolation.gridWeight s 1 n:ℝ)) =
    (((T:ℕ):ℝ)⁻¹) * ∑ n ∈ Finset.range (s+1), X.coord (x^(n+1)) i * (Interpolation.gridWeight s 1 n:ℝ)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [h.coord,div_eq_inv_mul,mul_assoc]

theorem descend_plane {H : Subgroup X.G}
    (hp : PlaneHeight Q (Set.range fun x : ↥H => h.cover.lieCoord s x.val)) :
    PlaneHeight Q (Set.range fun x : ↥H => X.lieCoord s x.val) := by
  obtain ⟨S,hS,hp⟩ := hp
  let V := Submodule.span ℝ S
  have ht : ((T:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.scale_pos.ne'
  refine ⟨S,Set.Subset.antisymm ?_ ?_,hp⟩
  · rintro _ ⟨x,rfl⟩
    have ha : h.cover.lieCoord s x.val ∈ V := by
      change _ ∈ (Submodule.span ℝ S : Set (h.cover.I → ℝ))
      rw [← hS]
      exact ⟨x,rfl⟩
    rw [h.scale_lie] at ha
    have hh : (((T:ℕ):ℝ) • (((T:ℕ):ℝ)⁻¹) • X.lieCoord s x.val) ∈ V :=
      V.smul_mem ((T:ℕ):ℝ) ha
    rw [smul_smul,mul_inv_cancel₀ ht,one_smul] at hh
    exact hh
  intro f hf
  have hi := V.smul_mem (((T:ℕ):ℝ)⁻¹) hf
  change _ ∈ (Submodule.span ℝ S : Set (h.cover.I → ℝ)) at hi
  rw [← hS] at hi
  obtain ⟨x,hx⟩ := hi
  change h.cover.lieCoord s x.val = (((T:ℕ):ℝ)⁻¹) • f at hx
  rw [h.scale_lie] at hx
  have he := congrArg (fun z : X.I → ℝ => ((T:ℕ):ℝ) • z) hx
  change (((T:ℕ):ℝ) • (((T:ℕ):ℝ)⁻¹) • X.lieCoord s x.val) =
    (((T:ℕ):ℝ) • (((T:ℕ):ℝ)⁻¹) • f) at he
  rw [smul_smul,smul_smul,mul_inv_cancel₀ ht,one_smul,one_smul] at he
  exact ⟨x,he⟩

theorem descend_steps {ε : 𝓞 K → X.G} (hs : h.cover.smoothSteps L Q ε)
    (hb : Q*T ≤ B) : X.smoothSteps L B ε := by
  intro t ht i hi
  have hh := hs t ht i hi
  rw [h.norm,div_le_iff₀ (by exact_mod_cast h.scale_pos : (0:ℝ) < (T:ℕ)),
    div_mul_eq_mul_div] at hh
  exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _))

theorem descend_rational {γ : 𝓞 K → X.G} (hr : PositiveRational e h.cover.coord Q γ) :
    PositiveRational e X.coord Q γ := by
  obtain ⟨q,hq,hq',hv⟩ := hr
  refine ⟨q,hq,hq',fun t ht i => ?_⟩
  obtain ⟨a,ha⟩ := hv t ht i
  rw [h.coord,← mul_div_assoc] at ha
  exact ⟨a*(T:ℕ),by rw [Int.cast_mul,Int.cast_natCast,
    (div_eq_iff (Nat.cast_ne_zero.mpr h.scale_pos.ne')).mp ha]⟩

theorem descend {A : X.CentralData s M} {hn : 0 < N} {hc : dilationCost s M T ≤ N}
    {g : 𝓞 K → X.G} (hf : factors (h.lift A hn hc) L Q g) (hb : Q*T ≤ B) :
    factors A L B g := by
  obtain ⟨H,hz,hp,ε,hε,f,hf,γ,hγ,h₀,h₁,h₂,hs,hr,hh,he⟩ := hf
  have hq : Q ≤ B := (Nat.le_mul_of_pos_right _ h.scale_pos).trans hb
  refine ⟨H,?_,(h.descend_plane hp).mono hq,ε,hε,f,hf,γ,hγ,h₀,h₁,h₂,
    h.descend_steps hs hb,?_,hh,he⟩
  · intro t ht
    have ha : (T:ℕ) ≠ (0:ℝ) := Nat.cast_ne_zero.mpr h.scale_pos.ne'
    have hi := hz (t/(T:ℕ)) (by
      change A.Z.z (((T:ℕ):ℝ)*(t/(T:ℕ))) ∈ H
      rwa [mul_div_cancel₀ _ ha])
    exact (div_eq_zero_iff.mp hi).resolve_right ha
  obtain ⟨q,hq₀,hq',hγ⟩ := h.descend_rational hr
  exact ⟨q,hq₀,hq'.trans hq,hγ⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Clearing
