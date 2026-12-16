module

public import SarnakK.SeedPeriod
public import SarnakK.SeedBalance

/-!
# Integral offsets for fractional queries

Clear all denominators only once. The time vector representing a
fractional site can then be fixed before the multiplier and the
balancing unit are chosen.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {J : Finset K}
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem query_denominator (J : Finset K) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∃ u : ↥J → 𝓞 K, ∀ j : ↥J, (u j : K) = (a : K) * j.val := by
  choose p q hn he using fun j : ↥J => fraction j.val
  let a := ∏ j, q j
  have hd (j : ↥J) : q j ∣ a := dvd_prod_of_mem q (mem_univ j)
  choose b hb using hd
  refine ⟨a,prod_ne_zero_iff.mpr (fun j _ => hn j),fun j => b j * p j,fun j => ?_⟩
  have hq : (q j : K) ≠ 0 := by exact_mod_cast hn j
  have hz := (div_eq_iff hq).mp (he j)
  change (b j : K) * (p j : K) = _
  rw [hb j,hz]
  change _ = (q j : K) * (b j : K) * j.val
  ring

def queryTime (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) (u : 𝓞 K) : V :=
  (timeMulEquiv e ha).symm (rawTime e u)

theorem queryTime_mul (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) {b d : 𝓞 K}
    (hb : b*a = d) (u : 𝓞 K) :
    timeMul e d (queryTime e ha u) = rawTime e (b*u) := by
  rw [← hb,timeMul_mul,queryTime]
  have he : timeMul e a ((timeMulEquiv e ha).symm (rawTime e u)) = rawTime e u :=
    (timeMulEquiv e ha).apply_symm_apply _
  rw [he,timeMul_raw]

theorem query_radius (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) (u : ↥J → 𝓞 K) :
    ∃ L : ℝ, 0 < L ∧ ∀ b d : 𝓞 K, b*a = d →
      ∀ j : ↥J, ‖rawTime e (b*u j)‖ ≤ ‖timeMul e d‖ * L := by
  obtain ⟨L,hL,hl⟩ := (Set.finite_range (fun j => queryTime e ha (u j))).isBounded.exists_pos_norm_le
  refine ⟨L,hL,fun b d hb j => ?_⟩
  rw [← queryTime_mul e ha hb]
  exact ((timeMul e d).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hl _ ⟨j,rfl⟩) (norm_nonneg _))

variable (D : ProductData K) (η : ProductIndex K → (𝓞 K)ˣ)

theorem ProductData.query_eq (u : ↥J → 𝓞 K)
    (hu : ∀ j : ↥J, (u j : K) = (D.a : K)*j.val)
    (d : 𝓞 K) (hd : d ∈ D.family η) (j : ↥J) :
    ((D.weak η d * u j : 𝓞 K) : K) = (d : K)*j.val := by
  change (D.weak η d : K) * (u j : K) = _
  rw [hu,← mul_assoc]
  exact congrArg (fun x : 𝓞 K => (x : K) * j.val) (D.weak_eq η d hd)

theorem ProductData.ideal_inj : Set.InjOn (fun d : 𝓞 K => Ideal.span ({d} : Set (𝓞 K)))
    ↑(D.family η) := by
  intro x hx y hy h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  dsimp only at h
  have he (i : 𝓞 K) : D.value η u ∈ Ideal.span {i} ↔ D.value η v ∈ Ideal.span {i} := by
    rw [← Ideal.span_singleton_le_iff_mem,← Ideal.span_singleton_le_iff_mem,h]
  have h₁ : u.1 = v.1 := by
    rw [← D.small η hu,← D.small η hv]
    exact filter_congr fun i _ => he i
  have h₂ : ({u.2} : Finset (𝓞 K)) = {v.2} := by
    rw [← D.large η hu,← D.large η hv]
    exact filter_congr fun i _ => he i
  exact congrArg (D.value η) (Sigma.ext h₁ (heq_of_eq (singleton_inj.mp h₂)))

end SarnakK.Seed
