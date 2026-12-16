module

public import SarnakK.SeedRadius
public import SarnakK.SeedPrepared
public import SarnakK.SeedBalance

/-!
# Uniform archimedean control of the balanced product divisors
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem Prepared.radial_bounds {x : 𝓞 K} {r : ℝ} (hr : 0 < r)
    (hn : r^(Module.finrank ℚ K) = (Ideal.absNorm (Ideal.span {x}):ℝ))
    {u : ProductIndex K} (hu : u ∈ P.D.pairs) (hx : x = P.D.raw u) :
    (radius P.D.m:ℝ) ≤ 2*r ∧ r ≤ 4*(radius P.D.m:ℝ) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hp : 0 < (radius P.D.m:ℝ) := Nat.cast_pos.mpr (radius_pos _)
  rw [hx] at hn
  obtain ⟨h₁,h₂⟩ := P.range u hu
  have hl : (2:ℝ) ≤ (2:ℝ)^d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ d from hd)
  constructor
  · apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
    rw [mul_pow,hn,radius_real_pow]
    have hq := mul_le_mul_of_nonneg_right hl
      (Nat.cast_nonneg (α:=ℝ) (Ideal.absNorm (Ideal.span {P.D.raw u})))
    dsimp only [d] at hq
    linarith only [h₁,hq,Nat.cast_nonneg (α:=ℝ) (normScale K P.D.m)]
  · apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
    rw [hn,mul_pow,radius_real_pow]
    apply (Nat.cast_le.mpr h₂).trans
    have hc : (base K:ℝ)^2 = (4:ℝ)^d := by
      rw [base,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm, pow_mul]
      norm_num [d]
    rw [normCap,pow_add,Nat.cast_mul,Nat.cast_pow (base K) 2,hc,mul_comm]; rfl

def Balanced (e : Coordinates K) (P : Prepared a n α γ) (C : ℝ)
    (η : ProductIndex K → (𝓞 K)ˣ) : Prop :=
  ∀ d ∈ P.D.family η, ‖timeMul e d‖ ≤ 4*C*(radius P.D.m:ℝ) ∧
    ∀ v, (radius P.D.m:ℝ) * ‖v‖ ≤ 2*C*‖timeMul e d v‖

theorem balanced_families (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : 𝓞 K} {n : ℕ} {α γ : ℝ} (P : Prepared a n α γ),
      ∃ η, Balanced e P C η := by
  obtain ⟨C,hC,h⟩ := seed_balancing e
  refine ⟨C,hC,fun {a n α γ} P => ?_⟩
  have hu (u : ProductIndex K) : ∃ η : (𝓞 K)ˣ, u ∈ P.D.pairs →
      ‖timeMul e (η.val * P.D.raw u)‖ ≤ 4*C*(radius P.D.m:ℝ) ∧
      ∀ v, (radius P.D.m:ℝ) * ‖v‖ ≤ 2*C*‖timeMul e (η.val * P.D.raw u) v‖ := by
    by_cases hx : u ∈ P.D.pairs
    · obtain ⟨η,r,hr,hn,hb,hi⟩ := h _ (P.D.raw_ne hx)
      obtain ⟨hl,hh⟩ := P.radial_bounds hr hn hx rfl
      refine ⟨η,fun _ => ⟨?_,fun v => ?_⟩⟩
      · nlinarith only [hb,mul_le_mul_of_nonneg_left hh hC.le]
      · nlinarith only [hi v,mul_le_mul_of_nonneg_right hl (norm_nonneg v)]
    · exact ⟨1,fun h' => (hx h').elim⟩
  choose η hη using hu
  refine ⟨η,fun d hd => ?_⟩
  obtain ⟨u,hx,rfl⟩ := mem_image.mp hd
  exact hη u hx

end SarnakK.Seed
