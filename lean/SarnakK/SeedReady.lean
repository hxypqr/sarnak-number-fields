module

public import SarnakK.SeedQueryLog
public import SarnakK.SeedCutVariance

/-!
# Simultaneous numeric conditions after fixing a finite predictor
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {a : 𝓞 K} {D F α γ : ℝ} {p k R n ℓ : ℕ}

structure Ready (a : 𝓞 K) (p k R : ℕ) (α γ D F : ℝ) (n ℓ : ℕ) : Prop where
  choice : Suitable n R ℓ α
  sizes : γ+1 ≤ ℓ
  cap : 3*(invNorm a * γ)⁻¹ ≤ (2:ℝ)^n
  norm : (base K:ℝ)^2 ≤ (2:ℝ)^n
  logs : 4*Real.log (base K) ≤ (2:ℝ)^n
  payload : payloadConstant K p ≤ (2:ℝ)^n
  queries : queryConstant K ≤ (2:ℝ)^n
  shifts : F ≤ (radius (2^n):ℝ)
  samples : 4*((base K:ℝ)^2 + D*(Ideal.absNorm (Ideal.span {a}):ℝ)) ≤ (2:ℝ)^n
  variance : ((base K:ℝ)^2+D)*(k:ℝ)^2 ≤ (2:ℝ)^n

theorem ready_eventually (a : 𝓞 K) (p k R : ℕ) (ha : 0 < α) (γ D F : ℝ) :
    ∀ᶠ n : ℕ in atTop, Ready a p k R α γ D F n (deviation R α n) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hr : Tendsto (fun n : ℕ => (radius (2^n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (radius_tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide)))
  have hl : Tendsto (fun n => (deviation R α n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (deviation_tendsto R ha)
  filter_upwards [suitable_eventually R ha,hl.eventually (eventually_ge_atTop (γ+1)),
    h.eventually (eventually_ge_atTop (3*(invNorm a*γ)⁻¹)),
    h.eventually (eventually_ge_atTop ((base K:ℝ)^2)),
    h.eventually (eventually_ge_atTop (4*Real.log (base K))),
    h.eventually (eventually_ge_atTop (payloadConstant K p)),
    h.eventually (eventually_ge_atTop (queryConstant K)),hr.eventually (eventually_ge_atTop F),
    h.eventually (eventually_ge_atTop (4*((base K:ℝ)^2+D*(Ideal.absNorm (Ideal.span {a}):ℝ)))),
    h.eventually (eventually_ge_atTop (((base K:ℝ)^2+D)*(k:ℝ)^2))] with n w b c d f g i j l s
  exact ⟨w,b,c,d,f,g,i,j,l,s⟩

theorem Prepared.to_order (P : Prepared a n α γ) {x : ℝ} (h : x ≤ (2:ℝ)^n) :
    x ≤ P.D.m := by
  rwa [P.order, Nat.cast_pow, Nat.cast_ofNat]

end SarnakK.Seed
