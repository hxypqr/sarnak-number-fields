module

public import SarnakK.HeckeDerivative

/-!
# Sifting an ideal series by finite sets of places

A prime can be removed by reindexing the sum over its multiples. As
the excluded set grows, only the ideal of norm one survives. This gives
Euler identities without forming or dividing by an infinite product.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def sift (S : Finset (HeightOneSpectrum (𝓞 K))) (f : Ideal (𝓞 K) → ℂ)
    (J : Ideal (𝓞 K)) : ℂ :=
  if ∀ p ∈ S, ¬ p.asIdeal ∣ J then f J else 0

variable {f : Ideal (𝓞 K) → ℂ} {a : ℂ}

private theorem sift_step {S : Finset (HeightOneSpectrum (𝓞 K))}
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∉ S)
    (hm : ∀ I J, f (I * J) = f I * f J)
    (h : HasSum (sift S f) a) :
    HasSum (sift (insert p S) f) ((1 - f p.asIdeal) * a) := by
  let g := fun J => if p.asIdeal ∣ J then sift S f J else 0
  have hi : Function.Injective (fun J : Ideal (𝓞 K) => p.asIdeal * J) :=
    fun _ _ he => mul_left_cancel₀ p.prime.ne_zero he
  have hg : HasSum g (f p.asIdeal * a) := by
    refine (hi.hasSum_iff (f := g) ?_).mp ?_
    · intro J hJ
      exact ite_eq_right (show ¬ p.asIdeal ∣ J by
        rintro ⟨I,hI⟩
        exact hJ ⟨I,hI.symm⟩)
    · refine (h.mul_left _).congr_fun ?_
      intro J
      have he : (∀ q ∈ S, ¬ q.asIdeal ∣ p.asIdeal * J) ↔
          ∀ q ∈ S, ¬ q.asIdeal ∣ J := by
        constructor
        · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd _)
        · intro h q hq hd
          rcases q.prime.dvd_or_dvd hd with hd | hd
          · have he : p = q := HeightOneSpectrum.ext_iff.mpr
              (p.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.dvd_iff_le.mp hd))
            exact hp (he.symm ▸ hq)
          · exact h q hq hd
      simp only [Function.comp_apply,g,ite_eq_left (dvd_mul_right _ _),sift,he,hm,
        mul_ite,mul_zero]
  rw [sub_mul,one_mul]
  refine (h.sub hg).congr_fun ?_
  intro J
  by_cases hd : p.asIdeal ∣ J <;> simp [sift,g,hd]

theorem sift_hasSum (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hm : ∀ I J, f (I * J) = f I * f J) (h : HasSum f a) :
    HasSum (sift S f) ((∏ p ∈ S, (1 - f p.asIdeal)) * a) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,one_mul]
    exact h.congr_fun (fun _ => by simp [sift])
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp,mul_assoc]
    exact sift_step hp hm ih

theorem sift_limit (h₀ : f ⊥ = 0) (h₁ : f ⊤ = 1) (h : Summable f) :
    Tendsto (fun S => ∑' J, sift S f J) atTop (𝓝 1) := by
  let g := fun J : Ideal (𝓞 K) => if J = ⊤ then (1 : ℂ) else 0
  have e : ∑' J, g J = 1 := by simp [g]
  rw [← e]
  refine tendsto_tsum_of_dominated_convergence h.norm ?_ ?_
  · intro J
    refine tendsto_nhds_of_eventually_eq ?_
    by_cases hu : J = ⊤
    · subst J
      have hn (p : HeightOneSpectrum (𝓞 K)) : ¬ p.asIdeal ∣ ⊤ := by
        rw [Ideal.dvd_iff_le, top_le_iff]
        exact p.isPrime.ne_top
      exact Eventually.of_forall (fun S => by simp [sift,g,h₁,hn])
    by_cases hz : J = ⊥
    · subst J
      exact Eventually.of_forall (fun S => by simp [sift,g,h₀])
    obtain ⟨M,hM,hJM⟩ := J.exists_le_maximal hu
    let p : HeightOneSpectrum (𝓞 K) :=
      ⟨M,hM.isPrime,fun ht => hz (bot_unique (ht ▸ hJM))⟩
    filter_upwards [eventually_ge_atTop ({p} : Finset _)] with S hS
    have hp : p ∈ S := hS (Finset.mem_singleton_self p)
    have he : ¬ ∀ q ∈ S, ¬ q.asIdeal ∣ J :=
      fun hs => hs p hp (Ideal.dvd_iff_le.mpr hJM)
    simp [sift,g,hu,he]
  · exact Eventually.of_forall (fun _ _ => by unfold sift; split <;> simp)

end SarnakK.Hecke
