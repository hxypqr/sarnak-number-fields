module

public import SarnakK.PlaneKRational

/-!
# A common logarithmic row on a substantial set of selected vertices suffices
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable {ι : Type} {I : ι → Set (𝓞 K)} {L X H β c : ℝ} {e : Coordinates K}
    {x : ι → 𝓞 K} {g ψ : ι → 𝓞 K → ℂ} {f : 𝓞 K → ℂ} {D M R k : ℕ}

def GoodVertices (e : Coordinates K) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K))
    (g : ι → 𝓞 K → ℂ) (X H : ℝ) (D M R : ℕ) : Prop :=
  ∃ S : Finset ι, X^dK/(D:ℝ)^M ≤ S.card*H^dK ∧
    ∃ W : J → ℝ, (∀ j, |W j| ≤ X^R) ∧
      ∀ i ∈ S, PhaseApprox e (x i) (I i) (g i) H (D^M) W

theorem GoodVertices.logarithmic (h : GoodVertices e x I g X H D M R)
    (_hx : 0 < X) (hh : 0 < H) (hd : 0 < D) (hk : k ≤ D)
    (hw : CutWindows e x I L X H β c k) (hψ : WindowPeriod ψ D)
    (hv : ∀ j, H^dK/(D:ℝ)^2 ≤ vertexWeight I L X f ψ g j) :
    LogarithmicFamily e f L X H β c (D^(M+2)) R := by
  obtain ⟨S,hS,W,hW,hs⟩ := h
  let a : ↥S → ι := Subtype.val
  choose φ r hp hr hl he using fun j : ↥S => (hs _ j.property).split (D:=D) (hψ j.val)
  have hd' : D ≤ D^(M+2) := Nat.le_self_pow (by omega) _
  have hd'' : D*(D^M) ≤ D^(M+2) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd (by omega)
  have hd₀ : D^M ≤ D^(M+2) := Nat.pow_le_pow_right hd (by omega)
  refine ⟨↥S,inferInstance,x ∘ a,I ∘ a,k,hk.trans hd',hw.restrict a Subtype.val_injective,
    W,φ,r,hW,WindowPeriod.raise (D:=D*(D^M)) (fun j => hp j) hd'',⟨hr,?_⟩,?_⟩
  · intro j n hn y hy
    exact (hl j n hn y hy).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd₀) hh.le) (norm_nonneg _))
  calc
    _ = (X^dK/(D:ℝ)^M)/(D:ℝ)^2 := by rw [Nat.cast_pow,pow_add,div_div]
    _ ≤ (S.card*H^dK)/(D:ℝ)^2 := div_le_div_of_nonneg_right hS (by positivity)
    _ = ∑ _j : ↥S, H^dK/(D:ℝ)^2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_div_assoc]
    _ ≤ ∑ j : ↥S, vertexWeight I L X f ψ g j.val := Finset.sum_le_sum fun j _ => hv j.val
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => congrArg norm ?_
      refine Finset.sum_congr rfl fun n hn => ?_
      change f n * ψ j.val n * g j.val n = f n * φ j n * (localWave W (x j.val) n * r j n)
      rw [mul_assoc,mul_assoc,he j n (Finset.mem_filter.mp hn).2]

end SarnakK.PrimeTransfer.ArchPeriod
