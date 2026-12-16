module

public import SarnakK.PlaneKWave
public import SarnakK.PlaneKSelect

/-!
# Converting a common real logarithmic row into an Archimedean witness

The entries of the row need not be integral at the complex places.
The bounded rounding errors are absorbed by the local slow factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter MarkGraph

variable {ι : Type} {I : ι → Set (𝓞 K)} {L X H β c U V' : ℝ} {e : Coordinates K}
    {g g' : ι → 𝓞 K → ℂ} {f : 𝓞 K → ℂ} {D R : ℕ}

def LogarithmicFamily (e : Coordinates K) (f : 𝓞 K → ℂ) (L X H β c : ℝ) (D R : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (W : Fin dK → ℝ) (ψ g : ι → 𝓞 K → ℂ), (∀ j, |W j| ≤ X^R) ∧
      WindowPeriod ψ D ∧ SlowFactor I g H D ∧
      X^dK/(D:ℝ) ≤ windowTotal I L X f ψ (fun i n => localWave W (x i) n * g i n)

theorem slow_product (hg : SlowFactor I g H U) (hg' : SlowFactor I g' H V')
    (hH : 0 < H) {A : ℝ} (ha : U+V' ≤ A) :
    SlowFactor I (fun i n => g i n * g' i n) H A := by
  constructor
  · intro i n hn
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg.unit i n hn)).trans (hg'.unit i n hn)
  intro i n hn y hy
  rw [show g i y * g' i y - g i n * g' i n =
    (g i y - g i n) * g' i y + g i n * (g' i y - g' i n) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hg'.unit i y hy))
    (mul_le_of_le_one_left (norm_nonneg _) (hg.unit i n hn))).trans ?_
  refine (add_le_add (hg.lip i n hn y hy) (hg'.lip i n hn y hy)).trans ?_
  rw [← add_mul,← add_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hH.le) (norm_nonneg _)

theorem logarithmic_transfer (hL : 0 < L) (hX : 0 < X) (hH : 0 < H) (hh : H ≤ X)
    (hsmall : ∀ z ∈ annulus K L X, ∀ n, n-z ∈ centredBox e (β*H) →
        n ≠ 0 ∧ ‖(atCentre z n).val-1‖ ≤ 1/2)
    (hD : 0 < D) (hD' : 2*dK*L+(D:ℝ) ≤ (D:ℝ)^2)
    (hR : 8*(4+2*(dK:ℝ)*(X^R+1)) ≤ X^(R+1))
    (h : LogarithmicFamily e f L X H β c D R) :
    ArchWitness e f L X H β c (D^2) (R+1) := by
  obtain ⟨ι,inst,x,I,k,hk,w,W,ψ,g,hW,hψ,hg,ht⟩ := h
  obtain ⟨α,g',hα,hg',he⟩ := factor_row w hL hX hH hh
    (fun i n hn => hsmall _ (w.centre i) _ (w.sites i n hn)) (by positivity) hW hR
  have hd : D ≤ D^2 := Nat.le_self_pow (by decide) D
  refine ⟨ι,inst,x,I,k,hk.trans hd,w,α,ψ,fun i n => g' i n * g i n,hα,hψ.raise hd,
    slow_product hg' hg hH (by rw [Nat.cast_pow]; exact hD'),?_⟩
  refine (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hD)
    (Nat.cast_le.mpr hd)).trans (ht.trans_eq ?_)
  refine Finset.sum_congr rfl fun i _ => congrArg norm ?_
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [he i n (Finset.mem_filter.mp hn).2]
  ring

theorem logarithmic_witness (e : Coordinates K) {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J : ℕ)
    {L β : ℝ} (hL : 1 < L) (hβ : 0 < β) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X → i+1 ≤ D →
      ∀ {f : 𝓞 K → ℂ} {c : ℝ} {R : ℕ}, LogarithmicFamily e f L X H β c D R →
        ArchWitness e f L X H β c (D^2) (R+1) := by
  obtain ⟨δ,hδ,h₁,h⟩ := centre_ball e hL hβ
  have hl := eventually_indices ha hb B J (eventually_ge_atTop (0:ℕ))
    (eventually_ge_atTop (0:ℕ)) ((eventually_ge_atTop 2).and
      (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop (2*dK*L))))
  filter_upwards [hl,log_room δ⁻¹ J,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (32+32*(dK:ℝ))] with X hidx hr hx hx'
  intro i u H D w hi f c R hF
  obtain ⟨_,_,hd,hD⟩ := hidx w D hi
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  have hh : (H:ℝ) ≤ δ * X := (inv_mul_le_iff₀ hδ).mp
    ((le_div_iff₀ hH).mp (hr _ hH w.side_upper))
  have hX := zero_lt_one.trans_le hx
  refine logarithmic_transfer (zero_lt_one.trans hL) hX hH
    (hh.trans (mul_le_of_le_one_left hX.le h₁)) (h hX hH hh) (by omega) ?_ ?_ hF
  · nlinarith only [hD,hd']
  rw [pow_succ]
  have hp := one_le_pow₀ hx (n:=R)
  have he := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ X^R)
  nlinarith only [he,hp,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) dK)]

end SarnakK.PrimeTransfer.ArchPeriod
