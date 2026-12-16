module

public import SarnakK.SignBridgeGraphParams
public import SarnakK.RaisingBridgeVerticalFamily
public import SarnakK.RaisingBridgeNilSlice

/-!
# Selecting windows with substantial individual correlations

An aggregate correlation need not survive on a dense subset of the
graph. Apply this selection before extracting the edges.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MarkGraph OrdinaryLaw Filter Malcev

def vertexWeight {ι : Type} (I : ι → Set (𝓞 K)) (L X : ℝ)
    (f : 𝓞 K → ℂ) (ψ g : ι → 𝓞 K → ℂ) (i : ι) : ℝ :=
  ‖∑ n ∈ (annulus K (2*L) X).filter (fun n => n ∈ I i), f n * ψ i n * g i n‖

theorem vertex_packing (e : Coordinates K) {L c : ℝ} (hL : 1 < L) (hc : 0 < c)
    (B J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {a b i u H : ℕ}, MarkedWindow a b B J i u H X →
      ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {β : ℝ} {k : ℕ},
      CutWindows e x I L X H β c k → (Fintype.card ι:ℝ) * (H:ℝ)^dK ≤ C * X^dK := by
  obtain ⟨A,hA,h⟩ := annulus_card_bound e (2*L) (by linarith)
  refine ⟨A / (c/2)^dK,by positivity,?_⟩
  filter_upwards [h,expanded_room e hL (half_pos hc) 1 B J] with X ha hi
  intro a b i u H w ι inst x I β k hw
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  have he (j : ι) (_ : j ∈ Finset.univ) (v) (hv : v ∈ cube e (⌊c/2*H⌋₊+1)) :
      x j + v ∈ annulus K (2*L) X := by
    apply (hi w).1 _ (hw.centre j)
    rw [add_sub_cancel_left,box_le_iff e (by positivity)]
    exact short_cube_le e hv (by positivity)
  have hp := hw.pack hc hh Finset.univ (annulus K (2*L) X) he
  rw [Finset.card_univ] at hp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact hp.trans ha

theorem select_weights {ι : Type} [Fintype ι] {D : ℕ} {C X H : ℝ} {d : ℕ}
    (hx : 0 ≤ X) (hh : 0 ≤ H) (hd : 2 ≤ D) (hc : 4*C ≤ D)
    (hpack : (Fintype.card ι:ℝ)*H^d ≤ C*X^d)
    (w : ι → ℝ) (hw : X^d/(2*D:ℝ) ≤ ∑ i, w i) :
    ∃ S : Finset ι, (∀ j : ↥S, H^d/((D^2:ℕ):ℝ)^2 ≤ w j.val) ∧
      X^d/(2*((D^2:ℕ):ℝ)) ≤ ∑ j : ↥S, w j.val := by
  let θ := H^d/((D^2:ℕ):ℝ)^2
  let S := Finset.univ.filter fun i => θ ≤ w i
  let T := Finset.univ.filter fun i => ¬θ ≤ w i
  refine ⟨S,fun j => (Finset.mem_filter.mp j.property).2,?_⟩
  have hD : 2 ≤ (D:ℝ) := by exact_mod_cast hd
  have hp : 0 < (D:ℝ) := by linarith
  have hsmall : ∑ j ∈ T, w j ≤ X^d/(4*(D:ℝ)) := by
    calc
      _ ≤ ∑ _j ∈ T, θ :=
        Finset.sum_le_sum fun j hj => (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
      _ = (T.card:ℝ)*θ := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (Fintype.card ι:ℝ)*θ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ _)) (by unfold θ; positivity)
      _ = ((Fintype.card ι:ℝ)*H^d)/((D:ℝ)^2)^2 := by unfold θ; rw [Nat.cast_pow,mul_div_assoc]
      _ ≤ (C*X^d)/((D:ℝ)^2)^2 := div_le_div_of_nonneg_right hpack (by positivity)
      _ ≤ _ := by
        have hpow : 4*C ≤ (D:ℝ)^3 := hc.trans (le_self_pow₀ (by linarith) (by decide))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        convert mul_le_mul_of_nonneg_right hpow (show 0 ≤ X^d*(D:ℝ) by positivity) using 1 <;> ring
  have hl : X^d/(2*((D^2:ℕ):ℝ)) ≤ X^d/(4*(D:ℝ)) := by
    rw [Nat.cast_pow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have he : ∑ i, w i = (∑ i ∈ S, w i) + ∑ i ∈ T, w i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => θ ≤ w i) w).symm
  have he' : X^d/(2*D:ℝ) = X^d/(4*(D:ℝ)) + X^d/(4*(D:ℝ)) := by field_simp; ring
  rw [he',he] at hw
  rw [← Finset.sum_attach S w] at hw
  have ht : X^d/(4*(D:ℝ)) ≤ ∑ i ∈ S.attach, w i.val := by linarith only [hw,hsmall]
  exact hl.trans ht

end SarnakK.PrimeTransfer.ArchPeriod
