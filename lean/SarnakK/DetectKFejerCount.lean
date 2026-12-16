module

public import SarnakK.DetectKFejer

/-! # A density of scalar multiples with large exponential sum -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}

open AddCircle Vertical
open scoped ComplexConjugate

variable {M H W : ℕ} {ε : ℝ}


def mult (k : ℕ) (f : 𝓞 K → ℝ) (t : 𝓞 K) := k * f t

theorem energy_upper (e : Coordinates K) (L H : ℕ) (f : 𝓞 K → ℝ) :
    (𝔼 z : Fin dK → Fin L, energy H (f (e.symm (gridPoint z)))) ≤
      𝔼 i : Fin H, 𝔼 j : Fin H, ‖mean e L (wave (mult (diff i j) f))‖ := by
  let g := fun i : Fin H => wave (mult i.val f)
  have prod (i j : Fin H) (h : j.val ≤ i.val) (t : 𝓞 K) :
      g i t * conj (g j t) = wave (mult (diff i j) f) t := by
    unfold g wave mult
    rw [diff,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,sub_mul,sub_eq_add_neg,
      coe_add,fourier_arg_add,coe_neg,fourier_apply (x := -_),smul_neg,fourier_neg']
  have prod' (i j : Fin H) : ‖mean e L (fun t => g i t * conj (g j t))‖ =
      ‖mean e L (wave (mult (diff i j) f))‖ := by
    rcases le_total j.val i.val with h | h
    · simp_rw [prod i j h]
    have he : mean e L (fun t => g i t * conj (g j t)) =
        conj (mean e L (wave (mult (diff i j) f))) := by
      rw [mean,mean,star_expect]
      apply Finset.expect_congr rfl
      intro t _
      rw [show diff i j = diff j i by unfold diff; rw [add_comm],← prod j i h,
        map_mul,starRingEnd_self_apply,mul_comm]
    rw [he,RCLike.norm_conj]
  have he (t : 𝓞 K) : (energy H (f t):ℂ) =
      𝔼 i, 𝔼 j, g i t * conj (g j t) := by
    unfold energy
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,star_expect, Finset.expect_mul]
    simp only [Finset.mul_expect,g,wave,mult]
  have hc : ((𝔼 z : Fin dK → Fin L, energy H (f (e.symm (gridPoint z))):ℝ):ℂ) =
      𝔼 z : Fin dK → Fin L, 𝔼 i, 𝔼 j, g i (e.symm (gridPoint z)) * conj (g j (e.symm (gridPoint z))) := by
    simp_rw [← he,Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,hc,Finset.expect_comm]
  refine (triangle _).trans (Finset.expect_le_expect fun i _ => ?_)
  rw [Finset.expect_comm]
  simp_rw [← prod']
  exact triangle _

def Frequent (e : Coordinates K) (L M : ℕ) (ε : ℝ) (f : 𝓞 K → ℝ) :=
  Dense M fun z : Fin dK → Fin L => Near (f (e.symm (gridPoint z))) ε

theorem Frequent.multiples (hit : Frequent e L M ε f)
    (hL : 0 < L) (hM : 0 < M) (hH : 0 < H) (he : 16*(H:ℝ)*ε ≤ 1) :
    ∃ A ⊆ Finset.range H, H ≤ (16*M)*A.card ∧ ∀ i ∈ A, Large e L (16*M) (mult i f) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let A := (Finset.range H).filter fun i => Large e L (16*M) (mult i f)
  let F := fun i j : Fin H => ‖mean e L (wave (mult (diff i j) f))‖
  have hf (i j : Fin H) : F i j ≤ 1 :=
    Periodic.avg_norm _ (fun _ => (wave_norm _ _).le)
  have hh (i j : Fin H) (h : (16*(M:ℝ))⁻¹ < F i j) : diff i j ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (diff_lt i j),?_⟩
    rw [Large,Nat.cast_mul,Nat.cast_ofNat]
    exact h.le
  have h₁ := (Dense.energy hit hM hH he).trans ((energy_upper e L H f).trans
    (pair_bound hH (by positivity) F hf hh))
  refine ⟨A,Finset.filter_subset _ _,?_,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  have h₂ : H ≤ 16*(M:ℝ)*A.card := by
    field_simp at h₁
    linarith
  exact_mod_cast h₂

end SarnakK.PrimeTransfer.MarkWave.Weyl
