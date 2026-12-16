module

public import SarnakK.DetectKVdc

/-! # Many differences of a large polynomial phase remain large -/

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


open AddCircle Vertical
open scoped ComplexConjugate

variable {C H L M : ℕ} {x : 𝓞 K}

def wave (f : 𝓞 K → ℝ) (t : 𝓞 K) := fourier 1 (f t : 𝕋)

def delta (f : 𝓞 K → ℝ) (x : 𝓞 K) (t : 𝓞 K) := f (t+x)-f t

def Large (e : Coordinates K) (L M : ℕ) (f : 𝓞 K → ℝ) :=
  (M:ℝ)⁻¹ ≤ ‖mean e L (wave f)‖

omit [NumberField K] in
theorem wave_norm (f : 𝓞 K → ℝ) (t : 𝓞 K) : ‖wave f t‖ = 1 := Circle.norm_coe _

omit [NumberField K] in
theorem wave_delta (f : 𝓞 K → ℝ) (x : 𝓞 K) : wave (delta f x) = corr (wave f) x := by
  funext t
  rw [wave,delta,sub_eq_add_neg,coe_add,fourier_arg_add,coe_neg,corr,wave,wave,
    fourier_apply (x := -(f t : 𝕋)),smul_neg,fourier_neg']

theorem many (hM : 0 < M) (hL : 16*(C+1)*M^2 ≤ L)
    (hx : Translation e x C) {f : 𝓞 K → ℝ} (hm : Large e L M f) :
    ∃ A ⊆ Finset.range L, L ≤ 512*(C+1)*M^4*A.card ∧
      ∀ k ∈ A, Large e L (16*M^2) (delta f (k • x)) := by
  let b := 16*(C+1)*M^2
  let H := L/b
  have hb : 0 < b := by unfold b; positivity
  have hl : 0 < L := hb.trans_le hL
  have hh : 0 < H := Nat.div_pos hL hb
  have h₁ : H*b ≤ L := Nat.div_mul_le_self _ _
  have h₂ : L ≤ 2*H*b := by
    have h' : L < (H+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self H)
    exact h'.le.trans (Nat.mul_le_mul_right b (by omega))
  have he : (H:ℝ)*C/L ≤ (16*(M:ℝ)^2)⁻¹ := by
    have h' : H*C*(16*M^2) ≤ L :=
      calc
        _ = H*(16*C*M^2) := by ring
        _ ≤ H*b := by unfold b; gcongr; omega
        _ ≤ L := h₁
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast h'
  let A := hits e L H M (wave f) x
  have hc : H ≤ 16*M^2*A.card := count_hits hM hh hl hx (fun t => (wave_norm f t).le) he hm
  refine ⟨A,(Finset.filter_subset _ _).trans (Finset.range_mono (Nat.div_le_self _ _)),?_,?_⟩
  · calc
      L ≤ 2*H*b := h₂
      _ ≤ 2*(16*M^2*A.card)*b := by gcongr
      _ = 512*(C+1)*M^4*A.card := by unfold b; ring
  intro k hk
  rw [Large,wave_delta,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (Finset.mem_filter.mp hk).2

end SarnakK.PrimeTransfer.MarkWave.Weyl
