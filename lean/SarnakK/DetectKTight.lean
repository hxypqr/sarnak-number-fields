module

public import SarnakK.DetectKFejerCount

/-! # Recurrence at precision ε yields coefficients at precision ε divided by scale -/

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


variable {D : ℕ} {x : ℝ} {S : Finset ℕ}

def Tight (L j B : ℕ) (ε x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ Near (q*x) (B*ε/(L:ℝ)^j)

theorem Tight.mono (h : Tight L j B ε x) (hb : B ≤ D) (he : 0 ≤ ε) :
    Tight L j D ε x := by
  obtain ⟨q,hq,hq',hh⟩ := h
  exact ⟨q,hq,hq'.trans hb,hh.mono (by gcongr)⟩

theorem precision (hb : 0 < B) (he : 0 < ε) (h : 16*(B:ℝ)*ε ≤ 1) :
    ∃ H : ℕ, B ≤ H ∧ 16*(H:ℝ)*ε ≤ 1 ∧ 1 ≤ 32*(H:ℝ)*ε := by
  let H := ⌊1/(16*ε)⌋₊
  have hh : B ≤ H := by
    rw [show H = ⌊1/(16*ε)⌋₊ from rfl,Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
    linarith
  have hu : (H:ℝ) ≤ 1/(16*ε) := Nat.floor_le (by positivity)
  have hl : 1/(16*ε) < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hb.trans_le hh
  rw [le_div_iff₀ (by positivity)] at hu
  rw [div_lt_iff₀ (by positivity)] at hl
  exact ⟨H,hh,by linarith,by nlinarith⟩

theorem tight_gain (hD : 0 < D) (hj : 0 < j) (hL : gainCost D B B ≤ L)
    (hH : gainCost D B B ≤ H) (he : 1 ≤ 32*(H:ℝ)*ε)
    (hq : 0 < q) (hq' : q ≤ B) (hs : S ⊆ Finset.range H) (hS : H ≤ D*S.card)
    (hit : ∀ i ∈ S, Near ((i:ℝ)*(q*x)) (B/(L:ℝ)^j)) :
    Tight L j (32*gainCost D B B) ε x := by
  have hl : 8*D ≤ H := by unfold gainCost at hH; omega
  have hp : 0 < H := by omega
  have hp' : 0 < L := by unfold gainCost at hL; omega
  have hσ : 512*(D:ℝ)^2*(B/(L:ℝ)^j) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    have h : 512*D^2*B ≤ L := by unfold gainCost at hL; omega
    exact_mod_cast h.trans (Nat.le_self_pow hj.ne' L)
  obtain ⟨a,ha,ha',b,hb⟩ := vinogradov hD hl hs hS (by positivity) hσ hit
  refine ⟨a*q,by positivity,(Nat.mul_le_mul ha' hq').trans (by unfold gainCost; omega),b,?_⟩
  have hw : 16*D*a*B ≤ gainCost D B B := by
    refine (Nat.mul_le_mul_right B (Nat.mul_le_mul_left (16*D) ha')).trans ?_
    unfold gainCost
    omega
  rw [Nat.cast_mul,mul_assoc,Nat.cast_mul,Nat.cast_ofNat,← mul_le_mul_iff_right₀
    (by positivity : (0:ℝ) < H)]
  refine hb.trans ?_
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (gainCost D B B:ℝ) := by exact_mod_cast hw
    _ ≤ (gainCost D B B:ℝ) * (32*H*ε) := le_mul_of_one_le_right (by positivity) he
    _ = _ := by ring

end SarnakK.PrimeTransfer.MarkWave.Weyl
