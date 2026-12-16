module

public import SarnakK.RaisingBridgeVerticalFamily

/-!
# Choosing one vertical mode or descending through a central quotient
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw Vertical

local notation "𝕋" => AddCircle (1:ℝ)
namespace VerticalLine
variable {p : Presentation} {M : Realization p} {s D N : ℕ}
    {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)} {e : Coordinates K}
    {x : ι → 𝓞 K} {L X H β c : ℝ} {k : ℕ} {f : 𝓞 K → ℂ}
    {ψ : ι → 𝓞 K → ℂ} {F : ι → Space p.dim → ℂ} {u : VerticalLine M s D}

open KernelGrowth

def budget (s : ℕ) := price s * (price s + jointPower s (width s))

theorem price_pos (s : ℕ) : 0 < price s := by unfold price; omega
theorem budget_pos (s : ℕ) : 0 < budget s :=
  Nat.mul_pos (price_pos s) ((price_pos s).trans_le (Nat.le_add_right _ _))

def Chosen (M : Realization p) (s D : ℕ) (j : Fin p.dim) (Z : ι → Space p.dim → ℂ) : Prop :=
  (∃ w : VerticalLine M s D, ∀ i, w.Fixed (Z i)) ∨
  (SingleCenter M j ∧ ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ D ∧
    ∀ i x t, Z i (M.law.coord (x*M.law.axis j t)) =
      fourier l (t:𝕋) * Z i (M.law.coord x))

set_option maxHeartbeats 800000 in
theorem choose {j : Fin p.dim} (h : Good M s D) (hj : ∀ i, i ≤ j)
    (hcenter : CenterCertificate M j D) (hi : (integer_height Unit s).choose ≤ D)
    (hc : (PowerPath.integer_modulus s).choose ≤ D) (hx : 0 ≤ X)
    (hF : ∀ i, p.chart.Observable p.L (F i)) (g : ι → 𝓞 K → Space p.dim)
    (hψ : ∀ i n, ‖ψ i n‖ ≤ 1)
    (hm : 2 * (∑ i, ∑ n ∈ annulus K (2*L) X with n ∈ I i, ‖f n‖) ≤ (D:ℝ)*X^dK)
    (ht : X^dK/D ≤ windowTotal I L X f ψ (fun i => F i ∘ g i)) :
    ∃ Z : ι → Space p.dim → ℂ, (∀ i, p.chart.Observable p.L (Z i)) ∧
      Chosen M s (D^budget s) j Z ∧
      X^dK/(↑(D^budget s):ℝ) ≤ windowTotal I L X f ψ (fun i => Z i ∘ g i) := by
  let T := D^price s
  let E := D^budget s
  have hd : 0 < D := le_trans (by decide) h.two
  have hd' : D ≤ T := Nat.le_self_pow (price_pos s).ne' _
  have ht' : T^price s ≤ E := by
    unfold T E budget
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hd (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have ht'' : T^jointPower s (width s) ≤ E := by
    unfold T E budget
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hd (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have he : T ≤ E := (Nat.le_self_pow (price_pos s).ne' _).trans ht'
  have hE : D ≤ E := hd'.trans he
  obtain ⟨v,hj',hv⟩ := final_axis h.size hd hj
  obtain ⟨l,hl,h₁,hh⟩ := v.select h hc hx hF g hψ hm ht
  let Y i := v.component l (F i)
  have hY (i) : v.Character l (Y i) := v.character l (hF i)
  have hcorr : X^dK/(E:ℝ) ≤ windowTotal I L X f ψ (fun i => Y i ∘ g i) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr he)).trans hh
  by_cases hl' : l = 0
  · subst l
    exact ⟨Y,h₁,Or.inl ⟨v.raise hE,fun i => (hY i).zero⟩,hcorr⟩
  by_cases hn : SingleCenter M j
  · have hle : l.natAbs ≤ E :=
      (hl.le.trans (Nat.pow_le_pow_right hd (Nat.le_add_left _ 2))).trans he
    refine ⟨Y,h₁,Or.inr ⟨hn,l,hl',hle,?_⟩,hcorr⟩
    intro i x t
    rw [← hv]
    exact hY i x t
  obtain ⟨u,hu⟩ := earlier h.size hcenter hn
  have h' : Good M s T :=
    ⟨h.size.mono le_rfl hd',h.two.trans hd',h.degree.trans hd',h.card.trans hd'⟩
  have hd₁ := Nat.cast_le (α := ℝ) |>.mpr hd'
  obtain ⟨m,hk,h₂,hh'⟩ := (u.raise hd').select h' (hc.trans hd₁) hx h₁ g hψ
    (hm.trans (mul_le_mul_of_nonneg_right hd₁ (by positivity))) hh
  have hle : l.natAbs ≤ T^width s := hl.le.trans (Nat.pow_le_pow_left hd' _)
  have he' : (u.raise hd').j < (v.raise hd').j := hu.trans_le hj'.symm.le
  obtain ⟨w,hw⟩ := (u.raise hd').fixed_of_pair (v.raise hd') h' (hi.trans hd')
    he' hl' hk.le hle
  refine ⟨fun i => (u.raise hd').component m (Y i),h₂,Or.inl ⟨w.raise ht'',fun i => ?_⟩,?_⟩
  · exact hw _ ((u.raise hd').character m (h₁ i)) ((hY i).preserve _ _)
  exact (div_le_div_of_nonneg_left (by positivity) (by unfold T; positivity)
    (Nat.cast_le.mpr ht')).trans hh'

end VerticalLine
end SarnakK.PrimeTransfer
