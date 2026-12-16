module

public import SarnakK.DetectKLinearMean

/-! # A quantitative Weyl inverse theorem on number-field cubes -/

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
variable {M T C : ℕ} {y : 𝓞 K}

theorem bound_linear (hf : (Terms.monomials e (d+1)).Spans f)
    (hM : 0 < M) (hL : 0 < L) (hm : Large e L M f)
    (hs : Split e (d+1) L B (upper d f)) (hc : Translation e y C)
    (hy : ‖rawTime e y‖ ≤ T) (hT : B*T ≤ L) :
    Bound L 1 (B+(8*B*B*T+B*C)*M) (part (d+1) 1 f y) := by
  obtain ⟨q,hq,hq',R,_,_,hr,hs⟩ := hs
  have h₁ := mean_shift hf hr hq hs hL hy ((Nat.mul_le_mul_right T hq').trans hT)
  rw [norm_sub_rev] at h₁
  have h₂ := (hc.nsmul q) L hL (wave f) (fun t => (wave_norm f t).le)
  have h₃ := near_of_mean hM hm ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ h₂))
  refine ⟨q,hq,hq'.trans (Nat.le_add_right _ _),h₃.mono ?_⟩
  push_cast
  rw [pow_one]
  calc
    _ = ((8*(B:ℝ)*q*T+q*C)*M)/L := by ring
    _ ≤ ((8*(B:ℝ)*B*T+B*C)*M)/L := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)

theorem All.first (ih : All e d) (y : 𝓞 K) : Direction e (d+1) 1 y := by
  obtain ⟨I,hI⟩ := ih.family
  obtain ⟨T,hT⟩ := exists_nat_gt ‖rawTime e y‖
  let C := ∑ i, (e y i).natAbs*2
  have hB := Cost.param.pow I
  have hc := ((((Cost.const 8).mul hB).mul hB).mul (Cost.const T)).add (hB.mul (Cost.const C))
  obtain ⟨E,hE⟩ := (hB.add (hc.mul Cost.param)).add (hB.mul (Cost.const T))
  refine ⟨E,?_⟩
  intro M L hM hL f hf hm
  specialize hE M hM
  dsimp only at hE
  have hs := hI M L hM (by omega) f hf hm
  exact (bound_linear hf (by omega) (lt_of_lt_of_le (by positivity) hL)
    hm hs (translation e y) hT.le (by omega)).mono (Nat.le_add_right _ _ |>.trans hE)

theorem inverse (e : Coordinates K) (d : ℕ) : All e d := by
  induction d with
  | zero => intro i hi hi'; omega
  | succ d ih =>
    intro i hi hi' y
    rcases eq_or_lt_of_le (show 1 ≤ i from hi) with rfl | hi
    · exact ih.first y
    exact ih.higher hi hi' y

theorem coefficients (e : Coordinates K) (d : ℕ) (S : Finset (𝓞 K)) :
    ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ f : 𝓞 K → ℝ,
      (Terms.monomials e d).Spans f → Large e L M f →
      ∀ x ∈ S, ∀ j, 0 < j → j ≤ d → Bound L j (M^E) (part d j f x) := by
  have h (p : 𝓞 K × ℕ) (hp : p ∈ S ×ˢ Finset.Icc 1 d) : Direction e d p.2 p.1 := by
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    exact inverse e d _ hj hj' _
  obtain ⟨E,hE⟩ := uniform _ Prod.snd Prod.fst h
  exact ⟨E,fun M L hM hL f hf hm x hx j hj hj' =>
    hE M L hM hL f hf hm (x,j) (Finset.mem_product.mpr ⟨hx,Finset.mem_Icc.mpr ⟨hj,hj'⟩⟩)⟩

end SarnakK.PrimeTransfer.MarkWave.Weyl
