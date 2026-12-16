module

public import SarnakK.DetectKWeyl

/-! # Smooth and rational factorization of an arbitrary large scalar phase -/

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


open AddCircle

theorem family (e : Coordinates K) (d : ℕ) : Family e d id := by
  obtain ⟨E,hE⟩ := Family.sum (e := e) (d := d) (Finset.range d)
    (fun i => i+1) (fun i hi =>
      ⟨Nat.succ_pos _,Finset.mem_range.mp hi,inverse e d _ (Nat.succ_pos _) (Finset.mem_range.mp hi)⟩)
  refine ⟨E,?_⟩
  intro M L hM hL f hf hm
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := hE M L hM hL f hf hm
  have he := parts_recover hf
  rw [Finset.sum_range_succ'] at he
  refine ⟨q,hq,hq',R,hR,hz,hr,?_⟩
  intro x y hx hy
  change (L:ℝ)*|(f-R) x-(f-R) y| ≤ _
  rw [← he,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,
    (part_form hf 0).constant x,(part_form hf 0).constant y]
  convert hs x y hx hy using 3
  rw [Pi.sub_apply,Pi.sub_apply]
  ring

theorem decompose (e : Coordinates K) (d : ℕ) :
    ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ f : 𝓞 K → ℝ,
      (Terms.monomials e d).Spans f →
      (M:ℝ)⁻¹ ≤ ‖cubeMean e L (fun x : ℝ => fourier 1 (x : 𝕋)) f‖ →
      ∃ q : ℕ, 0 < q ∧ q ≤ M^E ∧ ∃ S R : 𝓞 K → ℝ,
        (Terms.monomials e d).Spans S ∧ (Terms.monomials e d).Spans R ∧
        S 0 = f 0 ∧ R 0 = 0 ∧ f = S+R ∧ Regular e L (M^E) S ∧ Rational q R := by
  obtain ⟨E,hE⟩ := family e d
  refine ⟨E,?_⟩
  intro M L hM hL f hf hm
  rw [← cube_average] at hm
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := hE M L hM hL f hf hm
  refine ⟨q,hq,hq',f-R,R,?_,hR,by simp [hz],hz,(sub_add_cancel _ _).symm,?_,hr⟩
  · change (Terms.monomials e d).Spans (fun t => f t - R t)
    simpa only [sub_eq_add_neg,neg_mul,one_mul] using hf.plus (hR.scalar (-1))
  exact hs.mono (by rw [Nat.cast_pow])

end SarnakK.PrimeTransfer.MarkWave.Weyl
