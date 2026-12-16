module

public import SarnakK.MarkWaveFibreRange

/-!
# Quantitative row comparison for the graded dictionary
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : BallSupply K} {Φ : Finset Letter → ℕ → Prop}
    {S : Set (𝓞 K → ℂ)} {T : Finset Letter} {d : Grades}

theorem Dictionary.rows (D : Dictionary S) (h : RangeProbeOn A e S Φ)
    (hF : ∀ i, (D.entry i).Range A e Φ) : RangeRows A e S := by
  intro C hC u hu hp
  obtain ⟨U,v,t,τ,hv,ht,hτ,hτ',hU,hΦ,hd⟩ := h C hC u hu hp
  have h₀ : RealTowerBound (fun n => (D.price (τ n) (C*u n))⁻¹) := by
    have hr : RealTowerBound (fun n => (u n:ℝ)) := ⟨u,hu,fun _ => le_rfl⟩
    have h₁ := (RealTowerBound.const (8*C*(Fintype.card D.I+1:ℝ))).mul hr
      (fun n => Nat.cast_nonneg _)
    refine (h₁.mul hτ' (fun n => (inv_pos.mpr (hτ n)).le)).mono fun n => ?_
    rw [price,inv_div,div_eq_mul_inv]
    exact le_of_eq (by ring)
  obtain ⟨g,hg,hg'⟩ := h₀
  let q := fun n => u n + v n + g n + steps (τ n)
  have hq : TowerBound q := ((hu.add hv).add hg).add (steps_bound hτ hτ')
  have h₁ : ∀ n, u n ≤ q n := fun n => by unfold q; omega
  have h₂ : ∀ n, 0 < q n := fun n => (hp n).trans_le (h₁ n)
  obtain ⟨l,hl,hl'⟩ := D.threshold hF hq h₂
  refine ⟨_,ht.maximum hl,?_⟩
  intro n i hi k hk hk' P _ ξ m H hm
  obtain ⟨hit,hil⟩ := max_le_iff.mp hi
  have hc : A.Cell i ξ (q n:ℝ)⁻¹ P := by
    have hv' := inv_anti₀ (Nat.cast_pos (α := ℝ) |>.mpr (hp n)) (Nat.cast_le.mpr (h₁ n))
    exact ⟨H.1,H.2.1,(div_le_div_of_nonneg_right hv' (by positivity)).trans H.2.2.1,H.2.2.2⟩
  have h₃ : v n ≤ q n := by unfold q; omega
  have h₄ : 1 ≤ C*(u n:ℝ) :=
    one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hp n)
  have h₅ : (q n:ℝ)⁻¹ ≤ D.price (τ n) (C*u n) :=
    (inv_le_comm₀ (Nat.cast_pos.mpr (h₂ n)) (D.price_pos (hτ n) h₄)).mpr
      ((hg' n).trans (Nat.cast_le.mpr (by unfold q; omega)))
  obtain ⟨j,hj,hj'⟩ := hΦ n
  refine ⟨τ n,hτ n,_,hd n i hit k hk hk' H hm,
    D.lift_rows H.prime (hτ n) (ratio_pos i).le h₄ ?_⟩
  intro z b
  exact LiftComparison.weaken
    (hl' n i hil b hc hm (hk'.trans (h₁ n)) (fun a ha => (hU n a ha).mono h₃)
      ⟨j,hj.trans h₃,hj'⟩ z (steps_pos _) (by unfold q; omega)) h₅

theorem graded_rows (h : RangeProbeOn A e (weightedWaves e T d) Φ)
    (hT : ∀ b ∈ T, 0 < b.data.dim → (Fibre.graded e d b).Range A e Φ) :
    RangeRows A e (weightedWaves e T d) := by
  apply (gradedDictionary e T d).rows h
  rintro (_|b)
  · let _ : Subsingleton (Fibre.constant K 1 norm_one.le).X := inferInstanceAs (Subsingleton Unit)
    exact Fibre.singleton_range (G := Fibre.constant K 1 norm_one.le)
      ⟨fun _ => (),Set.mem_univ _⟩
  rcases Nat.eq_zero_or_pos b.val.data.dim with h₀|h₁
  · exact Fibre.graded_zero d h₀
  exact hT b.val b.property h₁

end SarnakK.PrimeTransfer.MarkWave
