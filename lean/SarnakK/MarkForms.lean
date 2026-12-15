module

public import SarnakK.CommonGrid

/-!
# Excluding approximation at all unmarked products

An unscaled exclusion on the inner box and quantitative bounds on
multiplication suffice. No pairwise exclusion assumption is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open scoped NumberField BigOperators Classical
open SarnakK.Overlap

variable {K ι J : Type} [Field K] [NumberField K] [Fintype ι]

def LabelWord (P : Finset (𝓞 K)) (A : List (𝓞 K)) : Prop :=
  A.length ∈ Finset.Icc 1 2 ∧ ∀ p ∈ A, p ∈ P

theorem mark_forms (P : Finset (𝓞 K)) (hprime : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hinj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (b : Module.Basis ι ℤ (𝓞 K)) (c : 𝓞 K) (F : Finset J) (g : J → 𝓞 K → ℝ)
    {I L D : ℤ} {d k : ℕ} {H : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hg : ∀ j ∈ F, LineDegree d (g j))
    (hexcl : ∀ j ∈ F, ¬ Fits b c I d (rayCost d * H) (g j) 1)
    (hgap : ∀ i : ℕ, 0 < i → i ≤ d → 2 ^ i * (2*H) < (k : ℝ) ^ i * (i.factorial : ℝ))
    (hL : ∀ A, LabelWord P A → I + ((d : ℤ) * belowProduct A + 1) * belowProduct A ≤ L)
    (hm : ∀ A B, LabelWord P A → LabelWord P B →
      ∀ i j, |b.equivFun (A.prod * B.prod * b j) i| ≤ D)
    (hsize : ∀ A B, LabelWord P A → LabelWord P B →
      ((belowProduct A * belowProduct B : ℕ) : ℤ) +
        ((d : ℤ) * k) * (Fintype.card ι * ((d : ℤ) * D)) ≤ L) :
    ∃ C : Finset ℕ, C.card ≤ 2 * F.card ∧
      (markedLabels P C).card ≤ 2 * F.card * Module.finrank ℚ K ∧
      ∀ j ∈ F, ∀ A, LabelWord P A → (∀ p ∈ A, p ∉ markedLabels P C) →
        ¬ Fits b c L d H (g j) A.prod := by
  let bad (j : J) (A : List (𝓞 K)) := LabelWord P A ∧ Fits b c L d H (g j) A.prod
  have hpair : ∀ j ∈ F, ∀ A B, bad j A → bad j B →
      ¬ Disjoint (labelColours A) (labelColours B) := by
    intro j hj A B ha hb hc
    have hpa := fun p hp => hprime p (ha.1.2 p hp)
    have hpb := fun p hp => hprime p (hb.1.2 p hp)
    have hdiv : A.prod * B.prod ∣ ((belowProduct A * belowProduct B : ℕ) : 𝓞 K) := by
      rw [Nat.cast_mul]
      exact mul_dvd_mul (divides_below_product A hpa) (divides_below_product B hpb)
    obtain ⟨z,hz⟩ := common_grid b c (A.prod * B.prod)
      (Nat.mul_pos (below_pos A hpa) (below_pos B hpb)) hdiv hD (hm A B ha.1 hb.1)
      (d := d) (k := k) (hsize A B ha.1 hb.1)
    exact hexcl j hj (disjoint_fit b c hH (hg j hj) A B hpa hpb hc
      (hL A ha.1) hgap z hz ha.2 hb.2)
  obtain ⟨C,hC,hit⟩ := forbidden_colours F labelColours bad (r := 2)
    (fun _ _ A hA => (labelColours_card A).trans (Finset.mem_Icc.mp hA.1.1).2) hpair
  refine ⟨C,hC,?_,?_⟩
  · exact (markedLabels_card P C hprime hinj).trans (Nat.mul_le_mul_right _ hC)
  · intro j hj A hA hu hfit
    refine hit j hj A (labelColours_avoid A C ?_) ⟨hA,hfit⟩
    exact fun p hp he => hu p hp (Finset.mem_filter.mpr ⟨hA.2 p hp,he⟩)

end SarnakK.Forms
