module

public import SarnakK.SampleDictionary

/-!
# Selecting a dictionary word measurably

Once the record and the binary observations in the finite ambient
box are known, a choice on a finite table suffices. Neither selection
nor the loss uses the signs outside that box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open scoped Classical

variable {K T : Type} [DecidableEq K] [Field K] {J V : Finset K} {θ : ℝ}

theorem Record.loss_congr (r : Record J V) {f g : K → Bool}
    (he : ∀ x ∈ V, f x = g x) (v : K → ℝ) : r.loss f v = r.loss g v := by
  unfold loss
  refine Finset.sum_congr rfl fun i hi => ?_
  have he' : (∑ d ∈ r.D i, r.a i d f) = ∑ d ∈ r.D i, r.a i d g := by
    exact Finset.sum_congr rfl fun d hd => r.depends i hi d hd f g
      (fun x hx => he x (r.sub (r.queries i hi d hd hx)))
  unfold truncated
  rw [he']

variable [Fintype T]

theorem dictionary_cost [Nonempty T] (r : T → Record J V) (θ : ℝ) (m : ℕ) :
    Real.log (2 * ((dictionary r θ m).card : ℝ)) ≤
      Real.log (2 * (Fintype.card T : ℝ)) + m * Real.log ((V.card : ℝ) * 2 + 1) := by
  have hn : (dictionary r θ m).Nonempty := by
    let z : T × MaskCode V m := (Classical.arbitrary T, fun _ => none)
    exact ⟨(r z.1).decode θ z.2, Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩
  have hc : ((dictionary r θ m).card : ℝ) ≤
      Fintype.card T * ((V.card : ℝ) * 2 + 1) ^ m := by
    exact_mod_cast dictionary_card r θ m
  have ht : 0 < Fintype.card T := Fintype.card_pos
  have hd := Finset.card_pos.mpr hn
  refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [← mul_assoc, Real.log_mul (by positivity) (by positivity),Real.log_pow]

theorem measurable_dictionary [MeasurableSpace T] [MeasurableSingletonClass T]
    {X : Type} [MeasurableSpace X] (r : T → Record J V) (hJ : ∀ s ∈ J, s ≠ 0)
    (hθ : 0 < θ) (h1 : θ ≤ 1) {U S E : ℝ} (hU : 0 < U) (hs : 0 < S) (he : 0 < E)
    (hw : ∀ t, ∀ i ∈ (r t).active, U ≤ (r t).w i)
    (hsize : ∀ t, (r t).eligible.card * θ ≤ S)
    (hE : ∀ t, (∑ i ∈ (r t).active, (r t).ρ i) * ((J.card : ℝ) ^ 2 / (U * θ ^ J.card)) ≤ E)
    {m : ℕ} (hm : 2 * S ≤ m) (t : X → T) (f : X → K → Bool)
    (ht : Measurable t) (hf : ∀ i ∈ V, Measurable (fun x => f x i)) :
    ∃ v : X → K → ℝ, Measurable v ∧
      ∀ x, v x ∈ dictionary r θ m ∧ (r (t x)).loss (f x) (v x) ≤ 2 * E := by
  let expand (p : ↥V → Bool) (i : K) := if hi : i ∈ V then p ⟨i,hi⟩ else false
  let input (x : X) : T × (↥V → Bool) := (t x, fun i => f x i.val)
  have hi : Measurable input :=
    ht.prodMk (measurable_pi_iff.mpr fun i => hf i.val i.property)
  have hex (z : T × (↥V → Bool)) :=
    dictionary_approximates r hJ hθ h1 hU hs he hw hsize hE hm z.1 (expand z.2)
  choose table htable hcost using hex
  refine ⟨table ∘ input,(measurable_of_finite table).comp hi,fun x => ⟨htable (input x),?_⟩⟩
  have heq : ∀ i ∈ V, f x i = expand (input x).2 i := by
    intro i hi'
    simp [expand,input,hi']
  rw [(r (t x)).loss_congr heq]
  exact hcost (input x)

end SarnakK.Sampling
