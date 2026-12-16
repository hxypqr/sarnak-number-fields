module

public import SarnakK.Sampling

/-!
# Coding a sparse sample of a sign word

Store at most m labelled sites from the ambient box, padding with
empty slots. The decoder can set every unrecorded sign to false.
Only summands whose full set of queries was recorded are retained.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open scoped Classical

variable {K : Type} [DecidableEq K] {V M : Finset K} {m : ℕ}

abbrev MaskCode (V : Finset K) (m : ℕ) := Fin m → Option (↥V × Bool)

omit [DecidableEq K] in
theorem card_maskCode (V : Finset K) (m : ℕ) :
    Fintype.card (MaskCode V m) = (V.card * 2 + 1) ^ m := by
  simp [MaskCode, Fintype.card_prod]

def recorded (c : MaskCode V m) (x : K) (b : Bool) : Prop :=
  ∃ j : Fin m, ∃ v : ↥V, c j = some (v,b) ∧ v.val = x

def recordedSites (c : MaskCode V m) : Finset K :=
  V.filter fun x => ∃ b, recorded c x b

def recordedBits (c : MaskCode V m) (x : K) : Bool :=
  decide (recorded c x true)

omit [DecidableEq K] in
theorem encode_mask (hV : M ⊆ V) (hm : M.card ≤ m) (f : K → Bool) :
    ∃ c : MaskCode V m, recordedSites c = M ∧ ∀ x ∈ M, recordedBits c x = f x := by
  let label (z : ↥M) : ↥V × Bool := (⟨z.val,hV z.property⟩,f z.val)
  let c : MaskCode V m := fun j =>
    if hj : j.val < M.card then some (label (M.equivFin.symm ⟨j.val,hj⟩)) else none
  have spec (x : K) (b : Bool) : recorded c x b ↔ x ∈ M ∧ f x = b := by
    constructor
    · rintro ⟨j,v,hj,rfl⟩
      unfold c at hj
      split at hj
      · rename_i h
        let z := M.equivFin.symm ⟨j.val,h⟩
        have he : label z = (v,b) := Option.some.inj hj
        have hx : z.val = v.val := congrArg (fun y : ↥V × Bool => y.1.val) he
        have hf : f z.val = b := congrArg Prod.snd he
        rw [← hx]
        exact ⟨z.property,hf⟩
      · contradiction
    · rintro ⟨hx,rfl⟩
      let z : ↥M := ⟨x,hx⟩
      let k := M.equivFin z
      refine ⟨⟨k.val,k.isLt.trans_le hm⟩,⟨x,hV hx⟩,?_,rfl⟩
      change (if h : k.val < M.card then some (label (M.equivFin.symm ⟨k.val,h⟩))
        else none) = _
      rw [dite_eq_left k.isLt]
      change some (label (M.equivFin.symm (M.equivFin z))) = _
      rw [Equiv.symm_apply_apply]
  refine ⟨c,?_,?_⟩
  · ext x
    rw [recordedSites,Finset.mem_filter]
    exact ⟨fun h => ((spec x h.2.choose).mp h.2.choose_spec).1,
      fun h => ⟨hV h, f x, (spec x (f x)).mpr ⟨h,rfl⟩⟩⟩
  · intro x hx
    unfold recordedBits
    cases h : f x <;> simp [spec,hx,h]

variable [Field K]

/-- The full input sign vector can be discarded after the sample is stored. -/
theorem estimate_recorded (J D : Finset K) (i : K) (θ w : ℝ)
    (a : K → (K → Bool) → ℝ)
    (hl : ∀ d ∈ D, ∀ f g : K → Bool, (∀ x ∈ sites J i d, f x = g x) → a d f = a d g)
    (c : MaskCode V m) (f : K → Bool) (hc : recordedSites c = M)
    (hf : ∀ x ∈ M, recordedBits c x = f x) :
    estimate J D i θ (fun d => a d (recordedBits c)) w (recordedSites c) =
      estimate J D i θ (fun d => a d f) w M := by
  rw [hc]
  unfold estimate
  refine congrArg (· / w) (Finset.sum_congr rfl fun d hd => ?_)
  by_cases he : sites J i d ⊆ M
  · exact congrArg (fun z : ℝ => z * (keep (sites J i d) M / θ ^ J.card))
      (hl d hd _ f (fun x hx => hf x (he hx)))
  · simp [keep,he]

end SarnakK.Sampling
