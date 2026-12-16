module

public import SarnakK.MarkWaveControl
public import SarnakK.MarkWaveBase

/-!
# Coordinates and Lipschitz estimates for clipped product tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k N r s u v : ℕ} {P : Finset (𝓞 K)} {G : Fibre K} {w : Track ↥(cube e N)}

theorem dot_dist {b c : ℂ} (a d : ℂ) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |dot a b - dot c d| ≤ ‖a-c‖ + ‖b-d‖ := by
  have h : dot a b - dot c d = dot (a-c) b + dot c (b-d) := by
    simp [dot]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ((dot_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hb)) ((dot_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hc)))

theorem Fibre.tests_allowed (hw : Controlled w.read r u) (hg : Controlled G.read s u)
    (hk : k ≤ v) (hu : u+u ≤ v) (hp : 0 < v) :
    ∃ a : w.Y × G.X → Space (r+s), (∀ x, ‖a x‖ ≤ 1) ∧
      ∀ F ∈ (G.problem k P w).tests, Allowed e N a v F := by
  obtain ⟨b,hb,hd⟩ := hw
  obtain ⟨c,hc,he⟩ := hg
  let a : w.Y × G.X → Fin r ⊕ Fin s → ℝ := fun x => Sum.elim (b x.1) (c x.2)
  have ha : ∀ x, ‖a x‖ ≤ 1 := by
    intro x
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (i|j)
    · exact (norm_le_pi_norm (b x.1) i).trans (hb x.1)
    exact (norm_le_pi_norm (c x.2) j).trans (hc x.2)
  obtain ⟨t,ht,ht'⟩ := pad_coordinates
    (by simp : Fintype.card (Fin r ⊕ Fin s) ≤ r+s) a ha
  refine ⟨t,ht,?_⟩
  rintro _ ⟨z,hz,B,rfl⟩
  let D : Fin v → LinearCut K := fun i => if h : i.val < k then B ⟨i.val,h⟩ else 0
  refine ⟨?_,1,by decide,hp,D,?_⟩
  · intro i x
    refine (dot_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (w.bounded _)).trans ?_)
    split
    · rw [norm_mul,hz,one_mul]
      exact G.bounded _
    simp
  intro i j _ hcut x y
  have hcut' : (∀ m, cutAt (B m) i.val) ↔ (∀ m, cutAt (B m) j.val) :=
    forall_congr' fun m => by simpa [D,m.isLt] using hcut (Fin.castLE hk m)
  simp only [evaluate,hcut']
  split
  · have h₁ : ‖b x.1 - b y.1‖ ≤ ‖t x - t y‖ := by
      refine le_trans ?_ (ht' x y)
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      exact fun l => norm_le_pi_norm (a x-a y) (.inl l)
    have h₂ : ‖c x.2 - c y.2‖ ≤ ‖t x - t y‖ := by
      refine le_trans ?_ (ht' x y)
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      exact fun l => norm_le_pi_norm (a x-a y) (.inr l)
    refine (dot_dist _ _ (w.bounded _) (by rw [norm_mul,hz,one_mul]; exact G.bounded _)).trans ?_
    rw [← mul_sub,norm_mul,hz,one_mul]
    refine (add_le_add ((he _ _).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
      ((hd _ _).trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)))).trans ?_
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul (Nat.cast_le.mpr hu) (le_add_of_nonneg_left (norm_nonneg _))
      (norm_nonneg _) (Nat.cast_nonneg _)
  simp [dot]
  positivity

end SarnakK.PrimeTransfer.MarkWave
