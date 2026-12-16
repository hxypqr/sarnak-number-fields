module

public import SarnakK.RaisingBridgeDeficit

/-!
# Pair information as an entropy drop

The refined observation need not have a product type. It suffices
that its fibers are precisely the intersections with the second
label fibers. This permits inserting a coordinate in a finite tuple,
even if the coordinate was already present.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real Information
open scoped Classical

variable {X Y Z O R : Type} [Fintype X] [Fintype Y] [Fintype Z]

def pairKL (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O) : ℝ :=
  ∑ x, p x * ∑ v, posterior p (fun y => (a y,b y)) o x v *
    log (posterior p (fun y => (a y,b y)) o x v /
      (posterior p a o x v.1 * posterior p b o x v.2))

theorem pairKL_sample (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (hp : ∀ x, 0 ≤ p x) :
    pairKL p a b o = ∑ x, p x *
      log (posterior p (fun y => (a y,b y)) o x (a x,b x) /
        (posterior p a o x (a x) * posterior p b o x (b x))) := by
  refine posterior_transfer p (fun y => (a y,b y)) o hp
    (fun x v => log (posterior p (fun y => (a y,b y)) o x v /
      (posterior p a o x v.1 * posterior p b o x v.2))) ?_
  intro x y h
  rw [posterior_congr p _ o h, posterior_congr p a o h, posterior_congr p b o h]

omit [Fintype Y] [Fintype Z] in
theorem joint_factor (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O) (r : X → R)
    (hp : ∀ y, 0 ≤ p y) (hr : ∀ y x, r y = r x ↔ o y = o x ∧ b y = b x)
    {x : X} (hx : 0 < p x) :
    posterior p (fun y => (a y,b y)) o x (a x,b x) =
      posterior p a r x (a x) * posterior p b o x (b x) := by
  have hden : posterior p b o x (b x) = fiberMass p r x / fiberMass p o x := by
    unfold posterior fiberMass
    refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => ?_)
    rw [hr]
    by_cases h₁ : o y = o x <;> by_cases h₂ : b y = b x <;> simp [h₁,h₂]
  rw [hden, ← mul_div_assoc]
  unfold posterior
  rw [div_mul_cancel₀ _ (fiberMass_pos p r hp hx).ne']
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => ?_)
  rw [hr, Prod.mk.injEq]
  by_cases h₁ : o y = o x <;> by_cases h₂ : b y = b x <;> simp [h₁,h₂]

theorem pairKL_drop (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O) (r : X → R)
    (hp : ∀ y, 0 ≤ p y) (hr : ∀ y x, r y = r x ↔ o y = o x ∧ b y = b x) :
    pairKL p a b o = conditionalEntropy p a o - conditionalEntropy p a r := by
  rw [pairKL_sample p a b o hp, entropy_decrement p a o r hp
    (fun y x h => ((hr y x).mp h).1)]
  let g (x : X) (v : Y) := log (posterior p a r x v / posterior p a o x v)
  have hg (x y : X) (h : r x = r y) : g x = g y := by
    unfold g
    rw [posterior_congr p a r h, posterior_congr p a o ((hr x y).mp h).1]
  rw [posterior_transfer p a r hp g hg]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (hp x).eq_or_lt with h | h
  · simp [← h]
  rw [joint_factor p a b o r hp hr h,
    mul_div_mul_right _ _ (posterior_sample_pos p b o hp h).ne']

theorem pairKL_nonneg (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (hp : ∀ y, 0 ≤ p y) : 0 ≤ pairKL p a b o := by
  let r (x : X) := (o x,b x)
  rw [pairKL_drop p a b o r hp (fun y x => by simp [r]),
    entropy_decrement p a o r hp (fun y x h => congrArg Prod.fst h)]
  refine Finset.sum_nonneg fun x _ => ?_
  rcases (hp x).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨hn,h1⟩ := posterior_law p a o hp h
  obtain ⟨hn',h1'⟩ := posterior_law p a r hp h
  refine mul_nonneg h.le ?_
  exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (hellinger_le_kl Finset.univ _ _ (fun v _ => hn' v) (fun v _ => hn v)
      (fun v _ => posterior_positive p a o r hp (fun y z he => congrArg Prod.fst he) h v)
      (h1'.trans h1.symm))

end SarnakK.PrimeTransfer
