module

public import SarnakK.ColourMatrix
public import SarnakK.ClosedWalkCount

/-!
# Telescoping terminal comparisons around a closed walk

The first column of a word consists of the q labels at the sources.
The second consists of the p labels at the targets. To concatenate
two comparisons we substitute the first column of the second word
in the first comparison, and the second column of the first word
in the second comparison. In particular all integer witnesses remain
in the original lattice. The error bound only uses products shorter
than the total length of the two walks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open Matrix SarnakK.Overlap
open scoped NumberField

variable {K V : Type} [Field K] {ι : Type*} [Fintype ι]

section Ring
variable {R : Type*} [CommRing R]

def act (A : 𝓞 K → Matrix ι ι ℤ) (f : ℤ →+* R) (p : 𝓞 K) (x : ι → R) : ι → R :=
  (A p).map f *ᵥ x

def AtError (A : 𝓞 K → Matrix ι ι ℤ) (f : ℤ →+* R) (M : 𝓞 K) (v r : ι → R) : Prop :=
  ∃ z : ι → ℤ, v = f ∘ (A M *ᵥ z) + r

def pathError (A : 𝓞 K → Matrix ι ι ℤ) (f : ℤ →+* R)
    (go : V → 𝓞 K × 𝓞 K → V) (err : V → 𝓞 K × 𝓞 K → ι → R) :
    V → List (𝓞 K × 𝓞 K) → ι → R
  | _, [] => 0
  | x, e :: w => act A f (w.map Prod.fst).prod (err x e) +
      act A f e.2 (pathError A f go err (go x e) w)

variable {A : 𝓞 K → Matrix ι ι ℤ} {f : ℤ →+* R} {M : 𝓞 K} {x y r s : ι → R}

theorem act_add (a : 𝓞 K) (x y : ι → R) :
    act A f a (x + y) = act A f a x + act A f a y :=
  Matrix.mulVec_add _ _ _

theorem act_sub (a : 𝓞 K) (x y : ι → R) :
    act A f a (x - y) = act A f a x - act A f a y :=
  Matrix.mulVec_sub _ _ _

theorem AtError.add (hx : AtError A f M x r) (hy : AtError A f M y s) :
    AtError A f M (x + y) (r + s) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u + v, ?_⟩
  rw [hu, hv, mulVec_add]
  funext i
  simp only [Pi.add_apply, Function.comp_apply, map_add]
  abel

theorem AtError.sub (hx : AtError A f M x r) (hy : AtError A f M y s) :
    AtError A f M (x - y) (r - s) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u - v, ?_⟩
  rw [hu, hv, mulVec_sub]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub]
  abel

variable [DecidableEq ι]

theorem act_difference (A : 𝓞 K → Matrix ι ι ℤ) (f : ℤ →+* R)
    (p q : 𝓞 K) (x : ι → R) :
    (A p - A q).map f *ᵥ x = act A f p x - act A f q x := by
  have h : (A p - A q).map f = (A p).map f - (A q).map f :=
    map_sub f.mapMatrix (A p) (A q)
  unfold act
  rw [h, Matrix.sub_mulVec]

variable {d : ℕ} (hA : ColourMatrix A d)
include hA

theorem act_one (f : ℤ →+* R) (v : ι → R) : act A f 1 v = v := by
  have h : (1 : Matrix ι ι ℤ).map f = 1 := map_one f.mapMatrix
  rw [act, hA.one, h, Matrix.one_mulVec]

theorem act_mul (f : ℤ →+* R) (a b : 𝓞 K) (v : ι → R) :
    act A f (a * b) v = act A f a (act A f b v) := by
  have h : (A a * A b).map f = (A a).map f * (A b).map f :=
    map_mul f.mapMatrix (A a) (A b)
  unfold act
  rw [hA.mul, h, mulVec_mulVec]

/-- Commutativity pushes the substitution inside the old lattice. -/
theorem scale_error (a : 𝓞 K) (hx : AtError A f M x r) :
    AtError A f M (act A f a x) (act A f a r) := by
  obtain ⟨u, hu⟩ := hx
  have h : act A f a (f ∘ (A M *ᵥ u)) = f ∘ (A a *ᵥ (A M *ᵥ u)) := by
    funext i
    exact (f.map_mulVec (A a) (A M *ᵥ u) i).symm
  refine ⟨A a *ᵥ u, ?_⟩
  rw [hu, act_add, h, mulVec_mulVec, hA.comm a M, mulVec_mulVec]

variable (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → 𝓞 K × 𝓞 K → V)
    (a : V → ι → R) (err : V → 𝓞 K × 𝓞 K → ι → R)
    (hedge : ∀ x, ∀ e ∈ row x, AtError A f M
      (act A f e.1 (a x) - act A f e.2 (a (go x e))) (err x e))
include hedge

theorem path_telescope (x : V) (w : List (𝓞 K × 𝓞 K)) (hw : walkOK row go x w) :
    AtError A f M
      (act A f (w.map Prod.fst).prod (a x) - act A f (w.map Prod.snd).prod (a (walkEnd go x w)))
      (pathError A f go err x w) := by
  induction w generalizing x with
  | nil =>
    refine ⟨0, ?_⟩
    simp only [walkEnd, pathError, List.map_nil, List.prod_nil, act_one hA,
      sub_self, mulVec_zero, add_zero]
    funext i
    simp
  | cons e w ih =>
    obtain ⟨he, hw'⟩ := (show e ∈ row x ∧ walkOK row go (go x e) w from hw)
    have h₁ := scale_error hA (w.map Prod.fst).prod (hedge x e he)
    have h₂ := scale_error hA e.2 (ih (go x e) hw')
    have h := h₁.add h₂
    simp only [act_sub, ← act_mul hA] at h
    rw [mul_comm (w.map Prod.fst).prod e.1, mul_comm (w.map Prod.fst).prod e.2,
      sub_add_sub_cancel] at h
    simpa only [walkEnd, pathError, List.map_cons, List.prod_cons] using h

/-- No invertibility or nonvanishing condition is needed to close the walk. -/
theorem closed_telescope (x : V) (u v : List (𝓞 K × 𝓞 K))
    (hu : walkOK row go x u) (hv : walkOK row go x v)
    (hend : walkEnd go x u = walkEnd go x v) :
    ∃ b : ι → ℤ,
      (A ((u.map Prod.fst).prod * (v.map Prod.snd).prod) -
        A ((v.map Prod.fst).prod * (u.map Prod.snd).prod)).map f *ᵥ a x =
      f ∘ (A M *ᵥ b) +
        (act A f (v.map Prod.snd).prod (pathError A f go err x u) -
          act A f (u.map Prod.snd).prod (pathError A f go err x v)) := by
  have h₁ := scale_error hA (v.map Prod.snd).prod (path_telescope hA row go a err hedge x u hu)
  have h₂ := scale_error hA (u.map Prod.snd).prod (path_telescope hA row go a err hedge x v hv)
  have h := h₁.sub h₂
  simp only [act_sub, ← act_mul hA] at h
  rw [hend, mul_comm (v.map Prod.snd).prod (u.map Prod.fst).prod,
    mul_comm (u.map Prod.snd).prod (v.map Prod.fst).prod,
    mul_comm (v.map Prod.snd).prod (u.map Prod.snd).prod, sub_sub_sub_cancel_right] at h
  rw [act_difference]
  exact h

end Ring

section Bounds

variable {R : Type*} [NormedCommRing R] [DecidableEq ι]
    {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ} (hA : ColourMatrix A d)
    {f : ℤ →+* R} {M : 𝓞 K}
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → 𝓞 K × 𝓞 K → V)
    (err : V → 𝓞 K × 𝓞 K → ι → R)
    {P : Finset (𝓞 K)} {N : ℕ} {H : ℝ}
include hA

/-- After a further substitution by the product of z, every error
term contains exactly one label from each other step of the path. -/
theorem path_error_bound
    (hB : ∀ t : List (𝓞 K), t.length < N → (∀ a ∈ t, a ∈ P) →
      ∀ x, ∀ e ∈ row x, ‖act A f t.prod (err x e)‖ ≤ H)
    (x : V) (w : List (𝓞 K × 𝓞 K)) (hw : walkOK row go x w)
    (hl : ∀ e ∈ w, e.1 ∈ P ∧ e.2 ∈ P)
    (z : List (𝓞 K)) (hz : ∀ a ∈ z, a ∈ P) (hn : z.length + w.length ≤ N) :
    ‖act A f z.prod (pathError A f go err x w)‖ ≤ (w.length : ℝ) * H := by
  induction w generalizing x z with
  | nil => simp [pathError, act]
  | cons e w ih =>
    obtain ⟨he, hw'⟩ := (show e ∈ row x ∧ walkOK row go (go x e) w from hw)
    have htail (a : 𝓞 K × 𝓞 K) (ha : a ∈ w) := hl a (List.mem_cons.mpr (.inr ha))
    rw [List.length_cons] at hn
    have h₁ : ∀ a ∈ z ++ w.map Prod.fst, a ∈ P := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hz _ ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (htail b hb).1
    have h₂ : ∀ a ∈ z ++ [e.2], a ∈ P := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hz _ ha
      have heq : a = e.2 := by simpa using ha
      rw [heq]
      exact (hl e (List.mem_cons.mpr (.inl rfl))).2
    have h₃ := hB (z ++ w.map Prod.fst)
      (by rw [List.length_append, List.length_map]; omega) h₁ x e he
    have h₄ := ih (x := go x e) (z := z ++ [e.2]) hw' htail h₂
      (by rw [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [List.prod_append] at h₃
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h₄
    rw [pathError, act_add, ← act_mul hA, ← act_mul hA, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm (_ * H) H]
    exact (norm_add_le _ _).trans (add_le_add h₃ h₄)

/-- Closing costs at most H times the combined length of the two walks.
The integer witness is retained when bounding the accumulated error. -/
theorem closed_telescope_bound (a : V → ι → R)
    (hedge : ∀ x, ∀ e ∈ row x, AtError A f M
      (act A f e.1 (a x) - act A f e.2 (a (go x e))) (err x e))
    (x : V) (u v : List (𝓞 K × 𝓞 K))
    (hu : walkOK row go x u) (hv : walkOK row go x v)
    (hend : walkEnd go x u = walkEnd go x v)
    (hlu : ∀ e ∈ u, e.1 ∈ P ∧ e.2 ∈ P) (hlv : ∀ e ∈ v, e.1 ∈ P ∧ e.2 ∈ P)
    (hB : ∀ t : List (𝓞 K), t.length < u.length + v.length → (∀ b ∈ t, b ∈ P) →
      ∀ y, ∀ e ∈ row y, ‖act A f t.prod (err y e)‖ ≤ H) :
    ∃ b : ι → ℤ, ∃ w : ι → R,
      (A ((u.map Prod.fst).prod * (v.map Prod.snd).prod) -
        A ((v.map Prod.fst).prod * (u.map Prod.snd).prod)).map f *ᵥ a x =
      f ∘ (A M *ᵥ b) + w ∧ ‖w‖ ≤ ((u.length + v.length : ℕ) : ℝ) * H := by
  obtain ⟨b, hb⟩ := closed_telescope hA row go a err hedge x u v hu hv hend
  have h₁ := path_error_bound hA row go err hB x u hu hlu (v.map Prod.snd)
    (by
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact (hlv e he).2)
    (by simp [Nat.add_comm])
  have h₂ := path_error_bound hA row go err hB x v hv hlv (u.map Prod.snd)
    (by
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact (hlu e he).2)
    (by simp)
  refine ⟨b, _, hb, ?_⟩
  rw [Nat.cast_add, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

end Bounds

end SarnakK.ColourMatrix
