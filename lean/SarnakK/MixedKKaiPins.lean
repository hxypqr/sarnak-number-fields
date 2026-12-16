module

public import SarnakK.MixedKKaiMesh

/-!
# Separable masks on the non-origin corners
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable (e : Coordinates K) (N H : ℕ) (i j : Fin m)

def pin (v : Finset (Fin m)) (P : 𝓞 K → Prop)
    (u : Finset (Fin m)) (x : 𝓞 K) : ℝ :=
  if u = v then if P x then 1 else 0 else 1

omit [NumberField K] in
theorem pin_bound (v : Finset (Fin m)) (P : 𝓞 K → Prop)
    (u : Finset (Fin m)) (x : 𝓞 K) :
    |pin v P u x| ≤ 1 := by
  unfold pin
  split_ifs <;> norm_num

omit [NumberField K] in
theorem pin_prod (X : Finset (Fin m) → 𝓞 K) (v : Finset (Fin m)) (hv : v ≠ ∅)
    (P : 𝓞 K → Prop) :
    (∏ u ∈ Finset.univ.erase (∅ : Finset (Fin m)), pin v P u (X u)) =
      if P (X v) then 1 else 0 := by
  rw [Finset.prod_eq_single_of_mem v (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ v⟩)]
  · simp [pin]
  intro u _ h
  simp [pin,h]

def marked (p q : 𝓞 K) (f : 𝓞 K → ℝ) (u : Finset (Fin m)) (x : 𝓞 K) :=
  restrictBox (centredBox e N) f x *
    pin {i} (fun z => grid e H z = p) u x *
    pin {j} (fun z => grid e H z = q) u x *
    pin {i,j} (opposite e N H p q) u x

theorem marked_bound (p q : 𝓞 K) (f : 𝓞 K → ℝ) (u : Finset (Fin m)) (x : 𝓞 K) :
    |marked e N H i j p q f u x| ≤ |f x| := by
  simp only [marked,abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (pin_bound ..)).trans
    ((mul_le_of_le_one_right (by positivity) (pin_bound ..)).trans
    ((mul_le_of_le_one_right (by positivity) (pin_bound ..)).trans ?_))
  unfold restrictBox
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

def nearFace (X : Finset (Fin m) → 𝓞 K) : Prop :=
  opposite e N H (grid e H (X {i})) (grid e H (X {j})) (X {i,j})

def other (f : 𝓞 K → ℝ) (X : Finset (Fin m) → 𝓞 K) :=
  ∏ u ∈ Finset.univ.erase (∅ : Finset (Fin m)), restrictBox (centredBox e N) f (X u)

theorem marked_sum (hH : 0 < H) (f : 𝓞 K → ℝ) (X : Finset (Fin m) → 𝓞 K) :
    (∑ p ∈ labels e N H, ∑ q ∈ labels e N H,
      ∏ u ∈ Finset.univ.erase (∅ : Finset (Fin m)), marked e N H i j p q f u (X u)) =
      if nearFace e N H i j X then other e N f X else 0 := by
  have he (p q) :
      (∏ u ∈ Finset.univ.erase (∅ : Finset (Fin m)), marked e N H i j p q f u (X u)) =
        other e N f X *
          (if grid e H (X {i}) = p then 1 else 0) *
          (if grid e H (X {j}) = q then 1 else 0) *
          (if opposite e N H p q (X {i,j}) then 1 else 0) := by
    simp only [marked,other,Finset.prod_mul_distrib,pin_prod X {i} (by simp),
      pin_prod X {j} (by simp),pin_prod X {i,j} (by simp)]
  simp only [he]
  by_cases hz : other e N f X = 0
  · simp [hz]
  have hg (k : Fin m) : grid e H (X {k}) ∈ labels e N H := by
    apply grid_mem e N H hH
    by_contra hn
    apply hz
    have hmem : ({k} : Finset (Fin m)) ∈ Finset.univ.erase (∅ : Finset (Fin m)) := by simp
    exact Finset.prod_eq_zero hmem (by simp [restrictBox,hn])
  rw [Finset.sum_eq_single_of_mem _ (hg i)]
  · rw [Finset.sum_eq_single_of_mem _ (hg j)]
    · simp [nearFace]
    intro q _ hq
    simp [Ne.symm hq]
  intro p _ hp
  simp [Ne.symm hp]

omit [NumberField K] in
theorem empty_origin (C : Finset (𝓞 K)) (z : C × (Fin m → C)) :
    cubeVertex C m z ∅ = (z.1 : 𝓞 K) := by simp [cubeVertex]

omit [NumberField K] in
theorem two_face (hij : i ≠ j) (C : Finset (𝓞 K)) (z : C × (Fin m → C)) :
    cubeVertex C m z {i} + cubeVertex C m z {j} - cubeVertex C m z {i,j} = (z.1:𝓞 K) := by
  simp [cubeVertex,hij]
  ring

theorem face_bounds (hH : 0 < H) (hij : i ≠ j) (C : Finset (𝓞 K))
    (z : C × (Fin m → C)) :
    ((z.1:𝓞 K) ∈ centredBox e N → nearFace e N H i j (cubeVertex C m z)) ∧
    (nearFace e N H i j (cubeVertex C m z) → (z.1:𝓞 K) ∈ centredBox e (↑(N+4*H):ℝ)) := by
  have h := opposite_bounds e N H hH (cubeVertex C m z {i}) (cubeVertex C m z {j})
    (cubeVertex C m z {i,j})
  dsimp only at h
  rw [two_face i j hij] at h
  exact h

end SarnakK.PrimeClasses.Kai
