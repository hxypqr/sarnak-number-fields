module

public import SarnakK.Embedding
public import SarnakK.CubeCount

/-!
# Separating wrapped differences without summing over subboxes

A gap of width twice the representative radius at each change of
sign allows a simultaneous CRT representative to be stored at every
pair of sample points with one fixed difference on the torus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def slot (D : ℕ) (x y u : ℤ) := x + (if y ≤ x then 2*(D:ℤ) else 0) + D + u

theorem slot_range {D q : ℕ} {x u : ℤ} (hx : 0 ≤ x ∧ x < (q:ℤ)) (hu : u.natAbs ≤ D)
    (y : ℤ) : 0 ≤ slot D x y u ∧ slot D x y u < ((q+4*D:ℕ):ℤ) := by
  unfold slot
  split <;> omega

theorem slot_eq {D q : ℕ} {x y u x' y' u' : ℤ}
    (hx : 0 ≤ x ∧ x < (q:ℤ)) (hy : 0 ≤ y ∧ y < (q:ℤ))
    (hx' : 0 ≤ x' ∧ x' < (q:ℤ)) (hy' : 0 ≤ y' ∧ y' < (q:ℤ))
    (hu : u.natAbs ≤ D) (hu' : u'.natAbs ≤ D)
    (hd : (q:ℤ) ∣ x-y-(x'-y')) (he : slot D x y u = slot D x' y' u') :
    x-y = x'-y' ∧ x+u = x'+u' := by
  have hs : (x-y-(x'-y')).natAbs < (q:ℤ).natAbs := by
    unfold slot at he
    split_ifs at he <;> omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hs
  unfold slot at he
  split_ifs at he <;> omega

theorem divisible_coordinates (e : Coordinates K) {q : ℕ} {x : 𝓞 K}
    (he : reduceMod K q x = 0) (i : Fin dK) :
    (q:ℤ) ∣ e x i := by
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  rw [hy,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem injective_cube (e : Coordinates K) (q : ℕ) :
    Set.InjOn (reduceMod K q) (cube e q : Set (𝓞 K)) := by
  intro x hx y hy he
  refine sub_eq_zero.mp (reduceMod_zero_of_small e (q := q) (by rw [map_sub,he,sub_self]) ?_)
  intro i
  have h := (mem_cube_coords e _ _).mp hx i
  have h' := (mem_cube_coords e _ _).mp hy i
  rw [map_sub,Pi.sub_apply]
  omega

def pack (e : Coordinates K) (D : ℕ) (x y u : 𝓞 K) : 𝓞 K :=
  e.symm fun i => slot D (e x i) (e y i) (e u i)

theorem pack_mem {e : Coordinates K} {q D : ℕ} {x u : 𝓞 K} (y : 𝓞 K)
    (hx : x ∈ cube e q) (hu : ∀ i, (e u i).natAbs ≤ D) : pack e D x y u ∈ cube e (q+4*D) := by
  rw [mem_cube_coords,pack,e.apply_symm_apply]
  exact fun i => slot_range ((mem_cube_coords e _ _).mp hx i) (hu i) _

theorem pack_eq {e : Coordinates K} {q D : ℕ} {x y u x' y' u' : 𝓞 K}
    (hx : x ∈ cube e q) (hy : y ∈ cube e q)
    (hx' : x' ∈ cube e q) (hy' : y' ∈ cube e q)
    (hu : ∀ i, (e u i).natAbs ≤ D) (hu' : ∀ i, (e u' i).natAbs ≤ D)
    (hd : reduceMod K q x - reduceMod K q y = reduceMod K q x' - reduceMod K q y')
    (he : pack e D x y u = pack e D x' y' u') :
    x-y = x'-y' ∧ x+u = x'+u' := by
  have hz : reduceMod K q (x-y-(x'-y')) = 0 := by rw [map_sub,map_sub,map_sub,hd,sub_self]
  have hs (i) := divisible_coordinates e hz i
  have ha (i) := congrFun (congrArg e he) i
  simp only [map_sub,Pi.sub_apply] at hs
  simp only [pack,e.apply_symm_apply] at ha
  simp only [mem_cube_coords] at hx hy hx' hy'
  have hb (i) := slot_eq (hx i) (hy i) (hx' i) (hy' i) (hu i) (hu' i) (hs i) (ha i)
  constructor
  · apply e.injective
    rw [map_sub,map_sub]
    exact funext fun i => (hb i).1
  · apply e.injective
    rw [map_add,map_add]
    exact funext fun i => (hb i).2

end SarnakK.DifferenceLaw
