module

public import SarnakK.PlaneKLatticeAngle

/-!
# The full logarithmic preimage of a finite character orbit

A bounded subset of the preimage lies in a finite union of translates
of an integer box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators
open Real

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}

def preimage (χ : Fin r → AddChar G ℂ) : AddSubgroup (V r) where
  carrier := {v | ∃ x : G, ∀ i, Torus.phase (v i) = χ i x}
  zero_mem' := ⟨0,fun i => by simp [Torus.phase]⟩
  add_mem' := by
    rintro u v ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,fun i => by rw [Pi.add_apply,Torus.phase_add,hx,hy,AddChar.map_add_eq_mul]⟩
  neg_mem' := by
    rintro v ⟨x,hx⟩
    refine ⟨-x,fun i => mul_right_cancel₀ (show χ i x ≠ 0 from norm_ne_zero_iff.mp
      (by rw [AddChar.norm_apply]; norm_num)) ?_⟩
    rw [← AddChar.map_add_eq_mul,← hx,Pi.neg_apply,← Torus.phase_add]
    simp [Torus.phase]

variable (χ : Fin r → AddChar G ℂ)

theorem preimage_finite : LocFinite (preimage χ) := by
  intro R
  let B : ℤ := ⌈R+1⌉
  have hB : R+1 ≤ (B:ℝ) := Int.le_ceil _
  let A := {k : Fin r → ℤ | ∀ i, k i ∈ Set.Icc (-B) B}
  have ha : A.Finite := Set.Finite.pi' fun _ => Set.finite_Icc _ _
  let shift (p : G × (Fin r → ℤ)) : V r := fun i => angle (χ i) p.1 + (p.2 i:ℝ)
  refine (((Set.finite_univ (α := G)).prod ha).image shift).subset ?_
  rintro v ⟨⟨x,hx⟩,hv⟩
  choose k hk using fun i => phase_equal ((hx i).trans (angle_phase (χ i) x).symm)
  refine ⟨(x,k),⟨Set.mem_univ x,?_⟩,funext fun i => (hk i).symm⟩
  intro i
  have hvi : |v i| ≤ R := (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ i).trans hv)
  have hai := angle_bound (χ i) x
  rw [hk i,abs_le] at hvi
  rw [abs_le] at hai
  have hi : |(k i:ℝ)| ≤ B := by rw [abs_le]; constructor <;> linarith
  exact abs_le.mp (show |k i| ≤ B by exact_mod_cast hi)

theorem preimage_mem (x : G) : (fun i => angle (χ i) x) ∈ preimage χ :=
  ⟨x,fun i => angle_phase (χ i) x⟩

def recover (v : V r) : G :=
  if h : v ∈ preimage χ then
    Classical.choose (show ∃ x : G, ∀ i, Torus.phase (v i) = χ i x from h)
  else 0

theorem recover_phase {v : V r} (hv : v ∈ preimage χ) (i : Fin r) :
    Torus.phase (v i) = χ i (recover χ v) := by
  rw [recover,dite_eq_left hv]
  exact Classical.choose_spec (show ∃ x : G, ∀ i, Torus.phase (v i) = χ i x from hv) i

theorem recover_back {v : V r} (hv : v ∈ preimage χ) (hn : ‖v‖ ≤ 1/4) :
    (fun i => angle (χ i) (recover χ v)) = v := by
  refine funext fun i => phase_injective ((angle_phase (χ i) _).trans
    (recover_phase χ hv i).symm) (angle_bound ..) ?_
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ i).trans hn)

theorem recover_add (hj : ∃ i, Function.Injective (χ i)) {u v : V r}
    (hu : u ∈ preimage χ) (hv : v ∈ preimage χ) :
    recover χ (u+v) = recover χ u + recover χ v := by
  obtain ⟨i,hi⟩ := hj
  apply hi
  rw [← recover_phase χ ((preimage χ).add_mem hu hv),Pi.add_apply,Torus.phase_add,
    recover_phase χ hu,recover_phase χ hv,AddChar.map_add_eq_mul]

theorem recover_log (hj : ∃ i, Function.Injective (χ i)) (x : G) :
    recover χ (fun i => angle (χ i) x) = x := by
  obtain ⟨i,hi⟩ := hj
  apply hi
  rw [← recover_phase χ (preimage_mem χ x),angle_phase]

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
