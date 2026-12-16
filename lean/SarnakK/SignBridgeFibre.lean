module

public import SarnakK.RowSignDirections
public import SarnakK.SignBridgeMixedLaw
public import SarnakK.Embedding

/-!
# A single restricted direction is the energy on the quotient
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {A C : Type} [AddCommGroup A] [AddCommGroup C] [Fintype C]

def fibre (B : Finset A) (π : A →+ C) (r : C) : Finset A :=
  B.filter fun x => π x = r

omit [AddCommGroup A] in
theorem norm_sum_sq (B : Finset A) (f : A → ℂ) :
    ‖∑ x ∈ B, f x‖ ^ 2 = ∑ x ∈ B, ∑ y ∈ B, (f y * conj (f x)).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
  simp only [map_sum,Finset.mul_sum,Finset.sum_mul,Complex.re_sum]

theorem fibre_energy (B : Finset A) (π : A →+ C) (f : A → ℂ) :
    (∑ r : C, ‖∑ x ∈ fibre B π r, f x‖^2) =
      ∑ x ∈ B, ∑ y ∈ fibre B π (π x), (f y * conj (f x)).re := by
  simp only [norm_sum_sq]
  rw [← Finset.sum_fiberwise B π]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

omit [Fintype C] in
theorem fibre_row (B : Finset A) (π : A →+ C) (f : A → ℂ) (x : A) (hx : x ∈ B) :
    (∑ y ∈ fibre B π (π x), (f y * conj (f x)).re) =
      ∑ h ∈ (cubeOffsets B π.ker).filter (fun h => x+h ∈ B),
        (multiplicativeDiff f h x).re := by
  symm
  refine Finset.sum_bij' (fun h _ => x+h) (fun y _ => y-x) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    obtain ⟨hh,hx'⟩ := Finset.mem_filter.mp hh
    have he : π h = 0 := (mem_cubeOffsets _ _ _ |>.mp hh).2
    exact Finset.mem_filter.mpr ⟨hx',by rw [map_add,he,add_zero]⟩
  · intro y hy
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    have ha : x+(y-x) ∈ B := by rwa [add_sub_cancel]
    exact Finset.mem_filter.mpr ⟨(mem_cubeOffsets _ _ _).mpr
      ⟨⟨x,(mem_cubeEdge _ _ _).mpr ⟨hx,ha⟩⟩,show π (y-x) = 0 by rw [map_sub,he,sub_self]⟩,ha⟩
  · exact fun h _ => add_sub_cancel_left _ _
  · exact fun y _ => add_sub_cancel _ _
  · exact fun _ _ => rfl

theorem restricted_energy (B : Finset A) (π : A →+ C) (f : A → ℂ) :
    (∑ r : C, ‖∑ x ∈ fibre B π r, f x‖^2) = restrictedCubeSum B [π.ker] f := by
  rw [fibre_energy,restrictedCubeSum_cons]
  simp only [restrictedCubeSum_nil,cubeEdge,Complex.re_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [fibre_row B π f x hx,Finset.sum_filter]
  simp only [apply_ite Complex.re,Complex.zero_re]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem mixed_energy (μ : Law G) (f : G → ℂ) :
    mixed [μ] f = (uniform G).avg fun x => ‖μ.avg fun y => f (x+y)‖^2 := by
  rw [mixed_cons,diff,Law.pair_avg,Law.swap]
  simp only [Law.square_norm,mixed_nil,vdiff]
  conv_rhs => rw [Law.swap]
  refine μ.congr fun i => ?_
  conv_rhs => rw [Law.swap]
  refine μ.congr fun j => ?_
  rw [← uniform_shift (fun x => (f x * conj (f (x+(j-i)))).re) i]
  exact Law.congr _ fun x => by rw [add_assoc,add_sub_cancel]

end SarnakK.DifferenceLaw
