module

public import SarnakK.PlaneKBracketGrid
public import SarnakK.PlaneKBracketEmbed
public import SarnakK.PlaneKBracketCells

/-!
# Pigeonholing a rounded vector relation

Each coordinate has at most nine possible residual phases. One class
contributes at least a 2⁻⁴ᵈ fraction of all the input quadruples.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

theorem scalar_defect {ε a b c d : ℝ} {z : ℤ} (h : 0 ≤ ε)
    (hz : |a+b-c-d-z| ≤ ε) :
    ∃ u : Code, phase (rounded ε a) + phase (rounded ε b) =
      phase (rounded ε c) + (phase (rounded ε d) + phase (defect ε u)) := by
  rcases h.eq_or_lt with h|h
  · subst ε
    refine ⟨nilCode,?_⟩
    have he : a+b-c-d = z := sub_eq_zero.mp (abs_nonpos_iff.mp hz)
    have hi := congrArg phase he
    rw [map_sub,map_sub,map_add,phase_int] at hi
    simp only [rounded,ite_true,defect,nilCode,Int.cast_zero,zero_div,map_zero]
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hi)).trans (by abel)
  rcases le_or_gt 1 ε with h'|h'
  · refine ⟨nilCode,?_⟩
    simp only [rounded,ite_eq_right h.ne',ite_eq_left h',phase_int,
      defect,nilCode,Int.cast_zero,zero_div,map_zero,add_zero]
  obtain ⟨u,hu⟩ := rounded_code h h' hz
  refine ⟨u,?_⟩
  have hi := congrArg phase hu
  rw [map_sub,map_sub,map_add,map_add,phase_int,zero_add] at hi
  exact (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hi)).trans (by abel)

def approximate (ε : V d) (f : ℤ → V d) (x : ℤ) : V d := fun i => rounded (ε i) (f x i)

def roundedMap (ε : V d) (f : ℤ → V d) (x : ℤ) : Target d := phases d (approximate ε f x)

def offset (ε : V d) (u : Fin d → Code) : Target d := fun i => phase (defect (ε i) (u i))

def closeTuple (ε : V d) (f g h j : ℤ → V d) (t : Tuple) : Prop :=
  ∀ i, ∃ z : ℤ, |f t.1 i + g t.2.1 i - h t.2.2.1 i - j t.2.2.2 i - z| ≤ ε i

variable {ε : V d} {f g h j : ℤ → V d} {Q : Finset Tuple}

theorem tuple_defect (hε : ∀ i, 0 ≤ ε i) {t : Tuple} (ht : closeTuple ε f g h j t) :
    ∃ u : Fin d → Code, roundedMap ε f t.1 + roundedMap ε g t.2.1 =
      roundedMap ε h t.2.2.1 + (roundedMap ε j t.2.2.2 + offset ε u) := by
  choose z hz using ht
  choose u hu using fun i => scalar_defect (hε i) (hz i)
  exact ⟨u,funext hu⟩

theorem select_defect (hε : ∀ i, 0 ≤ ε i) (ht : ∀ t ∈ Q, closeTuple ε f g h j t) :
    ∃ Q' ⊆ Q, Q.card ≤ 2^(4*d) * Q'.card ∧ ∃ J : ℤ → Target d, ∀ t ∈ Q',
      roundedMap ε f t.1 + roundedMap ε g t.2.1 = roundedMap ε h t.2.2.1 + J t.2.2.2 := by
  let bad (t : Tuple) := if ht' : t ∈ Q then (tuple_defect hε (ht _ ht')).choose else fun _ => nilCode
  have hi : Nonempty (Fin d → Code) := ⟨fun _ => nilCode⟩
  obtain ⟨u,Q',hQ',hh,hu⟩ := large_fiber Q bad
  refine ⟨Q',hQ',hh.trans (Nat.mul_le_mul_right _ ?_),fun x => roundedMap ε j x + offset ε u,
    fun t hq => ?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [← hu t hq]
  unfold bad
  rw [dite_eq_left (hQ' hq)]
  exact (tuple_defect hε (ht t (hQ' hq))).choose_spec

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
