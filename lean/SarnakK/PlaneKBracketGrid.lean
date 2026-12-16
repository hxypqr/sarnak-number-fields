module

public import SarnakK.PlaneKBracketPhase

/-!
# Rounding approximate relations to a bounded family of torus defects

The mesh divides one exactly. Zero tolerance keeps the original
coordinate unchanged, even if the other coordinates are approximate.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

abbrev Code := ↥(Finset.Icc (-4:ℤ) 4)

def nilCode : Code := ⟨0,by simp⟩

def mesh (ε : ℝ) : ℕ := ⌈1/ε⌉₊

def rounded (ε x : ℝ) : ℝ :=
  if ε = 0 then x else if 1 ≤ ε then round x else (round (x * mesh ε):ℝ) / mesh ε

def defect (ε : ℝ) (u : Code) : ℝ := (u.val:ℝ)/mesh ε

variable {ε : ℝ}

theorem mesh_pos (h : 0 < ε) : 0 < (mesh ε:ℝ) :=
  Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))

theorem mesh_low (h : 0 < ε) : 1 ≤ (mesh ε:ℝ)*ε := (div_le_iff₀ h).mp (Nat.le_ceil _)

theorem mesh_high (h : 0 < ε) (h' : ε < 1) : (mesh ε:ℝ)*ε ≤ 2 := by
  have hh : (mesh ε:ℝ) < 1/ε + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith [(lt_div_iff₀ h).mp (show (mesh ε:ℝ)-1 < 1/ε by linarith)]

theorem rounded_bound (h : 0 ≤ ε) (x : ℝ) : |x-rounded ε x| ≤ ε := by
  rcases h.eq_or_lt with h|h
  · simp [rounded,← h]
  rw [rounded,ite_eq_right h.ne']
  split
  · exact (abs_sub_round x).trans (by linarith)
  have h' := mesh_pos h
  rw [show x - (round (x * mesh ε):ℝ) / mesh ε =
    (x*mesh ε - round (x*mesh ε))/mesh ε by rw [sub_div,mul_div_cancel_right₀ _ h'.ne'],
    abs_div,abs_of_pos h',div_le_iff₀ h']
  exact (abs_sub_round _).trans (by linarith [mesh_low h])

theorem rounded_code {a b c d : ℝ} {z : ℤ} (h : 0 < ε) (h' : ε < 1)
    (ha : |a+b-c-d-z| ≤ ε) :
    ∃ u : Code, rounded ε a + rounded ε b - rounded ε c - rounded ε d =
      (z:ℝ) + defect ε u := by
  let M := mesh ε
  let q (x : ℝ) := round (x*M)
  let u := q a + q b - q c - q d - z*(M:ℤ)
  have hM : 0 < (M:ℝ) := mesh_pos h
  have hb : |(a+b-c-d-z)*(M:ℝ)| ≤ 2 := by
    rw [abs_mul,abs_of_pos hM]
    exact (mul_le_mul_of_nonneg_right ha hM.le).trans ((mul_comm _ _).le.trans (mesh_high h h'))
  have hi : |(u:ℝ)| ≤ 4 := by
    unfold u q
    push_cast
    rw [abs_le] at hb ⊢
    have hh (x : ℝ) := abs_le.mp (abs_sub_round (x*M))
    constructor <;> linarith [hh a,hh b,hh c,hh d]
  have hj : |u| ≤ (4:ℤ) := by exact_mod_cast hi
  refine ⟨⟨u,Finset.mem_Icc.mpr (abs_le.mp hj)⟩,?_⟩
  simp only [rounded,ite_eq_right h.ne',ite_eq_right (not_le.mpr h'),defect]
  change (q a:ℝ)/M + (q b:ℝ)/M - (q c:ℝ)/M - (q d:ℝ)/M = (z:ℝ) + (u:ℝ)/M
  unfold u
  push_cast
  field_simp
  ring

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
