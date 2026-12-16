module

public import SarnakK.RowSignNormalized

/-!
# Many comparable pairwise coprime integer directions

Spacing the directions by a factorial gives the required finite family
inside every sufficiently long interval. No prime number estimate is
needed for this second family of directions.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]

def labels (B u : ℕ) (i : Fin B) := (u+1+i.val) * B.factorial + 1

theorem label_coprime {B u : ℕ} {i j : Fin B} (h : i.val < j.val) :
    Nat.Coprime (labels B u i) (labels B u j) := by
  have hd : j.val-i.val ∣ B.factorial :=
    Nat.dvd_factorial (by omega) (by omega)
  have hc : Nat.Coprime (labels B u i) B.factorial := by
    rw [labels,Nat.coprime_mul_right_add_left]; simp
  have hs : labels B u j = (j.val-i.val)*B.factorial + labels B u i := by
    rw [labels,labels,← add_assoc,← add_mul]
    congr 2
    omega
  rw [hs,Nat.coprime_add_self_right]
  exact (hc.of_dvd_right hd).mul_right hc

theorem integer_labels (B R h : ℕ) (hR : 0 < R)
    (hh : R*((B+1)*B.factorial) ≤ h) :
    ∃ j : Fin B → ℕ, (∀ i, 0 < j i ∧ h ≤ j i*R ∧ j i*R ≤ 2*h) ∧
      Pairwise fun i r => Nat.Coprime (j i) (j r) := by
  let F := B.factorial
  let u := h / (R*F)
  have hF : 0 < F := Nat.factorial_pos _
  have hu : h < (u+1)*(R*F) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hu' : u * (R*F) ≤ h := Nat.div_mul_le_self _ _
  refine ⟨labels B u,?_,?_⟩
  · intro i
    have h₁ : (u+1)*F ≤ labels B u i :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_succ _)
    have h₂ : labels B u i ≤ u*F + (B+1)*F := by
      calc
        _ ≤ (u+1+i.val)*F + F := Nat.add_le_add_left hF _
        _ = (u+1+i.val+1)*F := by ring
        _ ≤ (u+(B+1))*F := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [add_mul]
    refine ⟨by unfold labels; omega,?_,?_⟩
    · exact hu.le.trans (by rw [mul_left_comm, mul_comm (labels _ _ _)]; gcongr)
    · refine (Nat.mul_le_mul_right R h₂).trans ?_
      have ht : (u*F+(B+1)*F)*R = u*(R*F)+R*((B+1)*F) := by ring
      rw [ht,two_mul]
      exact Nat.add_le_add hu' hh
  · intro i r hir
    rcases lt_or_gt_of_ne (show i.val ≠ r.val from fun he => hir (Fin.ext he)) with h|h
    · exact label_coprime h
    · exact (label_coprime h).symm

omit [NumberField K] in
theorem coprime_spans {j r : ℕ} (h : Nat.Coprime j r) :
    IsCoprime (Ideal.span ({(j:𝓞 K)} : Set (𝓞 K))) (Ideal.span {(r:𝓞 K)}) := by
  apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
  simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom (𝓞 K))

end SarnakK.PrimeTransfer.MarkWave.Short
