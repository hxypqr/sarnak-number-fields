module

public import SarnakK.RowSignBook

/-!
# The stepping rule preserves the original smoothness budget
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {I P : Finset (𝓞 K)}

variable {A : Stage e r} {G H : Arcs I P} {marks : 𝓞 K → Finset ℕ}
    {c : ↥P} {S : 𝓞 K → Finset (↥I × ↥P)} {T T' : ℝ} {k k' : ℕ}
    {W : EdgeBook e r I P}

theorem EdgeBook.Valid.lift (h : W.Valid A G T k)
    (hC : LiftChoice A G H marks c S T' k') (hS : Safe A P marks T' k')
    (ht : T ≤ T') (hk : k ≤ k') :
    ∃ τ : 𝓞 K → Poly, (∀ x, PolyLevel e A.d A.M (τ x) ∧ (τ x).coeff 0 = 0) ∧
      (W.adjust τ).Valid (A.correct c.val (hS.nonzero c) τ) H T k := by
  obtain ⟨τ,hτ,hadj⟩ := hC.adjust hS (h.onGraph ht hk) W.E W.u W.D
    (fun t ht' => (h t (hC.sub ht')).mono ht hk)
  refine ⟨τ,hτ,?_⟩
  intro t hmem
  exact (h t (hC.sub hmem)).correct (hS.nonzero c) (hadj t hmem)

structure Success (W : EdgeBook e r I P) (A : Stage e r) (G : Arcs I P)
    (T : ℝ) (k n : ℕ) where
  primes : List (𝓞 K)
  length : primes.length = n
  labels : ∀ p ∈ primes, p ∈ P
  nonzero : primes.prod ≠ 0
  τ : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
  degree : ∀ x, (τ x).totalDegree ≤ A.d
  zero : ∀ x, (τ x).coeff 0 = 0
  valid : (W.adjust τ).Valid (A.correct primes.prod nonzero τ) G T k

theorem EdgeBook.Valid.start (h : W.Valid A G T k) : Nonempty (Success W A G T k 0) := by
  refine ⟨[],rfl,by simp,one_ne_zero,0,by simp,by simp,?_⟩
  simpa only [EdgeBook.adjust_zero,List.prod_nil,A.correct_zero] using h

abbrev Success.stage {n : ℕ} (s : Success W A G T k n) :=
  A.correct s.primes.prod s.nonzero s.τ

theorem Success.advance {n : ℕ} (s : Success W A G T k n)
    (hC : LiftChoice s.stage G H marks c S T' k') (hS : Safe A P marks T' k')
    (ht : T ≤ T') (hk : k ≤ k') :
    Nonempty (Success W A H T k (n+1)) := by
  have hS' : Safe s.stage P marks T' k' := ⟨hS.prime,hS.room,hS.clear⟩
  obtain ⟨τ,hτ,h⟩ := s.valid.lift hC hS' ht hk
  let l := s.primes ++ [c.val]
  have he : l.prod = s.primes.prod*c.val := by simp [l]
  have hn : l.prod ≠ 0 := he.symm ▸ mul_ne_zero s.nonzero (hS.nonzero c)
  refine ⟨l,by simp [l,s.length],?_,hn,s.τ+τ,?_,?_,?_⟩
  · intro p hp
    simp only [l,List.mem_append,List.mem_singleton] at hp
    exact hp.elim (s.labels p) (fun he => he.symm ▸ c.property)
  · intro x
    exact (totalDegree_add _ _).trans (max_le (s.degree x) (hτ x).1.degree)
  · intro x
    rw [Pi.add_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,s.zero,(hτ x).2,add_zero]
  rw [EdgeBook.adjust_add,Stage.correct_add] at h
  simpa only [he] using h

end SarnakK.SimLift
