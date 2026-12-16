module

public import Mathlib

/-!
# Finite observations of a base point

The continuous factor requires only a finite measurable partition. The
second factor is a tower of finite spaces, restricted to the first n
levels. This version does not require any regularity of a decoder.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open MeasureTheory MeasurableSpace
open scoped Classical

variable {X V : Type} [MeasurableSpace X] [MeasurableSpace V] [CountablyGenerated V]
    {R : ℕ+ → Type} [∀ m, MeasurableSpace (R m)] [∀ m, Fintype (R m)]
    [∀ m, MeasurableSingletonClass (R m)]

def layer (i : ℕ) : ℕ+ := ⟨i+1,Nat.succ_pos _⟩

abbrev BaseCode (R : ℕ+ → Type) (n : ℕ) :=
  (Fin n → Bool) × (∀ i : Fin n, R (layer i.val))

def baseCode (n : ℕ) (x : V × (∀ m, R m)) : BaseCode R n :=
  (fun i => decide (x.1 ∈ natGeneratingSequence V i.val),fun i => x.2 (layer i.val))

omit [∀ m, MeasurableSingletonClass (R m)] [∀ m, Fintype (R m)] in
theorem baseCode_measurable (n : ℕ) :
    Measurable (baseCode (V := V) (R := R) n) := by
  unfold baseCode
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_)
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp measurable_snd)
  have he : (fun x : V × (∀ m, R m) => decide (x.1 ∈ natGeneratingSequence V i.val)) =
      fun x => if x.1 ∈ natGeneratingSequence V i.val then true else false := by
    ext x
    split <;> simp_all
  rw [he]
  exact Measurable.ite (measurable_fst (measurableSet_natGeneratingSequence _))
    measurable_const measurable_const

def restrictCode {n m : ℕ} (h : n ≤ m) (c : BaseCode R m) : BaseCode R n :=
  (fun i => c.1 (Fin.castLE h i),fun i => c.2 (Fin.castLE h i))

theorem restrictCode_measurable {n m : ℕ} (h : n ≤ m) :
    Measurable (restrictCode (R := R) h) := measurable_of_finite _

omit [∀ m, MeasurableSingletonClass (R m)] [∀ m, Fintype (R m)] in
theorem measurable_of_codes (f : X → V × (∀ m, R m))
    (h : ∀ n, Measurable (baseCode n ∘ f)) : Measurable f := by
  have ht : Measurable (fun x => (f x).1) := by
    rw [← generateFrom_natGeneratingSequence V]
    apply measurable_generateFrom
    rintro s ⟨i,rfl⟩
    let j : Fin (i+1) := ⟨i,Nat.lt_succ_self _⟩
    have hb := ((measurable_pi_apply j).comp (h (i+1)).fst) (measurableSet_singleton true)
    have he : (fun x => (f x).1) ⁻¹' natGeneratingSequence V i =
        ((fun z : Fin (i+1) → Bool => z j) ∘ (fun x => ((baseCode (i+1) ∘ f) x).1)) ⁻¹' {true} := by
      ext x
      simp [baseCode,j]
    rwa [he]
  refine ht.prodMk (measurable_pi_iff.mpr fun m => ?_)
  obtain ⟨m,hm⟩ := m
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ i =>
    exact (measurable_pi_apply (X := fun j : Fin (i+1) => R (layer j.val))
      ⟨i,Nat.lt_succ_self _⟩).comp (h (i+1)).snd

end SarnakK.Seed
