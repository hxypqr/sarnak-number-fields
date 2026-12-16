module

public import SarnakK.RealizeKSymmetry

/-!
# Polynomial and single-exponential complexity bookkeeping

All bounds hold pointwise at every integer parameter. The exponents
may depend on the fixed order, but not on the interval length.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Cost
open scoped Classical

def Small (f : ℕ → ℕ) : Prop := ∃ k : ℕ, ∀ z, f z ≤ (z+2)^k

def Single (f : ℕ → ℕ) : Prop := ∃ g : ℕ → ℕ, Small g ∧ ∀ z, f z ≤ 2^g z

variable {f g : ℕ → ℕ}

theorem Small.const (c : ℕ) : Small (fun _ => c) :=
  ⟨c,fun z => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Small.param : Small (fun z => z) := ⟨1,fun z => by simp⟩

theorem Small.add (hf : Small f) (hg : Small g) : Small (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l + 1,fun z => ?_⟩
  have ha := (hk z).trans (Nat.pow_le_pow_right (by omega) (le_max_left k l))
  have hb := (hl z).trans (Nat.pow_le_pow_right (by omega) (le_max_right k l))
  rw [pow_succ]
  exact (Nat.add_le_add ha hb).trans
    ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ (by omega)))

theorem Small.mul (hf : Small f) (hg : Small g) : Small (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,fun z => (Nat.mul_le_mul (hk z) (hl z)).trans_eq (pow_add _ _ _).symm⟩

theorem Small.pow (hf : Small f) (a : ℕ) : Small (fun z => (f z)^a) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k*a,fun z => (Nat.pow_le_pow_left (hk z) a).trans_eq (pow_mul _ _ _).symm⟩

theorem Small.single (hf : Small f) : Single f :=
  ⟨f,hf,fun _ => Nat.lt_two_pow_self.le⟩

theorem Single.add (hf : Single f) (hg : Single g) : Single (fun z => f z + g z) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨_,(ha.add hb).add (Small.const 1),fun z => ?_⟩
  have hu := (hf z).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (b z)))
  have hv := (hg z).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ (a z)))
  change _ ≤ 2^(a z+b z+1)
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_le_add hu hv

theorem Single.mul (hf : Single f) (hg : Single g) : Single (fun z => f z * g z) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨_,ha.add hb,fun z => (Nat.mul_le_mul (hf z) (hg z)).trans_eq (pow_add _ _ _).symm⟩

theorem Single.pow (hf : Single f) (hg : Small g) : Single (fun z => (f z)^(g z)) := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨_,ha.mul hg,fun z => (Nat.pow_le_pow_left (hf z) _).trans_eq (pow_mul _ _ _).symm⟩

theorem Single.envelope (hf : Single f) : ∃ k : ℕ, ∀ z, f z ≤ budget k z := by
  obtain ⟨g,⟨k,hk⟩,h⟩ := hf
  exact ⟨k,fun z => (h z).trans (Nat.pow_le_pow_right (by decide) (hk z))⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Cost
