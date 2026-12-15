module

public import SarnakK.TorusMatrix

/-!
# Units modulo b acting on the coefficient torus

The substitution matrix depends multiplicatively on a label. To pass
to the quotient it suffices that each integer entry respects congruence
modulo b. Every multiple of b annihilates each coordinate of a torsion
point, so the resulting action is independent of the representative.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open scoped NumberField BigOperators

def torsion (ι : Type) (b : ℕ) : AddSubgroup (ι → AddCircle (1 : ℝ)) where
  carrier := {x | b • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change b • x = 0 at hx
    change b • y = 0 at hy
    change b • (x + y) = 0
    rw [smul_add, hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    change b • x = 0 at hx
    change b • (-x) = 0
    rw [smul_neg, hx, neg_zero]

abbrev labelRing (K : Type) [Field K] (b : ℕ) :=
  𝓞 K ⧸ Ideal.span {(b : 𝓞 K)}

abbrev reduceLabel (K : Type) [Field K] (b : ℕ) : 𝓞 K →+* labelRing K b :=
  Ideal.Quotient.mk (Ideal.span {(b : 𝓞 K)})

variable {K ι : Type} [Field K]

def EntryCongruent (A : 𝓞 K → Matrix ι ι ℤ) (b : ℕ) : Prop :=
  ∀ p q, (b : 𝓞 K) ∣ p - q → ∀ i j, (b : ℤ) ∣ A p i j - A q i j

variable [Fintype ι]

theorem torusAction_torsion {b : ℕ} (B : Matrix ι ι ℤ) (x : ↥(torsion ι b)) :
    torusAction B x.val ∈ torsion ι b := by
  change b • torusAction B x.val = 0
  rw [← map_nsmul, show b • x.val = 0 from x.property, map_zero]

theorem torusAction_congr {b : ℕ} (B C : Matrix ι ι ℤ)
    (h : ∀ i j, (b : ℤ) ∣ B i j - C i j) (x : ↥(torsion ι b)) :
    torusAction B x.val = torusAction C x.val := by
  have hx : b • x.val = 0 := x.property
  funext i
  change (∑ j, B i j • x.val j) = ∑ j, C i j • x.val j
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : (b : ℤ) • x.val j = 0 := by
    simpa using (show b • x.val j = 0 from congrFun hx j)
  obtain ⟨k, hk⟩ := h i j
  rw [← sub_eq_zero, ← sub_smul, hk, mul_comm (b : ℤ) k, mul_smul, hz, smul_zero]

def torsionMap (A : 𝓞 K → Matrix ι ι ℤ) (b : ℕ)
    (r : labelRing K b) (x : ↥(torsion ι b)) : ↥(torsion ι b) :=
  ⟨torusAction (A (Quotient.out r)) x.val, torusAction_torsion _ x⟩

variable {A : 𝓞 K → Matrix ι ι ℤ}

/-- The formula holds for every representative of the residue class. -/
theorem torsionMap_apply (b : ℕ) (hcong : EntryCongruent A b)
    (r : labelRing K b) (p : 𝓞 K) (hr : r = reduceLabel K b p) (x : ↥(torsion ι b)) :
    (torsionMap A b r x).val = torusAction (A p) x.val := by
  refine torusAction_congr (A (Quotient.out r)) (A p) (hcong _ _ ?_) x
  exact Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp ((Ideal.Quotient.mk_out r).trans hr))

variable [DecidableEq ι] {d : ℕ}

theorem torsionMap_one (b : ℕ) (hA : ColourMatrix A d) (hcong : EntryCongruent A b)
    (x : ↥(torsion ι b)) : torsionMap A b 1 x = x := by
  apply Subtype.ext
  rw [torsionMap_apply b hcong 1 1 (map_one _).symm, hA.one]
  simpa using torusAction_scalar 1 x.val

theorem torsionMap_mul (b : ℕ) (hA : ColourMatrix A d) (hcong : EntryCongruent A b)
    (r s : labelRing K b) (x : ↥(torsion ι b)) :
    torsionMap A b (r * s) x = torsionMap A b r (torsionMap A b s x) := by
  have hr : r = reduceLabel K b (Quotient.out r) := (Ideal.Quotient.mk_out r).symm
  have hs : s = reduceLabel K b (Quotient.out s) := (Ideal.Quotient.mk_out s).symm
  have ht : r * s = reduceLabel K b (Quotient.out r * Quotient.out s) := by
    rw [map_mul, ← hr, ← hs]
  apply Subtype.ext
  rw [torsionMap_apply b hcong _ _ ht, torsionMap_apply b hcong _ _ hr,
    torsionMap_apply b hcong _ _ hs, hA.mul, torusAction_mul]

/-- Use as a local instance for the chosen degree and substitution family. -/
@[instance_reducible] def torsionAction (b : ℕ) (hA : ColourMatrix A d) (hcong : EntryCongruent A b) :
    MulAction (labelRing K b)ˣ ↥(torsion ι b) where
  smul u x := torsionMap A b u.val x
  one_smul x := torsionMap_one b hA hcong x
  mul_smul u v x := torsionMap_mul b hA hcong u.val v.val x

theorem torsionAction_apply (b : ℕ) (hA : ColourMatrix A d) (hcong : EntryCongruent A b)
    (u : (labelRing K b)ˣ) (p : 𝓞 K) (hu : u.val = reduceLabel K b p) (x : ↥(torsion ι b)) :
    letI := torsionAction b hA hcong
    (u • x).val = torusAction (A p) x.val :=
  torsionMap_apply b hcong u.val p hu x

theorem torsionAction_nat (b : ℕ) (hA : ColourMatrix A d) (hcong : EntryCongruent A b)
    (u : (labelRing K b)ˣ) (n : ℕ) (hu : u.val = (n : labelRing K b)) (x : ↥(torsion ι b)) :
    letI := torsionAction b hA hcong
    u • x = n ^ d • x := by
  change torsionMap A b u.val x = n ^ d • x
  have hu' : u.val = reduceLabel K b (n : 𝓞 K) := by rw [map_natCast, hu]
  have hval : (n ^ d • x : ↥(torsion ι b)).val = n ^ d • x.val :=
    map_nsmul (torsion ι b).subtype _ _
  have hcast (k : ℕ) : (k : ℤ) • x.val = k • x.val := by simp
  apply Subtype.ext
  rw [torsionMap_apply b hcong _ _ hu', hA.nat, torusAction_scalar, hval, ← Nat.cast_pow, hcast]

end SarnakK.ColourMatrix
