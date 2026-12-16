module

public import SarnakK.PlaneKBracketCells

/-!
# Exact affine bracket forms on a dense restriction
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

variable [NeZero M] {B : Finset (ZMod M)} {S : Finset (AddChar (ZMod M) ℂ)}
  {f : ZMod M → Target d} {A : Finset ℤ}

theorem linear_patch (C : Lattice.Chart S k) (hf : Freiman f 6 B)
    (hs : ∀ x ∈ bohr S (1/4), x ∈ quad B) (hn : A.Nonempty)
    (hA : ∀ x ∈ A, (x:ZMod M) ∈ B) :
    ∃ H ⊆ A, A.card ≤ 2^cellCost k * H.card ∧
      ∃ (l : Fin k → ℤ) (L : V k →ₗ[ℝ] V d) (b : V d),
        ∀ x ∈ H, f (x:ZMod M) = phases d (L (coordinates M l x) + b) := by
  obtain ⟨L,hL⟩ := chart_linear C (extend f B)
    (fun _ hx _ hy hxy => hf.add (hs _ hx) (hs _ hy) (hs _ hxy))
  obtain ⟨l,hl⟩ := chart_frequencies C
  obtain ⟨H,hH,hh,hd⟩ := coordinate_cluster M l A
  have hh' : 0 < H.card := Nat.pos_of_mul_pos_left ((Finset.card_pos.mpr hn).trans_le hh)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hh'
  obtain ⟨b,hb⟩ := phases_onto d (f (y:ZMod M)-phases d (L (coordinates M l y)))
  refine ⟨H,hH,hh,l,L,b,fun x hx => ?_⟩
  have ht := hd x hx y hy
  have he := chart_difference C hl x y (ht.trans (scale_small _))
  have h' := hL ((x:ZMod M)-y) (by rwa [he])
  rw [he,map_sub,map_sub,hf.sub (hA _ (hH hx)) (hA _ (hH hy))] at h'
  rw [map_add,hb]
  exact (sub_eq_iff_eq_add.mp h'.symm).trans (by abel)

theorem linear_coefficients (L : V k →ₗ[ℝ] V d) :
    ∃ v : Fin k → V d, ∀ x : V k, ∀ j, L x j = ∑ i, v i j * x i := by
  let e (i : Fin k) : V k := Pi.single i 1
  refine ⟨fun i => L (e i),fun x j => ?_⟩
  have h : x = ∑ i, x i • e i := by
    ext i
    simp [Finset.sum_apply,e,Pi.single_apply]
  conv_lhs => rw [h,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
