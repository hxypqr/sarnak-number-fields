module

public import SarnakK.HeckeBridgeRays

/-!
# Density of the boundary strips inside a residue class
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

theorem ray_norm (e : Coordinates K) (p : 𝓞 K) (j : J) :
    ‖rawTime e (p*timeBasis e j)‖ ≤ ‖timeMul e p‖ := by
  rw [← timeMul_raw]
  refine ((timeMul e p).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  change ‖(e (timeBasis e j) i:ℝ)‖ ≤ 1
  simp only [timeBasis,AddEquiv.apply_symm_apply,Pi.single_apply]
  split <;> simp

omit [NumberField K] in
theorem class_prime (p : 𝓞 K) : latticeClass p p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))

variable {V : Type} [Fintype V] [Fintype (LatticeClass p)] {z : V → 𝓞 K} {r : LatticeClass p}

theorem ray_count (u : LinearCut K) (hp : p ≠ 0) (hs : 0 < H)
    (hn : ‖timeMul e p‖ * ((H * spacing dK q L:ℕ):ℝ) ≤ N)
    (hi : Function.Injective z) (hz : ∀ v, z v ∈ cube e N)
    (hr : ∀ v, latticeClass p (z v) = r) (hu : ∀ v, crossing e p q L u (z v)) :
    Fintype.card V * H * Fintype.card (LatticeClass p) ≤ (centredBox e (3*N)).card := by
  have : Nonempty J := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : J => |u.1 (p*timeBasis e i)|) Finset.univ_nonempty
  obtain ⟨s⟩ := short_section e hp rfl
  have hm : ‖timeMul e p‖ ≤ N := by
    have : 1 ≤ ((H * spacing dK q L:ℕ):ℝ) :=
      by exact_mod_cast (show 1 ≤ H * spacing dK q L from
        Nat.succ_le_iff.mpr (by unfold spacing; positivity))
    exact (le_mul_of_one_le_right (norm_nonneg _) this).trans hn
  let w (k : Fin H) := (k.val * spacing dK q L) • (p*timeBasis e j)
  have hw (k : Fin H) : ‖rawTime e (w k)‖ ≤ N := by
    unfold w
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg _),mul_comm]
    exact (mul_le_mul (ray_norm _ _ _)
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ k.isLt.le)) (Nat.cast_nonneg _) (norm_nonneg _)).trans hn
  have hb (a : LatticeClass p) : ‖rawTime e (s.rep a)‖ ≤ N := by
    obtain ⟨x,hx,he⟩ := s.small a
    rw [← he]
    exact ((timeMul e p).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hm)
  have hmem (v : V) (k : Fin H) (a : LatticeClass p) :
      z v + w k + s.rep a ∈ centredBox e (3*N) := by
    rw [raw_centred _ (by positivity),map_add,map_add]
    have h₁ := (norm_add_le _ _).trans (add_le_add (cube_raw e (hz v)) (hw k))
    exact (norm_add_le _ _).trans ((add_le_add h₁ (hb a)).trans_eq (by ring))
  let f (x : (V × Fin H) × LatticeClass p) : ↥(centredBox e (3*N)) :=
    ⟨_,hmem x.1.1 x.1.2 x.2⟩
  have hc (v : V) (k : Fin H) (a : LatticeClass p) :
      latticeClass p (z v + w k + s.rep a) = r + a := by
    simp only [map_add,hr,w,map_nsmul,map_mul,class_prime,zero_mul,smul_zero,add_zero,
      show latticeClass p (s.rep a) = a from s.residue a]
  have hf : Function.Injective f := by
    rintro ⟨⟨v,k⟩,a⟩ ⟨⟨v',k'⟩,a'⟩ he
    have ht : z v + w k + s.rep a = z v' + w k' + s.rep a' := congrArg Subtype.val he
    have ha := congrArg (latticeClass p) ht
    rw [hc,hc] at ha
    obtain rfl : a = a' := add_left_cancel ha
    have h₁ := add_right_cancel ht
    have h₂ : k = k' := Fin.ext (Nat.le_antisymm
      ((hu v').separate (hu v) j (fun i => hj i (Finset.mem_univ _)) h₁.symm)
      ((hu v).separate (hu v') j (fun i => hj i (Finset.mem_univ _)) h₁))
    subst k'
    obtain rfl := hi (add_right_cancel h₁)
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

end SarnakK.PrimeTransfer.MarkWave
