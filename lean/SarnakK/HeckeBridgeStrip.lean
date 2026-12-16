module

public import SarnakK.HeckeBridgeRayPacking

/-!
# Simultaneous clearance for the test cuts and all cube faces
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

variable {V : Type} [Fintype V] [Fintype (LatticeClass p)] {z : V → 𝓞 K} {r : LatticeClass p}

/-- A single full-sized residue slice. -/
structure SliceBounds (e : Coordinates K) (p : 𝓞 K) [Fintype (LatticeClass p)]
    (N : ℕ) (r : LatticeClass p) (z : V → 𝓞 K) : Prop where
  nonzero : p ≠ 0
  pos : 0 < N
  inj : Function.Injective z
  mem : ∀ v, z v ∈ cube e N
  residue : ∀ v, latticeClass p (z v) = r
  lower : (N:ℝ)^dK ≤ 8^dK * (Fintype.card (LatticeClass p)*(Fintype.card V:ℝ))

namespace SliceBounds

theorem strip (h : SliceBounds e p N r z) (u : LinearCut K) (hs : 0 < H)
    (hn : ‖timeMul e p‖ * ((H * spacing dK q L:ℕ):ℝ) ≤ N) :
    ((Finset.univ.filter (fun v => crossing e p q L u (z v))).card:ℝ) * H ≤
      56^dK * Fintype.card V := by
  let S := Finset.univ.filter (fun v => crossing e p q L u (z v))
  have hc := ray_count (z := fun v : ↥S => z v.val) u h.nonzero hs hn
    (h.inj.comp Subtype.val_injective) (fun v => h.mem _) (fun v => h.residue _)
    (fun v => (Finset.mem_filter.mp v.property).2)
  rw [Fintype.card_coe] at hc
  have h₁ : (S.card:ℝ) * H * Fintype.card (LatticeClass p) ≤ (centredBox e (3*N)).card :=
    by exact_mod_cast hc
  have h₂ := h₁.trans (box_bound e (by norm_num) (by exact_mod_cast h.pos))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h.lower (by positivity))
  have h₄ : 0 < (Fintype.card (LatticeClass p):ℝ) := by positivity
  refine le_of_mul_le_mul_right (h₃.trans_eq ?_) h₄
  rw [← mul_assoc,← mul_pow]
  norm_num
  ring

theorem clear {k : ℕ} (h : SliceBounds e p N r z) (B : Fin k → LinearCut K)
    (hs : 0 < H) (hn : ‖timeMul e p‖ * ((H * spacing dK q L:ℕ):ℝ) ≤ N) :
    ∃ I : Finset V,
      ((Fintype.card V:ℝ) - I.card) * H ≤ ((k + 2*dK:ℕ):ℝ) * (56^dK * Fintype.card V) ∧
      ∀ v ∈ I, ∀ t ∈ cube e L, z v + p*(q • t) ∈ cube e N ∧
        (∀ i, cutAt (B i) (z v) ↔ cutAt (B i) (z v + p*(q • t))) := by
  obtain ⟨C,hC⟩ := cube_cuts e N
  let u := Fin.append B C
  let S (i : Fin (k + 2*dK)) := Finset.univ.filter (fun v => crossing e p q L (u i) (z v))
  let E := Finset.univ.biUnion S
  refine ⟨Eᶜ,?_,?_⟩
  · have hc : (E.card:ℝ) ≤ ∑ i, ((S i).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := S))
    rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),sub_sub_cancel]
    refine (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun i _ => h.strip (u i) hs hn)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  intro v hv t ht
  have he (i) : cutAt (u i) (z v) ↔ cutAt (u i) (z v + p*(q • t)) := by
    by_contra hn'
    exact Finset.mem_compl.mp hv (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,hn'⟩⟩)
  rw [Fin.forall_fin_add] at he
  simp only [u,Fin.append_left,Fin.append_right] at he
  exact ⟨(hC _).mp (fun i => (he.2 i).mp ((hC _).mpr (h.mem v) i)),he.1⟩

end SliceBounds
end SarnakK.PrimeTransfer.MarkWave
