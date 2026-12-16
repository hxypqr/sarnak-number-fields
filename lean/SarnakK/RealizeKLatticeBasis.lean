module

public import SarnakK.RealizeKLatticeFrame

/-!
# Constructing the integral frame by coordinate elimination
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators

variable {r n : ℕ} {Λ : AddSubgroup (V r)} {b x : V r} {j : Fin r}

theorem lift_frame (hb : Shortest Λ b) (he : |b j| = ‖b‖) (hj : b j ≠ 0)
    (F : Frame (projected Λ b j) n) : Nonempty (Frame Λ (n+1)) := by
  choose u hu hp hq using fun i => lift_exists hb hj (F.mem i)
  let p := project b j
  let R := residual p F.coord u
  let c : Fin (F.d+1) → V r →ₗ[ℝ] ℝ :=
    Fin.cons ((ratio b j).comp R) (fun i => (F.coord i).comp p)
  refine ⟨⟨F.d+1,Nat.succ_le_succ F.size,Fin.cons b u,?_,c,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hb.mem
    | succ i => rw [Fin.cons_succ]; exact hu _
  intro x hx
  have hx' : p x ∈ projected Λ b j := ⟨x,hx,rfl⟩
  obtain ⟨m,hm,hx'',hs⟩ := F.expand _ hx'
  have hpx : p x = ∑ i, m i • p (u i) := by simpa only [p,hp] using hx''
  have hsp : ∑ i, ‖m i • p (u i)‖ ≤ 9^n * ‖p x‖ := by simpa only [p,hp] using hs
  have hsu (i) : ‖u i‖ ≤ 2*‖p (u i)‖ := by rw [show p (u i) = F.gen i from hp i]; exact hq _
  have hcost := lift_cost (project_bound he hj x) hsu hsp
  obtain ⟨k,hk,hr⟩ := zero_project hb hj (residual_mem hu hx hm) (residual_zero hm hpx)
  refine ⟨Fin.cons k m,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [c,Fin.cons_zero,LinearMap.comp_apply] using hk
    | succ i => simpa only [c,Fin.cons_succ,LinearMap.comp_apply] using hm i
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [residual_eval _ _ _ hm] at hr
    exact sub_eq_iff_eq_add.mp hr
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [← hr,residual_eval _ _ _ hm]
  exact hcost

def Supported (Λ : AddSubgroup (V r)) (A : Finset (Fin r)) : Prop :=
  ∀ x ∈ Λ, ∀ i ∉ A, x i = 0

theorem Supported.projected {A : Finset (Fin r)} (hs : Supported Λ A)
    (hb : Shortest Λ b) (hj : b j ≠ 0) :
    Supported (Lattice.projected Λ b j) (A.erase j) := by
  rintro _ ⟨x,hx,rfl⟩ i hi
  by_cases he : i = j
  · subst i; exact project_zero hj _
  have ha : i ∉ A := fun h => hi (Finset.mem_erase.mpr ⟨he,h⟩)
  change project b j x i = 0
  rw [project_apply,Pi.sub_apply,Pi.smul_apply,hs x hx _ ha,hs b hb.mem _ ha,smul_zero,sub_zero]

theorem frame_supported {Λ : AddSubgroup (V r)} (A : Finset (Fin r)) (hl : LocFinite Λ) (hs : Supported Λ A) :
    Nonempty (Frame Λ A.card) := by
  by_cases hn : ∃ x ∈ Λ, x ≠ 0
  · obtain ⟨b,hb⟩ := hl.shortest hn
    obtain ⟨j,he,hj⟩ := hb.coordinate
    have hj' : j ∈ A := of_not_not fun h => hj (hs b hb.mem j h)
    obtain ⟨F⟩ := frame_supported (A.erase j) (hl.project hb hj) (hs.projected hb hj)
    have hsize : A.card = (A.erase j).card + 1 := (Finset.card_erase_add_one hj').symm
    rw [hsize]
    exact lift_frame hb he hj F
  exact trivial_frame hn _
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem hj'

theorem LocFinite.frame (hl : LocFinite Λ) : Nonempty (Frame Λ r) := by
  simpa using frame_supported Finset.univ hl (by intro x hx i hi; simp at hi)

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
