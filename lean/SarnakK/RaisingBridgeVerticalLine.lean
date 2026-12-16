module

public import SarnakK.RaisingBridgePowerFlow
public import SarnakK.RaisingBridgeKernelChart

/-!
# A central lattice line and its transverse section

The first nonzero coordinate is linear along the real flow. Fixing
that coordinate to zero picks out one representative of each coset.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}


structure VerticalLine (M : Realization p) (s D : ℕ) where
  size : NilSize M s D
  x : M.G
  central : ∀ y, Commute x y
  integral : x ∈ M.lattice
  small : ‖M.law.coord x‖ ≤ D
  j : Fin p.dim
  before : ∀ i, i < j → M.law.coord x i = 0
  a : ℤ
  active : a ≠ 0
  pivot : M.law.coord x j = a
  flow : PowerFlow M x

namespace VerticalLine

theorem exists_of_point (h : NilSize M s D) (x : M.G)
    (hc : ∀ y, Commute x y) (hi : x ∈ M.lattice) (hs : ‖M.law.coord x‖ ≤ D) (hn : x ≠ 1)
    (u : PowerFlow M x) : ∃ c : VerticalLine M s D, c.x = x ∧ ∀ t, c.flow.z t = u.z t := by
  let Z := Finset.univ.filter (fun j => M.law.coord x j ≠ 0)
  have hz : Z.Nonempty := by
    by_contra h0
    apply hn
    apply M.law.coord.injective
    rw [h.identity]
    funext j
    by_contra hj
    exact h0 ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let j := Z.min' hz
  have hj : M.law.coord x j ≠ 0 := (Finset.mem_filter.mp (Z.min'_mem hz)).2
  have hb (i) (hi : i < j) : M.law.coord x i = 0 := by
    by_contra hi'
    exact hi.not_ge (Z.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩))
  obtain ⟨a,ha⟩ := (h.integral _).mp hi j
  have ha' : a ≠ 0 := by intro h0; exact hj (by rw [ha,h0,Int.cast_zero])
  exact ⟨⟨h,x,hc,hi,hs,j,hb,a,ha',ha,u⟩,rfl,fun _ => rfl⟩

variable (c : VerticalLine M s D)

def line : CentralLine M.lattice := c.flow.central c.integral c.central

theorem height : c.a.natAbs ≤ D := by
  have he := (norm_le_pi_norm (M.law.coord c.x) c.j).trans c.small
  rw [c.pivot,Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs] at he
  exact_mod_cast he

theorem nontrivial : 1 ≤ |(c.a:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr c.active

theorem slope (i : Fin p.dim) (hi : i ≤ c.j) (t : ℝ) :
    M.law.coord (c.line.z t) i = t * M.law.coord c.x i := by
  have hn (m : ℕ) : M.law.coord (c.x^m) i = (m:ℝ)*M.law.coord c.x i := by
    induction m with
    | zero => simp [c.size.identity]
    | succ m ih =>
      rw [pow_succ,c.size.chain.add _ _ _ (.inr fun k hk => c.before k (hk.trans_le hi)),
        ih,Nat.cast_succ,add_mul,one_mul]
  have he : c.flow.P i = Polynomial.X * Polynomial.C (M.law.coord c.x i) := by
    apply on_naturals
    intro m
    rw [← c.flow.coord,c.flow.nat,hn,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  change M.law.coord (c.flow.z t) i = _
  rw [c.flow.coord,he,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]

theorem low (i : Fin p.dim) (hi : i < c.j) (t : ℝ) : M.law.coord (c.line.z t) i = 0 := by
  rw [c.slope i hi.le,c.before i hi,mul_zero]

theorem drift (y : M.G) (t : ℝ) :
    M.law.coord (y*c.line.z t) c.j = M.law.coord y c.j + t * c.a := by
  rw [c.size.chain.add _ _ _ (.inr fun i hi => c.low i hi t),c.slope _ le_rfl,c.pivot]

def time (y : M.G) := -M.law.coord y c.j / (c.a:ℝ)

def fix (y : M.G) := y*c.line.z (c.time y)

theorem fix_pivot (y : M.G) : M.law.coord (c.fix y) c.j = 0 := by
  have hn : (c.a:ℝ) ≠ 0 := by exact_mod_cast c.active
  rw [fix,c.drift,time,div_mul_cancel₀ _ hn,add_neg_cancel]

theorem fixed {y : M.G} (hy : M.law.coord y c.j = 0) : c.fix y = y := by
  rw [fix,time,hy,neg_zero,zero_div,c.line.zero,mul_one]

theorem shift_fix (y : M.G) (t : ℝ) : c.fix (y*c.line.z t) = c.fix y := by
  have hn : (c.a:ℝ) ≠ 0 := by exact_mod_cast c.active
  have he : t + c.time (y*c.line.z t) = c.time y := by
    rw [time,time,c.drift]
    field_simp
    ring
  rw [fix,fix,mul_assoc,← c.line.add,he]

abbrev Q := M.G ⧸ c.line.subgroup

def π : M.G →* c.Q := QuotientGroup.mk' c.line.subgroup

theorem project_fix (y : M.G) : c.π (c.fix y) = c.π y := by
  have he : c.π (c.line.z (c.time y)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  rw [fix,map_mul,he,mul_one]

def rep (y : c.Q) : M.G := c.fix y.out

theorem rep_project (y : M.G) : c.rep (c.π y) = c.fix y := by
  have he : c.π (c.π y).out = c.π y := Quotient.out_eq _
  have hh : c.π (y⁻¹*(c.π y).out) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  obtain ⟨t,ht⟩ := (QuotientGroup.eq_one_iff _).mp hh
  have hf : (c.π y).out = y * c.line.z t := by rw [ht,mul_inv_cancel_left]
  rw [rep,hf,c.shift_fix]

theorem project_rep (y : c.Q) : c.π (c.rep y) = y :=
  (c.project_fix _).trans (Quotient.out_eq _)

theorem rep_pivot (y : c.Q) : M.law.coord (c.rep y) c.j = 0 := c.fix_pivot _

theorem rep_mul (y z : c.Q) : c.rep (y*z) = c.fix (c.rep y*c.rep z) := by
  rw [← c.rep_project, map_mul,c.project_rep,c.project_rep]

theorem rep_inv (y : c.Q) : c.rep y⁻¹ = c.fix (c.rep y)⁻¹ := by
  rw [← c.rep_project,map_inv,c.project_rep]

theorem rep_one : c.rep 1 = 1 := by
  rw [← map_one c.π,c.rep_project,c.fixed (by rw [c.size.identity,Pi.zero_apply])]

end VerticalLine
end SarnakK.PrimeTransfer
