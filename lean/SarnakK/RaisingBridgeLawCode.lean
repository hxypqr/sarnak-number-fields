module

public import SarnakK.RaisingBridgePolyCode

/-!
# Uniform group laws determined by coefficient codes

The coordinate identity is a group isomorphism preserving the
distinguished generators. Integer shifts and the displacement metric
therefore agree for all realizations with the same code.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

abbrev LawCode (r s D : ℕ) := Fin r → PolyCode (Fin r ⊕ Fin r) s D

def lawExponent (r s : ℕ) := polyCodeExponent (Fin r ⊕ Fin r) s * r

set_option maxHeartbeats 1200000 in
theorem lawCode_card (r s : ℕ) {D : ℕ} (hD : 2 ≤ D) :
    Fintype.card (LawCode r s D) ≤ D^(lawExponent r s) := by
  rw [Fintype.card_fun,Fintype.card_fin,lawExponent,pow_mul]
  exact Nat.pow_le_pow_left (polyCode_card (Fin r ⊕ Fin r) s hD) r

structure FixedLaw (r s D : ℕ) where
  chart : Chart r
  degree : ℕ
  L : ℝ
  nonneg : 0 ≤ L
  M : Realization ⟨r,chart,degree,L,nonneg⟩
  size : NilSize M s D

namespace FixedLaw

variable {r s D : ℕ} (p q : FixedLaw r s D)

abbrev pres : Presentation := ⟨r,p.chart,p.degree,p.L,p.nonneg⟩

def code : LawCode r s D := fun i => (p.size.mul i).code

def congruence (he : p.code = q.code) : p.M.G ≃* q.M.G where
  toEquiv := p.M.law.coord.trans q.M.law.coord.symm
  map_mul' := by
    intro x y
    apply q.M.law.coord.injective
    funext i
    have hm := PolySize.code_eq (p.size.mul i) (q.size.mul i) (congrFun he i)
    change q.M.law.coord (q.M.law.coord.symm (p.M.law.coord (x*y))) i =
      q.M.law.coord (q.M.law.coord.symm (p.M.law.coord x) *
        q.M.law.coord.symm (p.M.law.coord y)) i
    rw [Equiv.apply_symm_apply,p.M.law.mulLaw,q.M.law.mulLaw,hm,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable {p q}

theorem coord_congruence (he : p.code = q.code) (x : p.M.G) :
    q.M.law.coord (p.congruence q he x) = p.M.law.coord x :=
  q.M.law.coord.apply_symm_apply _

theorem gen_congruence (he : p.code = q.code) (i : Fin r) :
    p.congruence q he (p.M.gen i) = q.M.gen i := by
  apply q.M.law.coord.injective
  rw [coord_congruence,p.size.gen,q.size.gen]

theorem lattice_congruence (he : p.code = q.code) (x : p.M.G) :
    p.congruence q he x ∈ q.M.lattice ↔ x ∈ p.M.lattice := by
  rw [p.size.integral,q.size.integral,coord_congruence]

theorem shift_eq (he : p.code = q.code) (i : Fin r) (x : Space r) (m : ℤ) :
    p.chart.shift i x m = q.chart.shift i x m := by
  obtain ⟨y,rfl⟩ := p.M.law.coord.surjective x
  have ht := coord_congruence he (y * p.M.gen i ^ m)
  rw [map_mul,map_zpow,gen_congruence,q.size.exactAction.power,
    p.size.exactAction.power,coord_congruence] at ht
  exact ht.symm

theorem displacement_eq (he : p.code = q.code) (x y : Space r) :
    p.chart.displacement x y = q.chart.displacement x y := by
  obtain ⟨a,rfl⟩ := p.M.law.coord.surjective x
  obtain ⟨b,rfl⟩ := p.M.law.coord.surjective y
  have ht := coord_congruence he (a * b⁻¹)
  rw [map_mul,map_inv,← q.size.displacement,← p.size.displacement,
    coord_congruence,coord_congruence] at ht
  exact ht.symm

theorem transfer (he : p.code = q.code) (hl : p.L ≤ q.L) {F : Space r → ℂ}
    (hf : p.chart.Observable p.L F) : q.chart.Observable q.L F := by
  refine ⟨hf.unit,fun i x m => ?_,fun x y => ?_⟩
  · rw [← shift_eq he]
    exact hf.period i x m
  rw [← displacement_eq he]
  exact (hf.lip x y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

end FixedLaw

variable {e : Coordinates K} {r s D : ℕ} {f : 𝓞 K → ℂ}

theorem NilAtom.top (hf : NilAtom e (r+1) s D f) (hl : ¬NilAtom e r s D f) :
    ∃ (p : FixedLaw (r+1) s D) (F : Space (r+1) → ℂ) (g : 𝓞 K → Space (r+1)),
      p.chart.Observable p.L F ∧ LatticeTrajectory e s g ∧ f = F ∘ g := by
  rcases hf with h|⟨⟨⟨n,A,l,L,hL⟩,F,hF⟩,M,hd,hM,x,hx,he⟩
  · exact (hl (Or.inl h)).elim
  have hn : ¬n ≤ r := fun h => hl (Or.inr ⟨⟨⟨n,A,l,L,hL⟩,F,hF⟩,M,h,hM,x,hx,he⟩)
  change n ≤ r+1 at hd
  have h : n = r+1 := by omega
  subst n
  exact ⟨⟨A,l,L,hL,M,hM⟩,F,x,hF,hx,he⟩

end SarnakK.PrimeTransfer
