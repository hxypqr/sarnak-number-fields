module

public import SarnakK.SignBridgeGraphOrbitBound
public import SarnakK.SignBridgeGraphNames
public import SarnakK.SignBridgeGraphReduce

/-!
# Names for polynomial trajectories in a varying coordinate law
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

abbrev Orbit (e : Coordinates K) (r s : ℕ) :=
  {g : 𝓞 K → Space r // LatticeTrajectory e s g}

def basisTerms (e : Coordinates K) (s : ℕ) := Terms.monomials e (s*s)

abbrev Coefficients (e : Coordinates K) (r s : ℕ) :=
  Fin r → (basisTerms e s).index → ℝ

theorem normalized (hm : NilSize M s D) (g : Orbit e p.dim s) :
    ∃ a : Coefficients e p.dim s, ‖a‖ ≤ 1 ∧
      ∀ {F}, p.chart.Observable p.L F →
        ∀ x, F ((basisTerms e s).vector a x) = F (g.val x) := by
  obtain ⟨y,hy,hy'⟩ := bounded_path hm g.property
  choose a ha he using (show ∀ i : Fin p.dim, ∃ a : (basisTerms e s).index → ℝ,
    ‖a‖ ≤ 1 ∧ (fun x => y x i) = (basisTerms e s).eval a from hy)
  refine ⟨a,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ha,?_⟩
  intro F hf x
  rw [← hy' hf]
  exact congrArg F (funext fun i => (congrFun (he i) x).symm)

set_option maxHeartbeats 900000 in
theorem orbit_names (hm : NilSize M s D) (hr : p.dim ≤ r) (hh : 1 ≤ h)
    {u b : ℕ} (hbound : orbitCost r s D ((basisTerms e s).radius h) ≤ (h:ℝ)^u)
    (ht : UnitNames (Coefficients e p.dim s) h (u+9) b) :
    ∃ (U : Type) (_ : Fintype U), Fintype.card U ≤ h^b ∧
      ∃ q : Orbit e p.dim s → U, ∀ g g', q g = q g' →
      ∀ {F}, p.chart.Observable p.L F → ∀ x ∈ cube e h,
        ‖F (g.val x)-F (g'.val x)‖ ≤ 2*((h:ℝ)^9)⁻¹ := by
  obtain ⟨t,ht,_,n,hn⟩ := ht
  choose a ha he using (normalized (e := e) hm)
  refine ⟨↥t,inferInstance,by rw [Fintype.card_coe]; exact ht,n ∘ a,?_⟩
  intro g g' hq F hf x hx
  change n (a g) = n (a g') at hq
  rw [← he g hf,← he g' hf]
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have h₁ := hn _ (ha g)
  have h₂ := hn _ (ha g')
  rw [← hq,norm_sub_rev] at h₂
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ (n (a g)).val _).trans (add_le_add h₁ h₂)
  refine (coefficients_lip hm hr hf (basisTerms e s) _ _ (ha g) (ha g') hh hx).trans
    ((mul_le_mul hbound h₃ (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp
  ring

end SarnakK.PrimeTransfer.MarkGraph
