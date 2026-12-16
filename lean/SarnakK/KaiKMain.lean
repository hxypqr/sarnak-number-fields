module

public import SarnakK.KaiKSimultaneous

/-!
# From simultaneous primes on the standard lattice to arbitrary input modules
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K E I J : Type} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Fintype I]
local notation "dK" => Module.finrank ℚ K

namespace Kai

/-- Apply the fixed-dimensional prime theorem exactly once, after
changing the lattice coordinates and identifying all local factors.
No uniformity in a family of fractional ideals is required. -/
theorem Simultaneous.linear {e : Coordinates K} (h : Simultaneous e) :
    KaiLinear e := by
  intro A hA d t
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [h.uniform hA d t,eventually_gt_atTop 0] with N hN hn
  intro E _ _ I J _ f hi hd s hs ht b L hH hL β hβ Ω hc hm hb D hD
  let g := relabel f
  let u := s.equivFin.symm
  obtain ⟨W,hc',hm',hb',hvol,hD'⟩ := relabel_body f hc hm hb hD
  have hx := hN _ ⟨hi,hd⟩ _ ⟨hs,ht⟩
    (fun j => b (u j)) (fun j => pull g (L (u j)))
    (fun j => relabel_height (hH _ (u j).property))
    (fun j k hjk => pull_finite g _ _
      (hL _ (u j).property _ (u k).property (fun he => hjk (u.injective (Subtype.ext he)))))
    W hc' hm' hb' _ hD'
  rw [hvol,beta_eq,← factors_eq g hβ,pull_sum] at hx
  rw [abs_div,abs_of_pos (show 0 < (N:ℝ)^Fintype.card I by positivity)]
  refine (div_le_iff₀ (by positivity)).mpr (hx.trans_eq ?_)
  ring

/-- A single cited statement in a single basis suffices for the whole
family of coordinate systems appearing in the disjointness assertion. -/
theorem Simultaneous.all_bases {e : Coordinates K} (h : Simultaneous e) :
    ∀ e' : Coordinates K, KaiLinear e' :=
  h.linear.changeBasis

end Kai
end SarnakK.PrimeClasses
