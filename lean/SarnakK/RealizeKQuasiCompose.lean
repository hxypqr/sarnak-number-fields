module

public import SarnakK.RealizeKQuasiScales

/-!
# Complexity after dyadic reparametrization
-/

@[expose] public section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
namespace Cost

variable {f g : ℕ → ℕ}

theorem Small.comp (hf : Small f) (hg : Small g) : Small (fun n => f (g n)) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨m,hm⟩ := (hg.add (Small.const 2)).pow k
  exact ⟨m,fun n => (hk (g n)).trans (hm n)⟩

theorem Single.comp (hf : Single f) (hg : Small g) : Single (fun n => f (g n)) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨_,ha.comp hg,fun n => h (g n)⟩

end Cost

namespace Quasi
open Cost

theorem dyadic_bounds (g : ℕ → ℕ) (hg : Small g) :
    ∃ c, ∀ k, 4+100*(rank (g k)+1)^2 ≤ (k+2)^c ∧ total (g k) ≤ budget c k := by
  have hs := rank_small.comp hg
  obtain ⟨a,ha⟩ := (Small.const 4).add ((Small.const 100).mul ((hs.add (Small.const 1)).pow 2))
  obtain ⟨b,hb⟩ := (total_single.comp hg).envelope
  refine ⟨max a b,fun k => ⟨(ha k).trans ?_,(hb k).trans ?_⟩⟩
  · exact Nat.pow_le_pow_right (by omega) (le_max_left ..)
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (le_max_right ..))

end Quasi
end SarnakK.Hecke.CoordinateInverse.Derivative
