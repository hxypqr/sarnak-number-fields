module

public import SarnakK.HeckeBridgeProjectedSizes

/-!
# Returning a projection estimate to intrinsic subgroup coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

namespace SubgroupModel
variable {b : ℕ} (J : SubgroupModel F b)

def intrinsic (b s W : ℕ) := reach b s (1+W) + cost b.factorial s W.factorial

theorem intrinsic_tower {b s W : ℕ → ℕ} (hb : TowerBound b) (hs : TowerBound s)
    (hW : TowerBound W) : TowerBound (fun n => intrinsic (b n) (s n) (W n)) :=
  inverseSize_tower hb hs hW

theorem transfer_smooth (hx : x ∈ J.T.image) (hs : (F.pack N W).smooth x) :
    (J.V.pack N (intrinsic b s W)).smooth x := by
  obtain ⟨u,hu,he,hz⟩ := J.V.sectionAt_lift hx
  obtain ⟨f,hf,he',h⟩ := hs
  refine ⟨u,hu,he,?_⟩
  intro t ht
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr ?_
  rintro (i|i)
  · change ‖(J.V.coord (u t)).1 i‖ ≤ _
    obtain ⟨p,hp,hp'⟩ := J.projection_ι i
    have hφ : S.φ (J.ι (u t)) = S.φ (f t) := by rw [J.inc.projection,he,he']
    rw [hp',(F.projection _ _).mp hφ]
    have hb : Fintype.card F.I ≤ b+b := (Nat.le_add_right _ d).trans
      ((F.dim.trans J.large).trans (Nat.le_add_left _ _))
    have hn : ‖(F.coord (f t)).1‖ ≤ (↑(1+W):ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr (fun j => ?_)
      exact (norm_le_pi_norm (F.space.coord (f t)) (.inl j)).trans
        ((h t ht).trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))
    have ha := polynomial_size hp hb (by exact_mod_cast Nat.le_add_right 1 W) hn
    rw [← Nat.cast_pow,← Nat.cast_mul] at ha
    exact ha.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  change ‖(J.V.coord (u t)).2 i‖ ≤ _
  rw [hz,Pi.zero_apply,norm_zero]
  positivity

theorem transfer_rational (hx : x ∈ J.T.image) (hs : (F.pack N W).rational x) :
    (J.V.pack N (intrinsic b s W)).rational x := by
  obtain ⟨u,hu,he,hz⟩ := J.V.sectionAt_lift hx
  obtain ⟨f,hf,he',h⟩ := hs
  refine ⟨u,hu,he,?_⟩
  intro m a c hac
  rintro (i|i)
  · change Cong _ _ ((J.V.coord (u a)).1 i) ((J.V.coord (u c)).1 i)
    obtain ⟨p,hp,hp'⟩ := J.projection_ι i
    have hφ (t) : S.φ (J.ι (u t)) = S.φ (f t) := by rw [J.inc.projection,he,he']
    rw [hp',hp',(F.projection _ _).mp (hφ a),(F.projection _ _).mp (hφ c)]
    have h' : ∀ j, Cong m W.factorial ((F.coord (f a)).1 j) ((F.coord (f c)).1 j) :=
      fun j => h hac (.inl j)
    exact (hp.common.eval h').enlarge
      (Nat.dvd_factorial (cost_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.le_add_left _ _))
  change Cong _ _ ((J.V.coord (u a)).2 i) ((J.V.coord (u c)).2 i)
  rw [hz,hz,Pi.zero_apply]
  exact Cong.zero

end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
