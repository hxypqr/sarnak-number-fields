module

public import SarnakK.HeckeBridgeSmoothBox
public import SarnakK.HeckeBridgeRestoredRational
public import SarnakK.MarkWaveLawShift

/-!
# Smooth and rational estimates in flagged coordinates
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

theorem profile (F : Flag e S d k s) (hg : g ∈ S.paths) :
    Interpolation.Profile e F.space.coord s g := by
  intro i
  have hd : F.space.degree i ≤ s := by
    change F.I ⊕ Fin d at i
    rcases i with i|j
    · exact F.base_bound _
    exact F.bound _
  exact (((F.space.graded _).mp hg) i).raise hd

theorem ray_degree (F : Flag e S d k s) (hg : g ∈ S.paths) :
    RayDegree F.space.coord s g := fun i => (F.profile hg i).rays

def rationalBound (s k Q u : ℕ) := restoredCost k.factorial s s k.factorial Q u

theorem rationalBound_tower {k s Q u : ℕ → ℕ} (hs : TowerBound s) (hk : TowerBound k)
    (hQ : TowerBound Q) (hu : TowerBound u) :
    TowerBound (fun n => rationalBound (s n) (k n) (Q n) (u n)) := by
  have h := (variable_power hk hk).mono (fun _ => Nat.factorial_le_pow _)
  exact restoredCost_tower h hs hs h hQ hu

namespace Arithmetic

theorem rational (h : F.Arithmetic) {q : ℕ} (hq : 0 < q) (hu : q ≤ u)
    {b : 𝓞 K} {z : G} (hz : z ∈ S.Γ)
    (hg : γ ∈ S.paths) (hp : PositiveRational e X Q γ) (hr : R ∈ S.paths)
    (he : ∀ y, R (b+(q:𝓞 K)*y) = γ y * z) :
    RationalPath X (rationalBound s k Q u) R := by
  obtain ⟨m,hm,hpos,hΓ⟩ := h.lattice
  refine restored_rational hp (F.ray_degree hg) h.law.laws ?_ (F.ray_degree hr) hq hu he
  intro i
  exact Denom.enlarge (hΓ.denominator _ hz i) (Nat.dvd_factorial hpos hm)

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem smooth (h : F.Arithmetic) (hg : g ∈ S.paths)
    (hs : PositiveSmooth e L Q g) (h0 : g 0 = 1)
    (hl : smoothThreshold s dK k (MarkWave.conjugateCost k s k) Q ≤ L) :
    BoxValues e X L (smoothRange s dK k (MarkWave.conjugateCost k s k) Q) g :=
  smooth_box (G := G) F.grades hg (fun _ hf => F.profile hf) hs h0 h.lower h.size hl

theorem choose_reps (h : F.Arithmetic) (x : G) :
    ∃ a, ∃ z ∈ S.Γ, x = a*z ∧ ‖X a‖ ≤ k ∧
      ∀ y w, dist (a*y) (a*w) ≤ shiftCost k s k * dist y w := by
  obtain ⟨a,z,hz,he,ha⟩ := h.reps x
  exact ⟨a,z,hz,he,ha,h.translate h.pos ha⟩

end Arithmetic
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
