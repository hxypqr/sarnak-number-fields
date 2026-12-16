module

public import SarnakK.SignBridgeLiftList

/-!
# Transport of arbitrary stored clusters along a surviving edge
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

variable {r m t : ℕ} {e : Arrow V P} {c : P} {a : ℝ}

/-- A single pair of counts for each radius controls every cluster
through the source with the distinguished label. -/
def GoodCounts (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (t : ℕ) (c : P) (e : Arrow V P) :=
  ∀ j ≤ 10, measured G R (4*j+2) t c e

def Covered (G : Graph V P) (D : CoverList R r k m) (a : ℝ) (c : P) (e : Arrow V P) :=
  ∀ j ≤ 10, ∀ A ∈ D.sets j, source e c ∈ A →
    (2*a)*(A.card:ℝ) ≤ (successful G e A).card

set_option maxHeartbeats 1000000 in
theorem Frame.transport (h : Frame G χ R L W k J) {D : CoverList R r k m}
    (he : e ∈ G) (ht : 2*k ≤ t) (ha : 0 ≤ a) (hsmall : (t:ℝ) ≤ (2*a)*r)
    (h₁ : GoodCounts G R t c e) (h₂ : Covered G D a c e)
    {U : Type} {z : U → Point V P} {x y : U} (hx : z x = source e c)
    (hy : z y = target e c) :
    transportReady z (steps R) r a x y (matching G e) := by
  intro j hj S hs hsize
  obtain ⟨A,hA,hx',hS,hr⟩ := D.cover (by omega : j ≤ 12) hs.2 hsize hs.1
  rw [hx] at hx'
  have hsu := h₂ j hj A hA hx'
  let W' := successful G e A
  have hw : t ≤ W'.card := Nat.cast_le.mp <| hsmall.trans
    ((mul_le_mul_of_nonneg_left (hsize.trans (Nat.cast_le.mpr hS)) (by positivity)).trans hsu)
  have hrow := (h₁ j hj).estimates hr hx' hw
  refine ⟨A,W',agree G R (4*j+2) e,send G e,⟨by rw [hx]; exact hx',?_⟩,hS,
    Finset.filter_subset _ _,?_,hsu,?_,?_,?_,?_,hrow.2,?_⟩
  · intro v hv w hw'
    exact h.mono _ (4*(j+1)) (by omega : 4*j+2 ≤ 4*(j+1)) (by omega) v w (hr v hv w hw')
  · rw [hx]
    exact Finset.mem_filter.mpr ⟨hx',accepts.start he c⟩
  · exact fun _ hu _ hv he' => h.toSimple.send_injective (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 he'
  · rw [hx,hy,h.toSimple.send_start he c]
  · exact fun v hv => (Finset.mem_filter.mp hv).2.sent
  · rw [hx]
    exact hrow.1
  intro v _ w _ hw'
  exact h.mono _ (4*(j+1)) (by omega : 4*j+2+2 ≤ 4*(j+1)) (by omega) _ _
    (h.transport_common (by omega : 4*j+2+1 < 51) (ht.trans hw) v w hw')

end SarnakK.SimLift
