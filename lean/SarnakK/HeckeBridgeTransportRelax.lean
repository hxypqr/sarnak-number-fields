module

public import SarnakK.HeckeBridgeTransportChain

/-!
# Changing a transport table by uniform inclusions and increasing its budgets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
variable {G H D : Type} [Group G] [Group H]

variable [Fintype D] {R : D → Type} [∀ d, Fintype (R d)]
    {A : Type} [AddCommGroup A] {U V H' : Subgroup G}
    {ρ b : ℝ} {N : ℕ} {x : G}
    {L : ∀ d, R d → G →* G} {M : ∀ d, R d → A →+ A}

variable {P Q W U V T : G → Pair G → Prop} {N' : ℕ} {b' : ℝ}

def Table.relax (a : Table ρ L x P Q W N b) (hN : N ≤ N') (hb : b ≤ b')
    (hp : ∀ x p, U x p → P x p) (hq : ∀ x p, Q x p → V x p)
    (hw : ∀ p, W x p → T x p) : Table ρ L x U V T N' b' where
  I := a.I
  card := a.card.trans hN
  value := a.value
  good i := hw _ (a.good i)
  exceptional := a.exceptional
  budget := a.budget.trans hb
  cover := by
    intro d r he p h
    obtain ⟨i,hi⟩ := a.cover d r he p (hp _ _ h)
    exact ⟨i,hq _ _ hi⟩

def Table.start {S H : Subgroup G} {s t : Sizes G} (hx : x ∈ S)
    (hs : t.smooth 1) (hr : t.rational 1) :
    Table ρ L x (Admits S H s) (Admits S H s) (Admits ⊤ S t) 1 0 where
  I := Unit
  card := by simp
  value _ := ⟨1,1⟩
  good _ := ⟨trivial,trivial,hs,hr,by simpa [Pair.modify] using hx⟩
  exceptional _ _ := False
  budget := by simp [density]
  cover := by
    intro d r _ p hp
    refine ⟨(),?_⟩
    cases p
    simpa [Pair.error,Pair.modify] using hp

theorem Admits.relax {S H : Subgroup G} {s t : Sizes G} {p : Pair G}
    (hp : Admits S H s x p) (h : ∀ y ∈ S, s.smooth y → t.smooth y)
    (hr : ∀ y ∈ S, s.rational y → t.rational y) : Admits S H t x p :=
  ⟨hp.left,hp.right,h _ hp.left hp.small,hr _ hp.right hp.rat,hp.inside⟩

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
