module

public import SarnakK.DetectKResonantStage

/-! # Horizontal inverse estimates force a quantitative rank drop -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


def Drop (e : Coordinates K) (s r D : ℕ) :=
  ∀ B L : ℕ, 11 ≤ B → B^D ≤ L →
    ∀ {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M), X.ExactGrid →
      Control A B → Fintype.card X.I ≤ r →
    ∀ g ψ m, CentralSignal A L g ψ m →
    ∀ T : Stage A L B g, (∀ t, A.Z.z t ∈ T.U.H) →
    ∃ T' : Stage A L (B^D) g, T'.U.rank < T.U.rank

def directionCost (E r : ℕ) := (r+5)^r+E

theorem direction_tower (E : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => directionCost E (u n)) :=
  ((hu.add (TowerBound.const 5)).variable_pow hu).add (TowerBound.const _)

set_option maxHeartbeats 800000 in
theorem Estimate.drop (h : Estimate e s) :
    ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
      (∀ r, 0 < D r) ∧ ∀ r, Drop e s r (D r) := by
  obtain ⟨D,hD,hd,h⟩ := h.resonant
  obtain ⟨E,hE,hS⟩ := Weyl.progression_uniform e s
  have hc (r : ℕ) : 0 < combineCost s r := by unfold combineCost; positivity
  have hv (r : ℕ) : 0 < directionCost E r := Nat.add_pos_right _ hE
  let R (r) := D r*directionCost E r*combineCost s r
  refine ⟨R,fun _ hu => ((hD _ hu).mul (direction_tower E hu)).mul (combine_tower hu),
    fun r => Nat.mul_pos (Nat.mul_pos (hd r) (hv r)) (hc r),?_⟩
  intro r B L hb hl X M A hg hA hr g ψ m hs T ht
  have hp := hA.pos
  let P := B^D r
  let Q := P^directionCost E r
  have h₁ : B ≤ P := Nat.le_self_pow (hd r).ne' _
  have h₂ : P ≤ Q := Nat.le_self_pow (hv r).ne' _
  have he : B^R r = Q^combineCost s r := by unfold R Q P; rw [pow_mul,pow_mul]
  rw [he] at hl ⊢
  have h₃ : Q ≤ L := (Nat.le_self_pow (hc r).ne' _).trans hl
  obtain ⟨k,hk,hu,hh⟩ := h r B L hb (h₂.trans h₃) A hg hA hr g ψ m hs T ht
  obtain ⟨d,_,hd',⟨W⟩,hw⟩ := hu.direction (T.short.mono h₁) hr (hA.two.trans h₁)
    T.main T.member
  have hP := hp.trans_le h₁
  have h₄ : P^E ≤ Q := Nat.pow_le_pow_right hP (Nat.le_add_left _ _)
  have h₅ : P^((r+5)^r) ≤ Q := Nat.pow_le_pow_right hP (Nat.le_add_right _ _)
  have h₆ := h₁.trans h₂
  have hW : Direction T.U k d Q := ⟨W.a,fun i => (W.bounded i).trans h₅,W.member,W.weight,W.active⟩
  have hu' := hS P L (hA.two.trans h₁) (h₄.trans h₃) d hd' _ hw hh
  exact (T.enlarge h₆).drop (hA.mono h₆) hr ((hp.trans_le h₆).trans_le h₃)
    hu (fun i => (hk i).trans h₂) hW hw (hu'.mono h₄)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
