module

public import SarnakK.EdgeModelDrop
public import SarnakK.PhaseGraph

/-!
# Uniformity in the finitely many exponents needed at successive lifts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open SimLift MarkGraph OrdinaryLaw Filter Malcev
local notation "V" => mixedEmbedding.mixedSpace K


def AllTerminal {Z P : Finset (𝓞 K)} (E : Arcs Z P) (M₀ α γ : ℝ) (Q : ℕ)
    (X Y : ℝ) (D B w : ℕ) : Prop :=
  ∀ m d l : ℕ, dK+1 ≤ m → m ≤ w → d ≤ w → l ≤ w →
    Joint E (α*Y) M₀ (γ*Y) (2*primeError Q) (X^terminalPower K m B d) ∧
    TerminalReady E M₀ (α*Y) Q X D B m d l

def lastPower (K : Type) [Field K] [NumberField K] (B w : ℕ) :=
  ∑ m ∈ Finset.range (w+1), ∑ d ∈ Finset.range (w+1), terminalPower K m B d

theorem lastPower_ge (K : Type) [Field K] [NumberField K] {m d B w : ℕ}
    (hm : m ≤ w) (hd : d ≤ w) : terminalPower K m B d ≤ lastPower K B w := by
  unfold lastPower
  apply le_trans _ (Finset.single_le_sum (f:=fun i =>
    ∑ k ∈ Finset.range (w+1), terminalPower K i B k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show m < w+1 by omega)))
  exact Finset.single_le_sum (f:=fun k => terminalPower K m B k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (show d < w+1 by omega))

omit [NumberField K] in
theorem Joint.lower {Z P : Finset (𝓞 K)} {E : Arcs Z P} {Y C W e D D' : ℝ}
    (h : Joint E Y C W e D) (hd : D' ≤ D) : Joint E Y C W e D' := by
  obtain ⟨Ω,I,_,_,ν,T,hT⟩ := h
  exact ⟨Ω,I,inferInstance,inferInstance,ν,T,fun b hb h' => hT b hb (h'.trans hd)⟩

theorem eventually_up_to (n : ℕ) {p : ℕ → ℝ → Prop}
    (h : ∀ j, j ≤ n → ∀ᶠ X in atTop, p j X) :
    ∀ᶠ X in atTop, ∀ j, j ≤ n → p j X := by
  induction n with
  | zero =>
    filter_upwards [h 0 le_rfl] with X hx
    intro j hj
    have : j = 0 := by omega
    rwa [this]
  | succ n ih =>
    filter_upwards [ih (fun j hj => h _ (by omega)),h _ le_rfl] with X hx hX
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with he|hl
    · exact he.symm ▸ hX
    exact hx _ (by omega)

end SarnakK.PrimeTransfer.ArchPeriod
