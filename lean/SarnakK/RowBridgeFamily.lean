module

public import SarnakK.RowBridgeBalancing
public import SarnakK.LawEntropyGeometry

/-!
# Nominal and actual products of generators, before the common unit correction
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

structure RowFamily (e : Coordinates K) {S : Type} [Fintype S] {I : S → Type}
    (p : (Σ s, I s) → Ideal (𝓞 K)) (z θ : ℝ) where
  centre : 𝓞 K
  nonzero : centre ≠ 0
  norm : (Ideal.absNorm (Ideal.span {centre}) : ℝ) = z
  entry : (∀ s, I s) → 𝓞 K
  ne : ∀ d, entry d ≠ 0
  generated : ∀ d, Ideal.span {entry d} = rowModulus p d
  nearby : ∀ d, MultiplierControl e (entry d) centre θ
  lower : ∀ d, z ≤ (Ideal.absNorm (rowModulus p d) : ℝ)
  upper : ∀ d, (Ideal.absNorm (rowModulus p d) : ℝ) ≤ θ * z

variable {S : Type} [Fintype S] {I : S → Type}
    {p : (Σ s, I s) → Ideal (𝓞 K)} {z θ : ℝ} (f : RowFamily e p z θ)

theorem RowFamily.corrected (u : (𝓞 K)ˣ) (d : ∀ s, I s) :
    Ideal.span {↑u * f.entry d} = rowModulus p d :=
  (Ideal.span_singleton_mul_left_unit u.isUnit _).trans (f.generated d)

theorem RowFamily.cumulative (u : (𝓞 K)ˣ) (a : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {a * (↑u * f.centre)}) : ℝ) =
      (Ideal.absNorm (Ideal.span {a}) : ℝ) * z := by
  rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_left_unit u.isUnit,
    map_mul,Nat.cast_mul,f.norm]

variable {G : RowGeometry e} {A B : EntropyWindow e R U}
    (s : BalancedWindow G A)

theorem RowFamily.balance (G : RowGeometry e) {a : 𝓞 K} (ha : a ≠ 0) :
    ∃ u : (𝓞 K)ˣ, BalancedTime e G.B (a * (↑u * f.centre)) := by
  obtain ⟨u,h⟩ := G.balance (a * f.centre) (mul_ne_zero ha f.nonzero)
  exact ⟨u,by rw [mul_left_comm]; exact h⟩

end SarnakK.OrdinaryLaw
