module

public import SarnakK.RealizeKPeriodicWave

/-!
# Simultaneous cyclic chart waves at logarithmic rank

The density and derivative correlations have a common denominator.
The horizontal rank only grows polynomially in the dyadic threshold
parameter, uniformly over all cyclic moduli.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}

def Waves (f : G → ℂ) (D : ℕ) (B : Finset G) (W : G → Wave G r) : Prop :=
  (D:ℝ)⁻¹ * Fintype.card G ≤ (B.card:ℝ) ∧
  ∀ h ∈ B, (D:ℝ)⁻¹ ≤ ‖𝔼 x, multiplicativeDiff f h x * (W h).value x‖

def WavesAt (z r D : ℕ) : Prop :=
  ∀ M : ℕ, ∀ [NeZero M], ∀ f : ZMod M → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    (z:ℝ)⁻¹ ≤ gowersPower 3 f → ∃ B, ∃ W : ZMod M → Wave (ZMod M) r, Waves f D B W

theorem waves_at {z D b : ℕ} (hz : 0 < z) (hb : 0 < b)
    (hc : Cost.signal z ≤ 2^b) (hd : Quasi.total b ≤ D) (hp : 2*z ≤ D) :
    WavesAt z (Quasi.rank b) D := by
  intro M _ f hf hu
  let B := Finset.univ.filter fun h =>
    (2*(z:ℝ))⁻¹ ≤ gowersPower 2 (multiplicativeDiff f h)
  have hd' : 0 < D := by omega
  have hB : (2*(z:ℝ))⁻¹ * Fintype.card (ZMod M) ≤ (B.card:ℝ) := by
    apply Step.card_large (fun h => Step.power_bound (diff_bound hf h) 2) (by positivity)
    rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]
    exact hu
  have hi (h : ZMod M) (hh : h ∈ B) :
      ∃ W : Wave (ZMod M) (Quasi.rank b), (D:ℝ)⁻¹ ≤
        ‖𝔼 x, multiplicativeDiff f h x * W.value x‖ := by
    have hs : (Cost.power z:ℝ)⁻¹ ≤ gowersPower 2 (multiplicativeDiff f h) := by
      apply le_trans _ (Finset.mem_filter.mp hh).2
      apply inv_anti₀ (by positivity)
      exact_mod_cast le_trans (by omega : 2*z ≤ 4*z)
        (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) (4*z))
    obtain ⟨T,C,Q,y,χ,hχ⟩ := Quasi.dyadic_cyclic hz hb hc (diff_bound hf h) hs
    exact chart_word C Q y χ ((Quasi.total_correlation le_rfl hd).trans hχ)
  let : Nonempty (Wave (ZMod M) (Quasi.rank b)) := ⟨⟨0,0,0,0⟩⟩
  choose! W hW using hi
  exact ⟨B,W,(mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by exact_mod_cast hp))
    (by positivity)).trans hB,hW⟩

theorem waves_dyadic :
    ∃ c, ∀ k : ℕ, ∃ r ≤ (k+2)^c, WavesAt (Step.shiftCost 2 (2^k)) r (budget c k) := by
  let g (k : ℕ) := (2+k)*16
  have hg : Cost.Small g := ((Cost.Small.const 2).add Cost.Small.param).mul (Cost.Small.const 16)
  obtain ⟨a,ha⟩ := Quasi.log_signal
  let b (k : ℕ) := (g k+2)^a
  have hb : Cost.Small b := (hg.add (Cost.Small.const 2)).pow a
  obtain ⟨i,hi⟩ := Quasi.rank_small.comp hb
  have hs : Cost.Single (fun k => 2*2^(g k)) :=
    (Cost.Small.const 2).single.mul (show Cost.Single _ from ⟨g,hg,fun _ => le_rfl⟩)
  obtain ⟨j,hj⟩ := ((Quasi.total_single.comp hb).add hs).envelope
  refine ⟨max i j,fun k => ⟨_,(hi k).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),?_⟩⟩
  have he : Step.shiftCost 2 (2^k) = 2^(g k) := by rw [show g k = _ from rfl,pow_mul,pow_add]; rfl
  rw [he]
  have h := (hj k).trans (show budget j k ≤ budget (max i j) k from
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  exact waves_at (by positivity) (by unfold b; positivity) (ha (g k))
    ((Nat.le_add_right ..).trans h) ((Nat.le_add_left ..).trans h)

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
