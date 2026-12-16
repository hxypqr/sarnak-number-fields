module

public import SarnakK.RealizeKQuasiCompose
public import SarnakK.RealizeKQuasiWord

/-!
# Order-three inverse theorem at logarithmic rank

For each dyadic threshold the same rank works simultaneously for all
lengths and all input functions. It is polynomial in the logarithm of
the reciprocal threshold. The reciprocal correlation is at most
exponential in that polynomial.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
namespace Derivative.Quasi
open scoped Classical BigOperators ComplexConjugate

def WordsAt (z r D : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : ℤ → ℝ, (∀ n ∈ positiveInterval N, |f n| ≤ 1) →
    (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) 3 f →
    ∃ w : ℤ → ℂ, QuadraticWord r w ∧
      (D:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ)*w n‖

theorem words_at {z b D : ℕ} (hz : 0 < z) (hb : 0 < b)
    (hc : Cost.signal z ≤ 2^b) (hd : total b ≤ D) : WordsAt z (rank b) D := by
  intro N hN f hf hu
  let : NeZero N := ⟨hN.ne'⟩
  have ht := cyclic_lower (k := 2) hz hu
  change ((4*z:ℝ)⁻¹)^8 ≤ _ at ht
  rw [Cost.power_inv] at ht
  obtain ⟨T,C,Q,y,χ,hχ⟩ := dyadic_cyclic hz hb hc (cyclic_bound hf) ht
  exact word_of_chart C Q y χ ((total_correlation le_rfl hd).trans hχ)

theorem dyadic_words {g : ℕ → ℕ} (hg : Cost.Small g) :
    ∃ c, ∀ k : ℕ, ∃ r, 4+100*(r+1)^2 ≤ (k+2)^c ∧ WordsAt (2^g k) r (budget c k) := by
  obtain ⟨a,ha⟩ := log_signal
  obtain ⟨c,hc⟩ := dyadic_bounds _ ((hg.add (Cost.Small.const 2)).pow a)
  exact ⟨c,fun k => ⟨_,(hc k).1,words_at (by positivity) (by positivity)
    (ha (g k)) (hc k).2⟩⟩

end Derivative.Quasi

open scoped Classical BigOperators ComplexConjugate
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative

theorem filtered_three_dyadic :
    ∃ c, ∀ k : ℕ, ∃ d ≤ (k+2)^c,
      ∀ N : ℕ, 0 < N → ∀ f : ℤ → ℝ, (∀ n ∈ positiveInterval N, |f n| ≤ 1) →
      ((2:ℝ)^k)⁻¹/2 ≤ boxUniformity (positiveInterval N) 3 f →
      ∃ T : Table d 2 (budget c k), ∃ F : T.G → ℂ, T.BoundedTest F ∧
        ∃ g : ℤ → T.G, T.Adapted g ∧
          (budget c k:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ)*F (g n)‖ := by
  obtain ⟨c,hc⟩ := Quasi.dyadic_words Cost.Small.param
  refine ⟨c,fun k => ?_⟩
  obtain ⟨r,hr,h⟩ := hc k
  have he : r+r+1 ≤ 4+100*(r+1)^2 := by nlinarith
  refine ⟨r+r+1,he.trans hr,?_⟩
  intro N hN f hf hu
  obtain ⟨w,hw,hh⟩ := h N hN f hf (by simpa using hu)
  obtain ⟨T,F,hF,g,hg,he'⟩ := hw.filtered (hr.trans (Nat.lt_two_pow_self.le))
  refine ⟨T,F,hF,g,hg,?_⟩
  simpa only [he'] using hh

end SarnakK.Hecke.CoordinateInverse
