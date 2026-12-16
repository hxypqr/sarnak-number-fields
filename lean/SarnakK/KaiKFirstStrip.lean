module

public import SarnakK.MixedKKaiStrip

/-!
# Type I sums in the same lattice coordinates as the Gram sums

The common ideal variable is eliminated, with its lower norm cutoff
converted to an exact integer quotient. The formula is valid for all
ideals at once, including nonprincipal ideals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

variable {I T : Ideal (𝓞 K)} {a : 𝓞 K} {L : ℝ}

theorem first_strip (e : Coordinates K) (N : ℕ) (W : R → ℂ) (j : ℕ)
    (ha : Balanced L I T a)
    {U : Finset R} (hc : ∀ x ∈ centredBox e N, ∀ u : R, a*u = (T.absNorm:R)*x → u ∈ U) :
    firstRow e N W j I =
      ∑ u ∈ gramStrip e N a a T (j/I.absNorm) U, W (quot T.absNorm (a*u)) := by
  symm
  have hi := norm_pos ha.ne_zero
  refine Finset.sum_bij (fun u _ => quot T.absNorm (a*u)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    obtain ⟨_,h,hx,_⟩ := Finset.mem_filter.mp hu
    obtain ⟨D,hd,hj⟩ := h.exists_factor
    obtain ⟨_,hn,he⟩ := ha.reconstruct h.nonzero hd
    refine Finset.mem_filter.mpr ⟨hx,hn,⟨D,he.symm⟩,?_⟩
    rw [← he,map_mul,mul_comm]
    exact (Nat.div_lt_iff_lt_mul hi).mp hj
  · intro u hu v hv he
    have h₁ := admissible.reconstruct ha (Finset.mem_filter.mp hu).2.1
    have h₂ := admissible.reconstruct ha (Finset.mem_filter.mp hv).2.1
    exact mul_left_cancel₀ ha.nz (h₁.symm.trans
      ((congrArg (fun x => (T.absNorm:R)*x) he).trans h₂))
  intro x hx
  obtain ⟨hx,hn,⟨D,hd⟩,hj⟩ := Finset.mem_filter.mp hx
  obtain ⟨u,hu,he,hq⟩ := ha.parameter hn hd.symm
  rw [hd,map_mul,mul_comm] at hj
  have hf := quot_eq ha.pos hq
  refine ⟨u,Finset.mem_filter.mpr ⟨hc x hx u hq,he.admissible ha.pos
    ((Nat.div_lt_iff_lt_mul hi).mpr hj),?_,?_⟩,hf⟩ <;> rwa [hf]

theorem first_expansion (e : Coordinates K) {L : ℝ} (hl : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N →
      ∀ {I T : IdlK} {a : R}, Balanced L I T a → ∀ j (W : R → ℂ),
        firstRow e N W j I =
          ∑ u ∈ gramStrip e N a a T (j/I.absNorm) (centredBox e (C*N/idealRadius I)),
            W (quot T.absNorm (a*u)) := by
  obtain ⟨C,hc,h⟩ := balanced_arch e hl
  exact ⟨C,hc,fun N hN {_ _ _} ha j W =>
    first_strip e N W j ha fun _ hx _ hu => (h N hN ha hx hu).1⟩

end SarnakK.PrimeClasses.Kai.Vaughan
