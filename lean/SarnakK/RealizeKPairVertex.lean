module

public import SarnakK.RealizeKPairRowForm
public import SarnakK.RowSignPolyPair

/-!
# Polynomial vertex maps in the two-step quotient
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift KernelGrowth MvPolynomial OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D A q r a b k : ℕ}
    {h : NilSize M s D} {f : M.G → ℝ}
    {L : SkewLaw r} {π : M.G → (Fin r → ℝ) × ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

theorem RowAt.compose (e : Coordinates K) (hf : RowAt h q A f) (hq : 0 < q)
    {g : Fin p.dim → MvPolynomial J ℝ} (hg : ∀ i, (g i).totalDegree ≤ k) :
    PolyFn (s*k) (fun t => f (M.law.coord.symm (coords g t))) := by
  obtain ⟨P,hP,he⟩ := hf.polynomial e hq
  refine ⟨bind₁ g P,(Horizontal.substitution_degree g hg _).trans
    (Nat.mul_le_mul_right _ hP),?_⟩
  intro v
  simp only [Horizontal.substitution_eval,he,Equiv.apply_symm_apply]
  rfl

def vertex (M : Realization p) (π : M.G → (Fin r → ℝ) × ℝ)
    (g : Fin p.dim → MvPolynomial J ℝ) (t : V) := π (M.law.coord.symm (coords g t))

theorem LinearQuotient.vertex (e : Coordinates K) (Q : LinearQuotient h L q A π)
    {g : Fin p.dim → MvPolynomial J ℝ} (hg : ∀ i, (g i).totalDegree ≤ k) :
    PolyPair (s*k) (NilPair.vertex M π g) :=
  ⟨fun i => (Q.first i).compose e Q.qpos hg,Q.second.compose e Q.qpos hg⟩

theorem LinearQuotient.extend (Q : LinearQuotient h L q A π)
    {ε : 𝓞 K → M.G} (hε : ε ∈ M.law.paths e s) :
    ∃ F : PathV, PolyPair (s*(s*s)) F ∧ ∀ t, F (rawTime e t) = π (ε t) := by
  have hp : LatticeTrajectory e (s*s) (M.law.coord ∘ ε) := fun i =>
    (M.law.mem_paths.mp hε i).raise (Nat.mul_le_mul_left s (h.weight i))
  obtain ⟨g,hg,he⟩ := latticeTrajectory_iff.mp hp
  refine ⟨_,Q.vertex e hg,fun t => ?_⟩
  rw [NilPair.vertex,← he,Function.comp_apply,Equiv.symm_apply_apply]

theorem poly_neg {f : V → ℝ} (hf : PolyFn a f) : PolyFn a (fun t => -f t) := by
  simpa only [zero_sub] using (PolyFn.const a 0).sub hf

theorem pair_inv {F : PathV} (hF : PolyPair a F) :
    PolyPair a (fun t => TwoStep.inverse (F t)) :=
  ⟨fun i => poly_neg (hF.1 i),poly_neg hF.2⟩

theorem pair_mul (L : SkewLaw r) {F G : PathV} (hF : PolyPair a F) (hG : PolyPair b G) :
    PolyPair (a+b) (fun t => TwoStep.mul L.B (F t) (G t)) := by
  refine ⟨fun i => ((hF.1 i).mono (Nat.le_add_right a b)).add
      ((hG.1 i).mono (Nat.le_add_left b a)),?_⟩
  exact ((hF.2.mono (Nat.le_add_right a b)).add (hG.2.mono (Nat.le_add_left b a))).add
    (PolyFn.bilinear L.B (x := fun t => (F t).1) (y := fun t => (G t).1) hF.1 hG.1)

end SarnakK.PrimeTransfer.MarkWave.NilPair
