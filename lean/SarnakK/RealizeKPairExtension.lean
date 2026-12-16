module

public import SarnakK.RealizeKPairGrowth
public import SarnakK.RealizeKPairFixed
public import SarnakK.KaiKBoxComparison

/-!
# Extending the graph identity to all real cube parameters
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting MvPolynomial MarkGraph
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s d D q r a b u l : ℕ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

theorem param_raw (e : Coordinates K) (x m t : 𝓞 K) (d : ℕ) :
    timeMul e x (cubeParameter e m d (rawTime e t)) =
      rawTime e (site (cubeOrigin e x m d) (x*d) t) := by
  have he : cubeParameter e m d (rawTime e t) = rawTime e ((m-d*firstPoint e) + d*t) := by
    rw [cubeParameter,map_add,← nsmul_eq_mul d t,map_nsmul,Nat.cast_smul_eq_nsmul]
  rw [he,timeMul_raw,Lifting.site,cubeOrigin,mul_add,mul_assoc x]

theorem poly_param (e : Coordinates K) (x m : 𝓞 K) (d : ℕ) {f : V → ℝ} (hf : PolyFn a f) :
    PolyFn a (fun t => f (timeMul e x (cubeParameter e m d t))) := by
  obtain ⟨P,hP,he⟩ := hf
  let z := rawTime e (m - d*firstPoint e)
  let g (i : J) : MvPolynomial J ℝ := C (z i) + C (d:ℝ) * X i
  have hg (i) : (g i).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add,totalDegree_X])
  refine ⟨bind₁ g (timePull e x P),?_,?_⟩
  · refine (Horizontal.substitution_degree g hg _).trans ?_
    rw [mul_one]
    exact (timePull_degree _ _ _).trans hP
  intro t
  have ht : (fun i => eval t (g i)) = cubeParameter e m d t := by
    funext i
    simp [g,cubeParameter,z]
  simp only [Horizontal.substitution_eval,ht,timePull_eval,he]

theorem pair_param (e : Coordinates K) (x m : 𝓞 K) (d : ℕ) {F : PathV} (hF : PolyPair a F) :
    PolyPair a (fun t => F (timeMul e x (cubeParameter e m d t))) :=
  ⟨fun i => poly_param e x m d (hF.1 i),poly_param e x m d hF.2⟩

theorem pair_ext (e : Coordinates K) {F G : PathV} (hf : PolyPair a F) (hg : PolyPair b G)
    (he : ∀ t, F (rawTime e t) = G (rawTime e t)) (x : V) : F x = G x := by
  apply Prod.ext
  · funext i
    exact poly_ext e (hf.1 i) (hg.1 i) (fun t => congrArg (fun z => z.1 i) (he t)) x
  exact poly_ext e hf.2 hg.2 (fun t => congrArg Prod.snd (he t)) x

theorem compare_ext (e : Coordinates K) (S : SkewLaw r) {F G E R : PathV}
    (hf : PolyPair a F) (hg : PolyPair b G) (hE : PolyPair u E) (hR : PolyPair l R)
    (he : ∀ t, F (rawTime e t) = TwoStep.mul S.B
      (TwoStep.mul S.B (E (rawTime e t)) (G (rawTime e t))) (R (rawTime e t))) :
    TwoStep.Compares S.B F G E R :=
  pair_ext e hf (pair_mul S (pair_mul S hE hg) hR) he

end SarnakK.PrimeTransfer.MarkWave.NilPair
