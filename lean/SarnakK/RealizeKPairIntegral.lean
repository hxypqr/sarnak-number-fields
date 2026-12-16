module

public import SarnakK.RealizeKPairVertex
public import SarnakK.MixedKAmplify

/-!
# A uniform dilation making the projected right correction integral
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift MixedCentral MvPolynomial OrdinaryLaw Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D A q r a b d k Q N : ℕ}
    {h : NilSize M s D} {f : M.G → ℝ}
    {L : SkewLaw r} {π : M.G → (Fin r → ℝ) × ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

def compareDen (n r s q Q : ℕ) := fixedDen n (s*(s*s)) * (Q^s * rowDen r s q)

theorem compareDen_pos (n r s : ℕ) (hq : 0 < q) (hQ : 0 < Q) :
    0 < compareDen n r s q Q := Nat.mul_pos (fixedDen_pos _ _)
  (Nat.mul_pos (pow_pos hQ _) (rowDen_pos _ _ hq))

def denPower (s a b : ℕ) := 1 + (b*s + (1 + (1+a)))

theorem compareDen_le {n : ℕ} (h₁ : fixedDen n (s*(s*s)) ≤ D)
    (h₂ : fixedDen r s ≤ D) (h₃ : sampleDen s ≤ D)
    (hq : q ≤ D^a) (hQ : Q ≤ D^b) : compareDen n r s q Q ≤ D^denPower s a b := by
  unfold compareDen denPower rowDen
  rw [pow_add D 1,pow_one,pow_add D (b*s),pow_mul,pow_add D 1,pow_one,pow_add D 1,pow_one]
  exact Nat.mul_le_mul h₁ (Nat.mul_le_mul (Nat.pow_le_pow_left hQ _)
    (Nat.mul_le_mul h₂ (Nat.mul_le_mul h₃ hq)))

theorem poly_clear (e : Coordinates K) {f : V → ℝ} (hf : PolyFn d f)
    (hi : ∀ t, ∃ z : ℤ, (N:ℝ)*f (rawTime e t) = z) :
    IntFn d (fun x => ((fixedDen dK d * N:ℕ):ℝ) * f x) := by
  obtain ⟨P,hP,he⟩ := hf
  let U := C (N:ℝ) * P
  have hu : U.totalDegree ≤ d := (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hP)
  have hh (x : V) (hx : ∀ i, ∃ n : ℕ, n ≤ d ∧ x i = n) : ∃ z : ℤ, eval x U = z := by
    choose n _ hn using hx
    let t := e.symm (fun i => (n i:ℤ))
    have ht : x = rawTime e t := by funext i; simp [rawTime,t,hn]
    rw [ht]
    simpa only [U,map_mul,eval_C,he] using hi t
  obtain ⟨R,hR,hr⟩ := (integral_approx (Fin dK) d).choose_spec.2 _ hu hh
  refine ⟨R,hR,fun x => ?_⟩
  simpa only [U,map_mul,eval_C,Nat.cast_mul,mul_assoc,he,fixedDen,intEval] using hr x

theorem int_square {f : V → ℝ} (hf : IntFn d (fun t => (N:ℝ)*f t)) :
    IntFn (d+d) (fun t => (N:ℝ)^2 * f t) := by
  have hc := (IntFn.const d (N:ℤ)).mul hf
  simpa only [Int.cast_natCast,sq,mul_assoc] using hc

theorem LinearQuotient.integral (T : LinearQuotient h L q A π)
    {γ : 𝓞 K → M.G} (hr : RationalPath M.law.coord Q γ)
    {F : PathV} (hF : PolyPair (s*(s*s)) F) (he : ∀ t, F (rawTime e t) = π (γ t)) :
    IntegralPair (s*(s*s)) (amplify (compareDen dK p.dim s q Q) ∘ F) := by
  have step {g : M.G → ℝ} (hg : RowAt h q A g) (t : 𝓞 K) :
      ∃ z : ℤ, ((Q^s * rowDen p.dim s q:ℕ):ℝ) * g (γ t) = z := by
    obtain ⟨z,_,hz,_,_⟩ := hg.congr e T.qpos (hr (m := 1) (a := t) (b := t) rfl)
    exact ⟨z,hz⟩
  constructor
  · intro i
    exact poly_clear e (hF.1 i) (fun t => by rw [he]; exact step (T.first i) t)
  exact int_square (poly_clear e hF.2 (fun t => by rw [he]; exact step T.second t))

theorem integral_ratio (L : SkewLaw r) {F G : PathV}
    (hF : IntegralPair d (amplify N ∘ F)) (hG : IntegralPair d (amplify N ∘ G)) :
    IntegralPair d (amplify N ∘ (fun t => TwoStep.mul L.B (TwoStep.inverse (F t)) (G t))) := by
  have he (x : (Fin r → ℝ) × ℝ) :
      amplify N (TwoStep.inverse x) = TwoStep.inverse (amplify N x) := by
    simp [amplify,TwoStep.inverse]
  have neg {k : ℕ} {f : V → ℝ} (h : IntFn k f) : IntFn k (fun t => -f t) := by
    simpa only [Int.cast_zero,zero_sub] using (IntFn.const k 0).sub h
  simp only [Function.comp_def,amplify_mul L,he]
  have h₁ (i : Fin r) : IntFn d (fun t => (TwoStep.inverse (amplify N (F t))).1 i) :=
    neg (hF.1 i)
  exact ⟨fun i => (h₁ i).add (hG.1 i),((neg hF.2).add hG.2).add
    (IntFn.bilinear L (x := fun t => (TwoStep.inverse (amplify N (F t))).1)
      (y := fun t => (amplify N (G t)).1) h₁ hG.1)⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
