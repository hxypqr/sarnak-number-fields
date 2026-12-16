module

public import SarnakK.RealizeKPairDen
public import SarnakK.RaisingBridgeRealPath

/-!
# Integer polynomials representing the rational part of an edge
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev MvPolynomial NumberField Lifting OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D E r q : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem value_polynomial {I : Type} (w : HorizontalForm M s E)
    {g : Fin p.dim → MvPolynomial I ℝ} (hg : ∀ i, (g i).totalDegree ≤ r) :
    ∃ P : MvPolynomial I ℝ, P.totalDegree ≤ s*r ∧
      ∀ v, w.value (M.law.coord.symm (coords g v)) = eval v P := by
  refine ⟨bind₁ g w.realPoly,(Horizontal.substitution_degree g hg _).trans
    (Nat.mul_le_mul_right _ w.degree_real),?_⟩
  intro v
  rw [Horizontal.substitution_eval,HorizontalForm.value,Equiv.apply_symm_apply]
  rfl

theorem path_polynomial (h : NilSize M s D) (w : HorizontalForm M s E)
    {γ : 𝓞 K → M.G} (hg : γ ∈ M.law.paths e s) :
    ∃ P : MvPolynomial (Fin dK) ℝ, P.totalDegree ≤ s*(s*s) ∧
      ∀ t, w.value (γ t) = eval (rawTime e t) P := by
  have hp : LatticeTrajectory e (s*s) (M.law.coord ∘ γ) := by
    intro i
    exact (M.law.mem_paths.mp hg i).raise (Nat.mul_le_mul_left s (h.weight i))
  obtain ⟨g,hg',he⟩ := latticeTrajectory_iff.mp hp
  obtain ⟨P,hP,hP'⟩ := value_polynomial w hg'
  exact ⟨P,hP,fun t => by rw [← hP',← he,Function.comp_apply,Equiv.symm_apply_apply]⟩

theorem value_congr (w : HorizontalForm M s E) {m : ℕ} {x y : M.G}
    (h : Related M.law.coord m q x y) : Cong m (q^s) (w.value x) (w.value y) := by
  let P := MvPolynomial.map (Int.castRingHom ℚ) w.P
  have hh : Height 1 s P := by
    refine ⟨Finset.sup_le fun _ hm => (le_totalDegree (support_map_subset _ _ hm)).trans w.degree,?_⟩
    intro k _
    refine ⟨w.P.coeff k,?_⟩
    simp [P,coeff_map]
  have he (x : M.G) : w.value x = P.eval₂ (algebraMap ℚ ℝ) (M.law.coord x) := by
    unfold P HorizontalForm.value HorizontalForm.realPoly
    rw [eval_map,eval₂_map]
    rfl
  rw [he,he]
  simpa only [one_mul] using hh.eval h

theorem rational_character (h : NilSize M s D) (w : HorizontalForm M s E)
    {γ : 𝓞 K → M.G} (hg : γ ∈ M.law.paths e s) (hq : RationalPath M.law.coord q γ) :
    ∃ P : MvPolynomial (Fin dK) ℤ, P.totalDegree ≤ s*(s*s) ∧
      ∀ t, ((fixedDen dK (s*(s*s)) * q^s:ℕ):ℝ) * w.value (γ t) =
        eval₂Hom (Int.castRingHom ℝ) (rawTime e t) P := by
  obtain ⟨P,hP,he⟩ := path_polynomial h w hg
  let Q := C ((q^s:ℕ):ℝ) * P
  have hd : Q.totalDegree ≤ s*(s*s) :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hP)
  have hi (x : Fin dK → ℝ) (hx : ∀ i, ∃ n : ℕ, n ≤ s*(s*s) ∧ x i = n) :
      ∃ z : ℤ, eval x Q = z := by
    choose n _ hn using hx
    let t := e.symm (fun i => (n i:ℤ))
    have ht : x = rawTime e t := by
      funext i
      simp [rawTime,t,hn]
    have hc := value_congr w (hq (m := 1) (a := t) (b := t) rfl)
    obtain ⟨z,_,hz,_,_⟩ := hc
    exact ⟨z,by unfold Q; rw [ht,map_mul,eval_C,← he]; exact hz⟩
  obtain ⟨R,hR,hR'⟩ := (integral_approx (Fin dK) _).choose_spec.2 Q hd hi
  refine ⟨R,hR,fun t => ?_⟩
  rw [← hR',Nat.cast_mul,mul_assoc,he]
  simp only [fixedDen,Q,map_mul,eval_C]

end SarnakK.PrimeTransfer.MarkWave.NilPair
