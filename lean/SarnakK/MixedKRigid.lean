module

public import SarnakK.MixedKRaw
public import SarnakK.MixedKCover

/-!
# Rigidity of the horizontal right factor

The displacement can have a very large image under the common
horizontal linear map. Subtracting an integer near this image puts
the edge polynomial in a uniformly bounded range on a translated grid.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MarkGraph TwoStep Flatten

variable {e : Coordinates K} {r b s : ℕ} {Z P S : Finset (𝓞 K)} {G : Arcs Z P}
  {A : Stage e r} {B H D T : ℝ}
  {Q : 𝓞 K → (Fin (Module.finrank ℚ K) → ℝ) → Fin r → ℝ}
  {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

theorem intFn_constant {q : 𝓞 K} (hq : q ≠ 0)
    {f : (J → ℝ) → ℝ} (hf : IntFn s f)
    {a : ℝ} {x : J → ℝ} (hr : ‖timeMul e q‖*gridWidth s (B+1) ≤ H)
    (h : ∀ t, ‖timeMul e q t-x‖ ≤ H → |f t-a| ≤ B) :
    ∃ n : ℤ, ∀ t, f t = (n:ℝ) := by
  obtain ⟨P,hp,he⟩ := hf
  let Q := P - MvPolynomial.C ⌊a⌋
  have hd : Q.totalDegree ≤ s := (MvPolynomial.totalDegree_sub_C_le ..).trans hp
  have hf' (t : J → ℝ) : intEval Q t = f t - (⌊a⌋:ℝ) := by
    unfold Q
    rw [he,intEval,map_sub,MvPolynomial.eval₂Hom_C]
    rfl
  have hb (t : J → ℝ) (ht : ‖timeMul e q t-x‖ ≤ H) : |intEval Q t| ≤ B+1 := by
    rw [hf',show f t - (⌊a⌋:ℝ) = (f t-a) + (a-(⌊a⌋:ℝ)) by ring]
    refine (abs_add_le ..).trans (add_le_add (h t ht) ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one a]
  obtain ⟨c,hc⟩ := window_constant e hq hd x hr hb
  refine ⟨c+⌊a⌋,fun t => ?_⟩
  have h' := hf' t
  rw [hc,intEval,MvPolynomial.eval₂Hom_C] at h'
  rw [Int.cast_add]
  exact (sub_eq_iff_eq_add.mp h'.symm)

theorem horizontal_error {L : SkewLaw r} {V₀ : Fin r → J → ℝ}
    {g h E R : (Fin r → ℝ) × ℝ} {u δ : J → ℝ}
    (hcmp : g = mul L.B (mul L.B E h) R)
    (hg : ‖g.1 - action V₀ u‖ ≤ D) (hh : ‖h.1 - action V₀ (-δ+u)‖ ≤ D)
    (he : ‖E.1‖ ≤ B) :
    ‖R.1 - action V₀ δ‖ ≤ 2*D+B := by
  have heq : R.1 - action V₀ δ =
      (g.1 - action V₀ u) - (h.1 - action V₀ (-δ+u)) - E.1 := by
    rw [hcmp,map_add,map_neg]
    change _ = (E.1+h.1+R.1 - _) - _ - _
    abel
  rw [heq,two_mul]
  exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add hg hh)) he)

set_option maxHeartbeats 1800000 in
theorem horizontal_constant (e : Coordinates K) (P : BallSupply K)
    {L R X C θ : ℝ} {u N h : ℕ} {E G : Arcs Z (P.T (2^u))}
    {F : ↥Z → 𝓞 K → ℂ}
    (hL : 0 < L) (hX : 0 < X) (hR : 0 < R) (hh : 0 < h)
    (rich : Rich Z (P.T (2^u)) E F h (2^u) N L X R C θ)
    (hG : G ⊆ E) (hT : 16*L*R ≤ X/h) (hU : chartCover e L ≤ X/h)
    {A : Stage e r} {V₀ : Fin r → J → ℝ}
    (hh' : A.h = (h:ℝ))
    (hrow : RowChart A V₀ S (X/h) (16*L*R+chartCover e L) D)
    {a : (↥Z × ↥(P.T (2^u))) × (↥Z × ↥(P.T (2^u)))}
    (ha : a ∈ G) (hx : a.1.1.val ∈ S) (hy : a.2.1.val ∈ S)
    (hr : ‖timeMul e a.1.2.val‖ * gridWidth s (2*D+B+1) ≤ h)
    {E₀ R₀ : (J → ℝ) → (Fin r → ℝ) × ℝ}
    (hcmp : Compares A.law.B
      (A.g a.1.1.val ∘ timeMul e a.1.2.val) (A.g a.2.1.val ∘ timeMul e a.2.2.val) E₀ R₀)
    (hE : Small (A.window a.1.1.val a.1.2.val) B E₀) (hR₀ : IntegralPair s R₀) :
    ∃ c : Fin r → ℤ, ∀ t, (R₀ t).1 = ColourMatrix.column c := by
  have hq : a.1.2.val ≠ 0 := fun hz => (P.bounds _ _ a.1.2.property).1.ne_zero (by simp [hz])
  have hh₀ : 0 < (h:ℝ) := by exact_mod_cast hh
  obtain ⟨hδ,he⟩ := rich_translation e hL hX hR hh rich hT (hG ha)
  let δ := logDisplacement (X/h) a
  have hb (t : J → ℝ) (ht : ‖timeMul e a.1.2.val t-rawTime e a.1.1.val‖ ≤ h) :
      ‖(R₀ t).1-action V₀ δ‖ ≤ 2*D+B := by
    obtain ⟨v,hv,hv'⟩ := chart_cover e hL hX hh₀ (rich.centre a.1.1.property) hU ht
    have hv'' : chartTime e a.2.1.val (X/h) (-δ+v) = timeMul e a.2.2.val t := by
      apply timeMul_injective e hq
      rw [← he v,hv',← timeMul_mul,← timeMul_mul,mul_comm]
    have hv₁ := hrow _ hx v (hv.trans (le_add_of_nonneg_left (by positivity)))
    have hv₂ := hrow _ hy (-δ+v) ((norm_add_le _ _).trans
      (add_le_add (by rw [norm_neg]; exact hδ) hv))
    rw [hv'] at hv₁
    rw [hv''] at hv₂
    exact horizontal_error (L:=A.law) (hcmp t) hv₁ hv₂
      (hE t (by unfold Stage.window; rw [hh']; exact ht)).1
  have hc (i : Fin r) : ∃ n : ℤ, ∀ t, (R₀ t).1 i = (n:ℝ) := by
    refine intFn_constant (e:=e) hq (hR₀.1 i) (a:=action V₀ δ i)
      (x:=rawTime e a.1.1.val) hr ?_
    intro t ht
    have h := (norm_le_pi_norm _ i).trans (hb t ht)
    rwa [Pi.sub_apply,Real.norm_eq_abs] at h
  choose c hc' using hc
  exact ⟨c,fun t => funext fun i => hc' i t⟩

end SarnakK.PrimeTransfer.ArchPeriod
