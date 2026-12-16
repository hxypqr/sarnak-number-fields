module

public import SarnakK.RowSignSupports
public import SarnakK.MarkWaveRepresentatives
public import SarnakK.CubeCount

/-!
# A uniform inner lattice box on every principal residue slice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField Hecke PrimeTransfer OrdinaryLaw

theorem cubesIn_translate_lower {A : Type} [AddCommGroup A] {B D : Finset A}
    (s : ℕ) (u : A) (h : ∀ x ∈ B, u+x ∈ D) :
    (cubesIn B s).card ≤ (cubesIn D s).card := by
  let g (x : ↥B) : ↥D := ⟨u+x.val,h _ x.property⟩
  have hg : Function.Injective g := fun _ _ he => Subtype.ext
    (add_left_cancel (show u+_ = u+_ from congrArg Subtype.val he))
  let t (z : B × (Fin s → B)) : D × (Fin s → D) := (g z.1,fun i => g (z.2 i))
  have ht : Function.Injective t := by
    intro z w he
    exact Prod.ext (hg (congrArg Prod.fst he))
      (funext fun i => hg (congrFun (congrArg Prod.snd he) i))
  refine Finset.card_le_card_of_injOn t ?_ ht.injOn
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun ω => ?_⟩
  have he : cubeVertex D s (t z) ω = u + cubeVertex B s z ω := by
    simp only [cubeVertex,t,g,add_sub_add_left_eq_sub,add_assoc]
  rw [he]
  exact h _ ((Finset.mem_filter.mp hz).2 ω)

variable {K : Type} [Field K] [NumberField K] {p : 𝓞 K} {N : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem slice_inner_box (e : Coordinates K) (hp : p ≠ 0) (r : LatticeClass p)
    (hN : 0 < N) {M : ℝ} (hM : ‖timeMul e p‖ ≤ M) {L : ℕ}
    (hL : 4*M*((L:ℝ)+1) ≤ N) :
    ∃ u, ∀ x ∈ cube e L, u+x ∈ sliceSupport (cube e N) p r := by
  let c := e.symm (fun _ => ((N/2 : ℕ) : ℤ))
  let z := c - sliceOrigin (cube e N) p r
  obtain ⟨S⟩ := short_section e hp rfl
  obtain ⟨u,hu⟩ := S.divide z
  obtain ⟨v,hv,hv'⟩ := S.small (Ideal.Quotient.mk _ z)
  refine ⟨u,fun x hx => ?_⟩
  rw [mem_sliceSupport _ _ _ hp,mem_cube_coords]
  have he : slicePoint (cube e N) p r (u+x) - c =
      p*x - S.rep (Ideal.Quotient.mk _ z) := by
    unfold z at *
    rw [slicePoint,mul_add]
    linear_combination (norm := abel) -hu
  have hz : ‖rawTime e (slicePoint (cube e N) p r (u+x) - c)‖ ≤ (N:ℝ)/4 := by
    rw [he,map_sub,← hv',← timeMul_raw,← map_sub]
    have hn := (norm_sub_le (rawTime e x) v).trans (add_le_add (cube_raw e hx) hv)
    refine ((timeMul e p).le_opNorm _).trans ((mul_le_mul hM hn (norm_nonneg _)
      ((norm_nonneg _).trans hM)).trans ?_)
    linarith only [hL]
  intro i
  have hi := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (N:ℝ)/4)).mp hz i
  change ‖(e (slicePoint (cube e N) p r (u+x) - c) i : ℝ)‖ ≤ (N:ℝ)/4 at hi
  rw [map_sub,Pi.sub_apply,show e c = _ from e.apply_symm_apply _,Real.norm_eq_abs] at hi
  have hi' : (4:ℤ) * |e (slicePoint (cube e N) p r (u+x)) i - (↑(N/2:ℕ):ℤ)| ≤ (N:ℤ) := by
    rw [le_div_iff₀' (by norm_num)] at hi
    exact_mod_cast hi
  have ha := le_abs_self (e (slicePoint (cube e N) p r (u+x)) i - (↑(N/2:ℕ):ℤ))
  have hb := neg_le_abs (e (slicePoint (cube e N) p r (u+x)) i - (↑(N/2:ℕ):ℤ))
  omega

/-- All classes, including those chosen after the prime, have enough cubes.
There is no comparison between N and the absolute norm of the prime. -/
theorem slice_cube_lower (e : Coordinates K) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : BallSupply K) (P N : ℕ), C*P ≤ N →
      ∀ p ∈ A.T P, ∀ r : LatticeClass p,
        ((N:ℝ)/(C*P))^(dK*(s+1)) ≤
          ((cubesIn (sliceSupport (cube e N) p r) s).card : ℝ) := by
  obtain ⟨c,hc,h⟩ := MarkWave.multiplier_bound e
  refine ⟨16*c*((s:ℝ)+1),by positivity,?_⟩
  intro A P N hN p hp r
  have hP := ((A.full P p).mp hp).1
  have hp' : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (A.bounds P p hp).1.ne_zero
  have hs : 8*(c*P) ≤ (N:ℝ) := by
    refine le_trans ?_ hN
    nlinarith only [show 0 ≤ c*(P:ℝ) by positivity,show 0 ≤ c*s*P by positivity]
  have hN' : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hs)
  let L := ⌊(N:ℝ)/(8*(c*P))⌋₊
  have hL : 0 < L := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hs)
  have hf : (L:ℝ) ≤ (N:ℝ)/(8*(c*P)) := Nat.floor_le (by positivity)
  have hL' : 4*(c*P)*((L:ℝ)+1) ≤ N := by
    rw [le_div_iff₀ (by positivity)] at hf
    linarith only [hf,hs]
  obtain ⟨u,hu⟩ := slice_inner_box e hp' r hN' (h A P p hp) hL'
  have hd : (N:ℝ)/(16*c*((s:ℝ)+1)*P) ≤ L / ((s:ℝ)+1) := by
    have hw : (N:ℝ)/(8*(c*P)) ≤ (L:ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
    calc
      _ = ((N:ℝ)/(8*(c*P))/2)/((s:ℝ)+1) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hw,h₁]) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hd _).trans ?_
  rw [div_pow,div_le_iff₀' (by positivity)]
  exact_mod_cast (cubesIn_scale_le e s L hL).trans
    (Nat.mul_le_mul_left _ (cubesIn_translate_lower s u hu))

end SarnakK
