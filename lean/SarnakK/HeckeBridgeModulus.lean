module

public import SarnakK.HeckeBridgeReduction

/-!
# Uniform parameter estimates for polynomial signals

The polynomial modulus in the size of an orbit and the degree bounds
for the integer terms together give a polynomial modulus in the side of
a lattice cube. This applies after arbitrary coefficient reduction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField Filter PrimeTransfer Metric
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {r : ℕ}

namespace Terms

variable (P : Terms e)

def radius (h : ℕ) : ℝ := ((Fintype.card P.index:ℝ) + 1) * (h:ℝ)^P.degree

theorem one_le_radius {h : ℕ} (hh : 1 ≤ h) : 1 ≤ P.radius h := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
    (one_le_pow₀ hh')

theorem norm_eval (a : P.index → ℝ) {h : ℕ} (hh : 1 ≤ h)
    {x : 𝓞 K} (hx : x ∈ cube e h) : ‖P.eval a x‖ ≤ P.radius h * ‖a‖ := by
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : P.index) :
      ‖a i * (P.value i x:ℝ)‖ ≤ ‖a‖ * (h:ℝ)^P.degree := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm a i) (P.growth h hh i x hx)
      (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,radius]
  calc
    _ = (Fintype.card P.index:ℝ) * (h:ℝ)^P.degree * ‖a‖ := by ring
    _ ≤ _ := by gcongr; linarith

theorem norm_vector (a : Fin r → P.index → ℝ) {h : ℕ} (hh : 1 ≤ h)
    {x : 𝓞 K} (hx : x ∈ cube e h) : ‖P.vector a x‖ ≤ P.radius h * ‖a‖ := by
  have hp := zero_le_one.trans (P.one_le_radius hh)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (P.norm_eval (a i) hh hx).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) hp)

theorem vector_sub (a b : Fin r → P.index → ℝ) (x : 𝓞 K) :
    P.vector a x - P.vector b x = P.vector (a-b) x := by
  funext i
  simp only [Pi.sub_apply,vector,eval,sub_mul,Finset.sum_sub_distrib]

end Terms

namespace Chart

variable (A : Chart r) (P : Terms e)

theorem vector_modulus {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ l : ℕ, ∀ {F}, A.Observable L F →
    ∀ (h : ℕ), 1 ≤ h → ∀ (a b : Fin r → P.index → ℝ), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ∀ x ∈ cube e h,
        ‖F (P.vector a x)-F (P.vector b x)‖ ≤ C*(h:ℝ)^l * dist a b := by
  obtain ⟨C,hC,d,hd⟩ := A.observable_modulus hL
  refine ⟨C*((Fintype.card P.index:ℝ)+1)^(d+1),by positivity,P.degree*(d+1),?_⟩
  intro F hF h hh a b ha hb x hx
  have hR := P.one_le_radius hh
  have hp := zero_le_one.trans hR
  have h₁ := (P.norm_vector a hh hx).trans (mul_le_of_le_one_right hp ha)
  have h₂ := (P.norm_vector b hh hx).trans (mul_le_of_le_one_right hp hb)
  refine (hd hF hR _ _ h₁ h₂).trans ?_
  rw [P.vector_sub,dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (P.norm_vector (a-b) hh hx) (by positivity)).trans_eq ?_
  rw [Terms.radius,pow_mul,mul_pow,pow_succ,pow_succ]
  ring

theorem codes {L : ℝ} (hL : 0 ≤ L) {F : Space r → ℂ} (hF : A.Observable L F)
    {S : Set (𝓞 K → ℂ)} (hs : ∀ f ∈ S, ∃ x : 𝓞 K → Space r,
      InTerms P x ∧ f = F ∘ x) :
    ∃ k, CubeCodes e S k := by
  obtain ⟨Q,hQ⟩ := A.reduce_terms P
  obtain ⟨C,hC,l,hl⟩ := A.vector_modulus Q hL
  have hrep (u : AdmissibleTests S) :
      ∃ a : Fin r → Q.index → ℝ, ‖a‖ ≤ 1 ∧ ∀ v, u.val v = F (Q.vector a v) := by
    obtain ⟨x,hx,he⟩ := hs u.val u.property.1
    obtain ⟨a,ha,h⟩ := hQ x hx
    exact ⟨a,ha,fun v => (congrFun he v).trans (h hF v).symm⟩
  choose a ha he using hrep
  refine ⟨_,CubeCodes.of_compact (isCompact_closedBall (0 : Fin r → Q.index → ℝ) 1)
    hC l ?_⟩
  filter_upwards [eventually_ge_atTop 1] with h hh
  refine ⟨a,fun u => by simpa only [mem_closedBall,dist_zero_right] using ha u,?_⟩
  intro u v x hx
  rw [he u x,he v x]
  exact hl hF h hh _ _ (ha u) (ha v) x hx

end Chart
end SarnakK.Malcev
