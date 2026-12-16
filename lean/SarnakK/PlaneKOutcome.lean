module

public import SarnakK.PlaneKBounds
public import SarnakK.PlaneKDivide

/-!
# From a scalar lifting outcome to the logarithmic jet criterion

The exponent for the top derivative can be chosen before the selected
graph and all its polynomial data. The only restrictions on the graph
are those supplied by the rich graph construction and the lifting theorem.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift MarkGraph Flatten Filter

set_option maxHeartbeats 3500000 in
theorem scalar_jets (e : Coordinates K) (P : BallSupply K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (α A₀ : ℝ) (s k m p : ℕ) :
    ∃ t d u₀ : ℕ, 0 < t ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H D : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^t ≤ 2^i →
      let h := v*H
      let T := X/(h:ℝ)
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {C θ : ℝ},
        Rich Z (P.T (2^u)) E F h (2^u) N L X R C θ → G ⊆ E →
      ∀ {U : ↥Z → MvPolynomial J ℝ} {A : Stage e 0} {W : EdgeBook e 0 Z (P.T (2^u))}
        {z : 𝓞 K → MvPolynomial J ℝ} {H₀ T₀ : ℝ} {S : Finset (𝓞 K)} {q : ℕ},
        A.h = (h:ℝ) → A.d = s → 0 < q → q ≤ D^p →
        (∀ x : ↥Z, z x.val = MvPolynomial.C (q:ℝ)*U x) → T₀ ≤ (D:ℝ)^p →
        Outcome A W G S z H₀ T₀ (T^dK) (X^k) (D^m) →
        ScalarJets e E U X T (α*T^dK) A₀ D t d u₀ := by
  let t := m+p+1
  let u₀ := k+s+1
  let d := 2*u₀
  obtain ⟨M,hM,hmatch⟩ := scalar_matches e P hL hR s d
  let c := max M (max A₀ α)
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop c))
  refine ⟨t,d,u₀,by unfold t; omega,?_⟩
  filter_upwards [h₀,window_derivative_room v J₀ hv B,
    vertex_derivative_bounds e L s k,eventually_gt_atTop (0:ℝ)] with X hc hr hv' hx
  intro i u H D hw hi hpow h T Z E G F N C θ rich hG U A W z H₀ T₀ S q hh hs hq hq' hu ht hl
  have hD' := (hc hw D hi).2.2
  unfold c at hD'
  rw [max_le_iff,max_le_iff] at hD'
  obtain ⟨hm',hA,hα⟩ := hD'
  have hD := hM.trans hm'
  have hdn : 1 ≤ D := by omega
  have ht₀ : 0 < t := by unfold t; omega
  have hpt := le_self_pow₀ hD ht₀.ne'
  obtain ⟨hh',hX,hT⟩ := hr hw hpow
  have hDM := one_le_pow₀ hD (n:=t)
  have ht' : 1 ≤ T := hDM.trans hT
  obtain ⟨G',hG',_,S',_,_,hvol,hend,m',hm₀,hm₁,R',_,hrat,hcoeff,hmodel,hbook⟩ := hl.scalar
  rw [Nat.cast_pow] at hvol
  have hvol' := scalar_volume hD hα (show m+1 ≤ t by unfold t; omega)
    (pow_nonneg (zero_le_one.trans ht') dK) hvol
  let r (x : ↥Z) := R' x.val
  refine divide_scalar_jets (R:=r) (hG'.trans hG) hvol' hDM (hA.trans hpt) hq hm₀
    ((Nat.mul_le_mul hm₁ hq').trans ?_) ?_ ?_
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hdn (by unfold t; omega)
  · have hrat' (x : ↥Z) (hx : x.val ∈ S') :
        ∃ Q, MvPolynomial.C (m':ℝ)*r x = realPoly Q := by
      obtain ⟨Q,_,_,hQ⟩ := hrat _ hx
      exact ⟨Q,hQ⟩
    exact fun a ha' => ⟨hrat' _ (hend _ ha').1,hrat' _ (hend _ ha').2⟩
  have hcost : M*T₀ ≤ (D:ℝ)^t := by
    refine (mul_le_mul hm' ht (zero_le_one.trans hbook.one) (zero_le_one.trans hD)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hD (by unfold t; omega)
  let Ψ := fun x : ↥Z => liftedJet e x.val T ((z-R') x.val)
  have hd' (x : ↥Z) (hmem : x.val ∈ S') :
      Level (Ψ x) (d+1) T 1 ∧ ∀ j, |Ψ x j 0 Fin.elim0 0| ≤ X^u₀ :=
    hv' ht' hX x.val (rich.centre x.property) _
      ((hmodel.central _ hmem).1.trans hs.le) (hcoeff _ hmem)
  have hl' : Ends G' (fun x => Level (Ψ x) (d+1) T 1) := fun a ha' =>
    ⟨(hd' _ (hend _ ha').1).1,(hd' _ (hend _ ha').2).1⟩
  have hmt : Matches G' (logDisplacement T) Ψ d ((D:ℝ)^t) :=
    hmatch hx hh' (hm'.trans (hpt.trans hT)) rich (hG'.trans hG) (A:=A.reduce R') hh hs hmodel hbook hcost
      hend hl'
  have he (x : ↥Z) : MvPolynomial.C (q:ℝ)*U x - r x = (z-R') x.val := by
    rw [Pi.sub_apply,hu]
  simp only [he]
  have hlev (x) (hx : Level (Ψ x) (d+1) T 1) : Level (Ψ x) (d+1) ((D:ℝ)^t) 1 :=
    fun i α u hu' => hx i α u (hu'.trans hT)
  exact ⟨hmt,fun a ha' => ⟨hlev _ (hl' _ ha').1,hlev _ (hl' _ ha').2⟩,
    fun a ha' => ⟨(hd' _ (hend _ ha').1).2,(hd' _ (hend _ ha').2).2⟩⟩

end SarnakK.PrimeTransfer.ArchPeriod
