module

public import SarnakK.PlaneKCoord

/-!
# Maintaining the inclusion in the input subgraph under a new scalar lift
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


open SimLift MarkGraph Flatten OrdinaryLaw Filter

def RowCorrection (z R : MvPolynomial J ℝ) (q s k : ℕ) (X : ℝ) : Prop :=
  ∃ Q : MvPolynomial J ℤ, Q.totalDegree ≤ s ∧ MvPolynomial.C (q:ℝ)*R = realPoly Q ∧
    (z-R).totalDegree ≤ s ∧ ∀ a, a ≠ 0 → |(z-R).coeff a| ≤ X^k

set_option maxHeartbeats 2800000 in
theorem coordinate_graph (e : Coordinates K) (P : BallSupply K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ : ℝ} (hl : 0 < L) (hr : 0 < R₀) (α : ℝ) (s k m p : ℕ) :
    let t := m+p+1
    let u₀ := k+s+1
    let d := 2*u₀
    ∀ᶠ X : ℝ in atTop,
      ∀ {i u H D : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^t ≤ 2^i →
      let h := v*H
      let T := X/(h:ℝ)
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {C θ : ℝ},
        Rich Z (P.T (2^u)) E F h (2^u) N L X R₀ C θ → G ⊆ E →
      ∀ {A : Stage e 0} {W : EdgeBook e 0 Z (P.T (2^u))}
        {z : 𝓞 K → MvPolynomial J ℝ} {H₀ T₀ : ℝ} {S : Finset (𝓞 K)},
        A.h = (h:ℝ) → A.d = s → T₀ ≤ (D:ℝ)^p →
        Outcome A W G S z H₀ T₀ (T^dK) (X^k) (D^m) →
        ∃ G' ⊆ G, ((D:ℝ)^t)⁻¹*(α*T^dK)*((P.T (2^u)).card:ℝ)^2 ≤ (G'.card:ℝ) ∧
        ∃ (q : ℕ) (R : 𝓞 K → MvPolynomial J ℝ), 0 < q ∧ q ≤ D^m ∧
        (Ends G' fun x => RowCorrection (z x.val) (R x.val) q s k X) ∧
        let Ψ := fun x : ↥Z => liftedJet e x.val T (z x.val-R x.val)
        Matches G' (logDisplacement T) Ψ d ((D:ℝ)^t) ∧
        (Ends G' fun x => Level (Ψ x) (d+1) ((D:ℝ)^t) 1) ∧
        Ends G' (fun x => ∀ j, |Ψ x j 0 Fin.elim0 0| ≤ X^u₀) := by
  intro t u₀ d
  obtain ⟨M,hM,hmatch⟩ := scalar_matches e P hl hr s d
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop (max M α)))
  filter_upwards [h₀,window_derivative_room v J₀ hv B,
    vertex_derivative_bounds e L s k,eventually_gt_atTop (0:ℝ)] with X hc hroom hv' hx
  intro i u H D hw hi hpow h T Z E G F N C θ rich hG A W z H₀ T₀ S hh hs ht hres
  obtain ⟨hm',hα⟩ := max_le_iff.mp (hc hw D hi).2.2
  have hD := hM.trans hm'
  have ht₀ : 0 < t := by unfold t; omega
  have hpt := le_self_pow₀ hD ht₀.ne'
  obtain ⟨hh',hX,hT⟩ := hroom hw hpow
  have ht' : 1 ≤ T := hD.trans (hpt.trans hT)
  obtain ⟨G',hG',_,S',_,_,hvol,hend,q,hq,hq',R,_,hrat,hcoeff,hmodel,hbook⟩ := hres.scalar
  rw [Nat.cast_pow] at hvol
  have hvol' := scalar_volume hD hα (show m+1 ≤ t by unfold t; omega)
    (pow_nonneg (zero_le_one.trans ht') dK) hvol
  have hcost : M*T₀ ≤ (D:ℝ)^t := by
    refine (mul_le_mul hm' ht (zero_le_one.trans hbook.one) (zero_le_one.trans hD)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hD (by unfold t; omega)
  let Ψ := fun x : ↥Z => liftedJet e x.val T ((z-R) x.val)
  have hd' (x : ↥Z) (hmem : x.val ∈ S') :
      Level (Ψ x) (d+1) T 1 ∧ ∀ j, |Ψ x j 0 Fin.elim0 0| ≤ X^u₀ :=
    hv' ht' hX x.val (rich.centre x.property) _
      ((hmodel.central _ hmem).1.trans hs.le) (hcoeff _ hmem)
  have hrow (x : ↥Z) (hmem : x.val ∈ S') : RowCorrection (z x.val) (R x.val) q s k X := by
    obtain ⟨Q,hQ,_,hQ'⟩ := hrat _ hmem
    exact ⟨Q,hQ.trans hs.le,hQ',((hmodel.central _ hmem).1.trans hs.le),hcoeff _ hmem⟩
  have hl' : Ends G' (fun x => Level (Ψ x) (d+1) T 1) := fun a ha' =>
    ⟨(hd' _ (hend _ ha').1).1,(hd' _ (hend _ ha').2).1⟩
  have hmt : Matches G' (logDisplacement T) Ψ d ((D:ℝ)^t) :=
    hmatch hx hh' (hm'.trans (hpt.trans hT)) rich (hG'.trans hG) (A:=A.reduce R)
      hh hs hmodel hbook hcost hend hl'
  have hlev (x) (hx : Level (Ψ x) (d+1) T 1) : Level (Ψ x) (d+1) ((D:ℝ)^t) 1 :=
    fun i α u hu' => hx i α u (hu'.trans hT)
  exact ⟨G',hG',hvol',q,R,hq,hq',fun a ha' =>
    ⟨hrow _ (hend _ ha').1,hrow _ (hend _ ha').2⟩,hmt,
    fun a ha' => ⟨hlev _ (hl' _ ha').1,hlev _ (hl' _ ha').2⟩,
    fun a ha' => ⟨(hd' _ (hend _ ha').1).2,(hd' _ (hend _ ha').2).2⟩⟩

end SarnakK.PrimeTransfer.ArchPeriod
