module

public import SarnakK.MixedKBall
public import SarnakK.MixedKEdge
public import SarnakK.PhaseKHorizontal
public import SarnakK.PlaneKBounds
public import SarnakK.RowSignOutcome

/-!
# The mixed obstruction from a simultaneous lifting outcome

All jet hypotheses of the central argument follow from the local
two-step model after the horizontal rational terms are removed.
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


open Flatten SimLift OrdinaryLaw MarkGraph Filter
open scoped ContDiff

def outcomePower (m p : ℕ) := jetPower (m+p+1)

theorem outcomePower_pos (m p : ℕ) : 0 < outcomePower m p := by
  unfold outcomePower jetPower
  omega

set_option maxHeartbeats 3800000 in
theorem mixed_jets (e : Coordinates K) (P : BallSupply K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (α : ℝ) (r s k m p : ℕ) :
    let t := outcomePower m p
    let l := mixedOrder k s
    let U := ((l:ℝ)+3)^2
    ∀ᶠ X : ℝ in atTop,
      ∀ {i u H D : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^t ≤ 2^i →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {C θ : ℝ},
        Rich Z (P.T (2^u)) E F h (2^u) N L X R C θ → G ⊆ E →
      ∀ {A : Stage e r} {W : EdgeBook e r Z (P.T (2^u))}
        {z : 𝓞 K → MvPolynomial J ℝ} {H₀ T₀ : ℝ} {S : Finset (𝓞 K)}
        {V₀ : Fin r → J → ℝ},
        A.h = (h:ℝ) → A.d = s → H₀ ≤ X^k → T₀ ≤ (D:ℝ)^p →
        A.law.B ≠ 0 → A.law.scale ≤ (D:ℝ)^p → ‖V₀‖ ≤ X^k →
        RowChart A V₀ S T (16*L*R+U) ((D:ℝ)^p) →
        Outcome A W G S z H₀ T₀ Y (X^k) (D^m) →
        HorizontalCase A S ⌊Y/((D^m:ℕ):ℝ)⌋₊ (D^m:ℕ) (D^m:ℕ) ∨
          MixedEvidence E X T (α*Y) D r k t l V₀ := by
  intro t l U
  let q := m+p+1
  obtain ⟨C₀,hC,herror⟩ := mixed_chart_error e P hL hR r s l
  let c := max (max (max (2:ℝ) (2*jetCost J (l+3))) (16*L*R+2*U))
    (max (max C₀ α) (1 + (r:ℝ)*(((↑(l+2):ℝ)+2)*dK)))
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop c))
  filter_upwards [h₀,window_derivative_room v J₀ hv B,
    mixed_vertex e L s k r,eventually_ge_atTop (1:ℝ)] with X hc hr hver hx
  intro i u H D hw hi hpow h T Y Z E G F N C θ rich hG A W z H₀ T₀ S V₀ hh hs hH ht₀
    hlaw hscale hV hrow hout
  rcases hout with hcse | ⟨G',hG',_,S',hS,_,hvol,hend,_,_,_,R',_,_,hcoeff,hmodel,hbook⟩
  · exact Or.inl hcse
  right
  have hD' := (hc hw D hi).2.2
  simp only [c,max_le_iff] at hD'
  obtain ⟨⟨⟨h₂,hjet⟩,hroom⟩,⟨hC₀,hα⟩,hsize⟩ := hD'
  have hD := hC.trans hC₀
  have hpq : p+1 ≤ q := by unfold q; omega
  have hqt : q ≤ t := by unfold q t outcomePower jetPower; omega
  have ht := outcomePower_pos m p
  have hd := le_self_pow₀ hD ht.ne'
  have hq : (D:ℝ)^p ≤ (D:ℝ)^q := pow_le_pow_right₀ hD (by omega)
  have hqt' : (D:ℝ)^q ≤ (D:ℝ)^t := pow_le_pow_right₀ hD hqt
  obtain ⟨hh',hX,hT⟩ := hr hw hpow
  have ht' : 1 ≤ T := hD.trans (hd.trans hT)
  have hx' := zero_lt_one.trans_le hx
  have hu : 0 ≤ U := sq_nonneg _
  have hLR : 0 < 16*L*R := by positivity
  have h₁ : 16*L*R+2*U ≤ (D:ℝ)^t := hroom.trans hd
  have hLR' : 16*L*R ≤ T := le_trans (by linarith : 16*L*R ≤ (D:ℝ)^t) hT
  have hU : 2*U ≤ T := le_trans (by linarith : 2*U ≤ (D:ℝ)^t) hT
  have hG'' := hG'.trans hG
  have hΔ (a) (ha' : a ∈ G') : ‖logDisplacement T a‖ + U ≤ (D:ℝ)^t := by
    have hd' := (rich_translation e hL hx' hR hh' rich hLR' (hG'' ha')).1
    exact (add_le_add hd' (by linarith : U ≤ 2*U)).trans h₁
  have hcost : C₀*T₀ ≤ (D:ℝ)^q := by
    refine (mul_le_mul hC₀ ht₀ (zero_le_one.trans hbook.one) (zero_le_one.trans hD)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hD hpq
  have hrow' : RowChart (A.reduce R') V₀ S' T (16*L*R+U) ((D:ℝ)^q) :=
    fun x hx u hu => (hrow _ (hS hx) u hu).trans hq
  have hcomp := herror hx' hh' hLR' hU rich hG'' (A:=A.reduce R') hh hs hmodel hbook hcost hend hrow'
  let g := chartModel (Z:=Z) (A.reduce R') S' T
  have hg : ∀ x, ContDiff ℝ ∞ (g x) := chartModel_smooth hmodel T
  let Q := fun x : ↥Z => hessianJet (corrected A.law V₀ (g x))
  have htQ (x : ↥Z) (hmem : x.val ∈ S') :
      Level (Q x) (l+1) ((D:ℝ)^t) ((D:ℝ)^q) := by
    have hv' := hver ht' hX (A:=A.reduce R') hs hH hmodel (x:=x) hmem (rich.centre x.property) (hcoeff _ hmem) V₀
    have hsize' := mixed_vertex_size hD hsize hx hscale hV
    exact fun i β u hu => (hv' i β u (hu.trans hT)).trans
      (hsize'.trans (pow_le_pow_right₀ hD hpq))
  have htop : Ends G' (fun x => Level (Q x) (l+1) ((D:ℝ)^t) ((D:ℝ)^q)) :=
    fun a ha' => ⟨htQ _ (hend _ ha').1,htQ _ (hend _ ha').2⟩
  have hm := hcomp.matches (by positivity) (jet_price h₂ (hscale.trans hq) hjet) hΔ hg htop
  rw [Nat.cast_pow] at hvol
  have hvol' := scalar_volume hD hα (show m+1 ≤ t by unfold q at hqt; omega)
    (pow_nonneg (zero_le_one.trans ht') dK) hvol
  refine ⟨G',hG'',hvol',A.law,g,hV,hlaw,(hscale.trans hq).trans hqt',hcomp.samples hqt',
    hg,hm,?_⟩
  intro a ha'
  obtain ⟨h₁,h₂⟩ := htop _ ha'
  exact ⟨fun i α u hu => (h₁ i α u hu).trans hqt',fun i α u hu => (h₂ i α u hu).trans hqt'⟩

end SarnakK.PrimeTransfer.ArchPeriod
