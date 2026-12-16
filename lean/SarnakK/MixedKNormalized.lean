module

public import SarnakK.MixedKRequest

/-!
# A horizontal obstruction for a normalized family of rows

This step consumes the scalar row approximations, lifts the corrected
central coordinate and pulls both alternatives back to the input model.
All exponents are fixed before the window and the graph.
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

open Filter

def rowRadius (e : Coordinates K) (L R : ℝ) (l : ℕ) :=
  16*L*R+max (chartCover e L) (((l:ℝ)+3)^2)

theorem RowChart.mono {W : Fin r → J → ℝ} {U U' D' : ℝ}
    (h : RowChart A W S T U D) (hu : U' ≤ U) (hd : D ≤ D') :
    RowChart A W S T U' D' :=
  fun x hx v hv => (h x hx v (hv.trans hu)).trans hd

set_option maxHeartbeats 6500000 in
theorem mixed_normalized (R : ArchPeriod K) (P : BallSupply K) (e : Coordinates K)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C α γ d M₀ : ℝ} (hL : 0 < L) (hr : 0 < R₀) (hc : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < d) (hM₀ : 0 < M₀)
    (r s k p : ℕ) (cost : LiftBudget) :
    let k' := stageHeight K B s k cost
    let l := mixedOrder k' (s+s)
    let t := outcomePower cost.loss p
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(mixedPower t l*100+p+1) ≤ 2^i → 8+12*r+k'+12 ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (P.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (P.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      LiftsOn e E X h D B (mixedRequest r s k p) cost →
      ∀ {A : Stage e r} {S : Finset (𝓞 K)} {τ H₀ T₀ : ℝ}
        {z : 𝓞 K → MvPolynomial J ℝ} {m : ℕ}
        {Q : 𝓞 K → (J → ℝ) → Fin r → ℝ} {V₀ : Fin r → J → ℝ},
      G ⊆ E → Network G S τ → 1 ≤ τ*(D:ℝ)^p → Ends G (fun x => x.val ∈ S) →
      A.h = (h:ℝ) → A.d = s → A.law.B ≠ 0 → A.law.scale ≤ (D:ℝ)^p →
      Model A S z H₀ → RawBook A G s m T₀ → 0 < m →
      1 ≤ (m:ℝ)^2*T₀ → (m:ℝ)^2*T₀ ≤ (D:ℝ)^p →
      (∀ x ∈ S, ∀ i, IntFn A.d (fun t => Q x t i)) →
      RowHeight A S m Q (X^k) → ‖V₀‖ ≤ X^k →
      RowChart (rowStage A m Q) V₀ S T (rowRadius e L R₀ l) ((D:ℝ)^p) →
      RowRelation A S m ((D:ℝ)^rowPower r t l) := by
  intro k' l t
  have ht : 0 < t := outcomePower_pos cost.loss p
  have hp : p ≤ t := by unfold t outcomePower jetPower; omega
  have hm : cost.loss ≤ t := by unfold t outcomePower jetPower; omega
  have ht' : t ≤ mixedPower t l*100+p+1 := by unfold mixedPower; omega
  have he := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (Filter.Eventually.and (eventually_ge_atTop (r+dK+1))
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop (max (16*L*R₀) (chartCover e L)))))
  filter_upwards [he,window_derivative_room v J₀ hv B,grid_room e P ha hb B J₀ v hv s p,
    mixed_jets e P ha hb B J₀ v hv hL hr α r (s+s) k' cost.loss p,
    central_window R P ha hb B J₀ v hv hL hr hc hα hγ hd hM₀ r k' t l ht,
    eventually_ge_atTop (1:ℝ)] with X hidx hder hgrid hjets hcen hx
  intro i u H D j hw hi hpow hj h T Y Z E G f N θ rich hcard packet lifts A S τ H₀ T₀ z m Q V₀
    hG hn hτ hend hh hs hlaw hscale hmodel hraw hm₀ hT₀ hT₀' hQ hheight hV hrow
  have hd₀ : 0 < D := by omega
  have hd₁ : 1 ≤ (D:ℝ) := by exact_mod_cast hd₀
  have hd₂ := le_self_pow₀ hd₁ ht.ne'
  have hd₃ := pow_le_pow_right₀ hd₁ hp
  have hx' := zero_lt_one.trans_le hx
  have hpw (n : ℕ) (hn : n ≤ mixedPower t l*100+p+1) : D^n ≤ 2^i :=
    (Nat.pow_le_pow_right hd₀ hn).trans hpow
  obtain ⟨hsize,hle⟩ := (hidx hw D hi).2.2
  obtain ⟨hH,_,hT⟩ := hder hw (hpw t ht')
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hle
  have h₃ := hd₂.trans hT
  have hQ' : ∀ x ∈ S, ∀ i, IntFn s (fun t => Q x t i) := by rw [← hs]; exact hQ
  have hrow' := hrow.mono (add_le_add le_rfl (le_max_left _ _)) le_rfl
  obtain ⟨W,hbook⟩ := mixed_local_book e P hL hx' hr hH rich hG (h₁.trans h₃)
    (h₂.trans h₃) (A:=rowStage A m Q) hh (by change s+s ≤ A.d+A.d; rw [hs]) rfl hT₀
    hrow' hend (hgrid hw hi (hpw _ (by omega)) hT₀') (hraw.correct hm₀ hend hQ')
  obtain ⟨z',hout⟩ := mixed_lift lifts hx hG hn hτ hend hh hs hscale
    hmodel hQ hheight hbook hT₀'
  have hrow'' := restrictStage_row hrow
  have hk : X^k ≤ X^k' := pow_le_pow_right₀ hx (le_max_left _ _)
  have hdeg : A.d+A.d = s+s := by rw [hs]
  have halt := hjets hw hi (hpw t ht') rich hG (A:=restrictStage (rowStage A m Q) S)
    hh hdeg hk hT₀' hlaw hscale (hV.trans hk)
    (hrow''.mono (add_le_add le_rfl (le_max_right _ _)) le_rfl) hout
  have htq : t ≤ rowPower r t l := by unfold rowPower; omega
  rcases halt with halt|⟨G',hG',hden,law,g',hW,hL',hsc,hcmp,hg,hmatch,hlast⟩
  · have hle' : ((D^cost.loss:ℕ):ℝ) ≤ (D:ℝ)^rowPower r t l := by
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ hd₁ (hm.trans htq)
    exact horizontal_pullback hQ hle' halt
  obtain ⟨w,hw₀,hk',hsmall⟩ :=
    hcen hw hi (hpw _ (by omega)) hj rich hcard packet hG' hden V₀ law g'
      hW hL' hsc hcmp hg hmatch hlast
  have hsize' := row_price (K:=K) (i:=relationPower r t l) (t:=t)
    (q:=rowPower r t l) hsize le_rfl
  rw [Nat.cast_pow,Nat.cast_pow] at hsize'
  have hann : S ⊆ annulus K L X := fun _ hx => rich.centre (hn.subset hx)
  have hcover : chartCover e L ≤ rowRadius e L R₀ l :=
    le_trans (le_max_left _ _) (le_add_of_nonneg_left (by positivity))
  have hrow₀ : RowChart (restrictStage (rowStage A m Q) S) V₀ S (X/A.h)
      (rowRadius e L R₀ l) ((D:ℝ)^t) := by
    rw [hh]
    exact hrow''.mono le_rfl hd₃
  exact chart_pullback hL hx' (by rw [hh]; exact h₂.trans h₃) hcover
    (h₂.trans hd₂) hn.nonempty hann hQ hrow₀ hw₀ hk' hsmall
    (pow_le_pow_right₀ hd₁ (by unfold rowPower; omega)) hsize'

end SarnakK.PrimeTransfer.ArchPeriod
