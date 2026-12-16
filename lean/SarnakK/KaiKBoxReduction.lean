module

public import SarnakK.KaiKBoxExclude
public import SarnakK.MixedKUniform
public import SarnakK.PhaseKTwoStep

/-!
# Closing the noncommutative comparison under the two remaining estimates

The choice of the power for horizontal exclusion is made after obtaining
the uniform finite-rank row estimate and before inspecting any packet.
Thus the row returned by that estimate contradicts the same packet's
horizontal exclusion, for either orientation of the bipartite graph.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField Hecke SimLift MarkGraph MarkWave OrdinaryLaw Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 4000000 in
theorem nonabelian_of_rows (A : BallSupply K) (e : Coordinates K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hcentral : ∀ s, CentralEstimate e (s*s))
    (hrows : ∀ (cost : LiftRequest → LiftBudget) B r s p, FixedRows e cost B r s p) :
    NonabelianReduction A e a b := by
  intro cost B _ J _ L β c hL hβ _ r s
  obtain ⟨b₁,hb₁,hnetwork⟩ := Rich.excluded_network e (hcentral s) (r+1)
  let p := startPower dK (r+1) s b₁
  obtain ⟨n₀,j₀,u₀,κ,inst,req,huniform⟩ := uniform_rows
    (r := r+1) (fun r' _ => hrows cost B r' (s*(s*s)) p)
  let t := NilPair.exclusionDegree s
  let q := max (rowPower (r+1) 1 0 + 1) (max (freePower (r+1) s b₁)
    (NilPair.exclusionPower (r+1) s (NilPair.FirstBreak.price (r+1)) b₁ u₀))
  have ht : s ≤ t := le_max_left _ _
  have hq : rowPower (r+1) 1 0 + 1 ≤ q := le_max_left _ _
  have hf : freePower (r+1) s b₁ ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have he : NilPair.exclusionPower (r+1) s (NilPair.FirstBreak.price (r+1)) b₁ u₀ ≤ q :=
    (le_max_right _ _).trans (le_max_right _ _)
  let T : ArchPeriod K := ⟨(2*L*4)^2+1, by positivity⟩
  have hT : (2*L*4)^2 < Real.exp T.step := by
    exact lt_of_lt_of_le (show (2*L*4)^2 < T.step + 1 by unfold T; simp; linarith)
      (Real.add_one_le_exp _)
  refine ⟨t,q,ht,by omega,T,hT,?_⟩
  intro R C M₀ α γ d N hM₀ hα hγ hd hC hgeom
  refine ⟨κ,inst,req,1,0,0,j₀,Nat.one_pos,by omega,?_⟩
  intro W hW
  refine ⟨max n₀ (b₁+10),?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hn := hnetwork u₀ (R := R) ha hb B J hL₀ hβ.le hC
  have hu := huniform T A ha hb J (enlargement β) (enlargement_pos _) (2*L) R C α γ d M₀
    (by positivity) hgeom.pos hC hα hγ hd hM₀
  filter_upwards [hn,hu] with X hx hy
  intro i u H hwin _ P _ _ D hi hcost P₀ M hdim hM ι _ x I k hk hw ψ F g hψ hF hg hexc
    w hw' hs o ho ho' hchar f v Y _ _ _ _ hcard _ Z idx _ hz E hrich hsel _ hjoint hlifts hnon
  have hD : 0 < D := by omega
  have hc₁ := (Nat.pow_le_pow_right hD (le_max_right n₀ (b₁+10))).trans hcost
  have hc₂ := (Nat.pow_le_pow_right hD (le_max_left n₀ (b₁+10))).trans hcost
  obtain ⟨r',hr',U,hB,hprice,hh,hdeg,_,G,hG,S,η,hnet,hη,hends,
      m,T₀,hm,hm',ht₀,ht₀',hbook,⟨z,H₀,hmodel⟩,hno⟩ :=
    hx (A := A) (t := t) (q₀ := q) hwin hi hc₁ hM le_rfl hf he hdim hF hg hexc hw' hs
      hchar ho ho' hk hw hψ hgeom hz hrich hsel hnon
  have hcard' : 0 < (A.T (2^u)).card := lt_of_lt_of_le (by positivity) hcard
  have hj : j₀ ≤ lastPower K B W + W + 2 := by omega
  rw [hdeg] at hbook
  obtain ⟨n,h₁,h₂,hrel⟩ := hy hwin hi hc₂ hj hrich hcard' hjoint hlifts hr'
    hG hnet hη hends hh hdeg hB hprice hmodel hbook hm hm' ht₀ ht₀'
  exact (hno n h₁ h₂ hrel).elim

end SarnakK.PrimeTransfer.ArchPeriod
