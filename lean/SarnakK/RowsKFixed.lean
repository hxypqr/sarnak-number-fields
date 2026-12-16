module

public import SarnakK.RowsKPlan

/-!
# A fixed schedule of scalar lifts and one central lift
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

set_option maxHeartbeats 5000000 in
theorem fixed_rows (e : Coordinates K) (cost : LiftRequest → LiftBudget) (B r s p : ℕ) :
    FixedRows e cost B r s p := by
  let g := rowPlan K cost B s (3*p)
  let w := commonCost r (g r)
  let req : Fin (r+1) → LiftRequest :=
    Fin.cases (mixedRequest r s w (5*w)) (fun i => rowRequest s (g i.val))
  let c := cost (mixedRequest r s w (5*w))
  let k := stageHeight K B s w c
  let l := mixedOrder k (s+s)
  let t := outcomePower c.loss (5*w)
  let q := ArchPeriod.rowPower r t l
  let scales : Fin r → ℕ := horizontalScales K cost B s g
  let n₀ := rankMax scales + (mixedPower t l*100+5*w+1)
  let j₀ := 8+12*r+k+12
  refine ⟨n₀,j₀,q,req,?_⟩
  intro R P a b ha hb J₀ v hv L R₀ C α γ d M₀ hL hr hc hα hγ hd hM
  let U := rowRadius e L R₀ l
  have hU : 0 ≤ U := rowRadius_nonneg e hL hr l
  have hrow (i : Fin r) := single_step R e P ha hb B J₀ v hv hL hr hc hM hα hγ hd
    s (g i.val) (cost (rowRequest s (g i.val))) U hU
  have hfinal := mixed_bundle R P e ha hb B J₀ v hv hL hr hc hα hγ hd hM r s w c
  have hg : Monotone g := plan_mono K cost B s (3*p)
  have hg₀ : g 0 = 3*p := rfl
  have hp : p ≤ g 0 := by rw [hg₀]; omega
  have hgw : g r ≤ w := Nat.le_add_left ..
  have hpw := hp.trans ((hg (Nat.zero_le r)).trans hgw)
  filter_upwards [eventually_all.mpr hrow,hfinal,eventually_ge_atTop (1:ℝ)]
    with X hstep hlast hX
  intro i u H D j hw hi hpow hj h T Y Z E G f N θ rich hcard packet lifts A S τ H₀ T₀ z m
    hG hn hτ hend hh hs hlaw hscale hm hraw hm₀ hm' hT₀ hT₀'
  have hD : 1 ≤ D := by omega
  have hd₀ : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hdx := row_size_limit (zero_lt_one.trans_le hX) (by unfold n₀; omega) hpow hw.small_upper
  have hsteps (a' : Fin r) : RowStep e E X T U h D s (g a'.val) (g (a'.val+1)) := by
    have he : scales a' ≤ n₀ := (le_rankMax scales a').trans (Nat.le_add_right ..)
    have hd' := (Nat.pow_le_pow_right hD he).trans hpow
    have hli : LiftsOn e E X h D B (req a'.succ) (cost (req a'.succ)) := lifts a'.succ
    simp only [req,Fin.cases_succ] at hli
    have hnext : g (a'.val+1) =
        nextPrice s (terminalPower K (cost (rowRequest s (g a'.val))).modulus B s)
          (cost (rowRequest s (g a'.val))).loss (g a'.val) := by
      unfold g
      rw [rowPlan]
    rw [hnext]
    intro r' A' G' S' τ' H' T' z' m' hG' hn' hτ' he' hh' hs' hm' hr' hm₀' ht₀ ht₀'
    exact hstep a' hw hi hd' (by unfold j₀ at hj; omega) rich hcard packet hli
      hG' hn' hτ' he' hh' hs' hm' hr' hm₀' ht₀ ht₀'
  obtain ⟨ht,ht'⟩ := start_cost hD hm₀ hm' hT₀ hT₀'
  obtain ⟨G',hg',S',hs',τ',hn',hτ',hend',halign⟩ :=
    lift_rows g hg hD hX hsteps hG hn (change_density hn.pos hD hp hτ)
      hend hh hs hm hraw hm₀ ht (hg₀.symm ▸ ht')
  have hli : LiftsOn e E X h D B (req 0) (cost (req 0)) := lifts 0
  simp only [req,Fin.cases_zero] at hli
  have hlast' := hlast hw hi
    ((Nat.pow_le_pow_right hD (Nat.le_add_left (mixedPower t l*100+5*w+1) (rankMax scales))).trans hpow)
    hj rich hcard packet hli (hg'.trans hG) hn' (change_density hn'.pos hD hgw hτ') hend'
    hh hs hlaw (hscale.trans (pow_le_pow_right₀ hd₀ hpw)) (hm.subset hs') (hraw.subset hg')
    hm₀ (hm'.trans (Nat.pow_le_pow_right hD hpw)) hT₀ (hT₀'.trans (pow_le_pow_right₀ hd₀ hpw))
    (assemble_rows hD hdx halign)
  obtain ⟨m',h₁,h₂,h₃⟩ := hlast'
  exact ⟨m',h₁,h₂,h₃.enlarge hs'⟩

end SarnakK.PrimeTransfer.ArchPeriod
