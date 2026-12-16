module

public import SarnakK.RaisingBridgeArchDrop

/-!
# Dimension induction at fixed upper length and large-prime exponents

All losses are fixed powers of the complexity budget. Both the lower
dimension and the terminal character estimate may demand a higher
power of this budget inside the primary scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

theorem NilFamily.zero_dim {s : ℕ} {f : 𝓞 K → ℂ}
    (h : NilFamily e f L X H β c 0 s D) (hL : 0 < L) (hx : 0 < X) :
    ArchWitness e f L X H β c D 0 := by
  obtain ⟨ι,inst,x,I,k,hk,w,ψ,g,hp,hg,hcorr⟩ := h
  refine ⟨ι,inst,x,I,k,hk,w,archPhase 1 0,ψ,g,?_,hp,?_,hcorr.trans_eq ?_⟩
  · refine ⟨1,0,?_,by simp,rfl⟩
    intro y
    simp
  · refine ⟨fun i n _ => (hg i).unit n,?_⟩
    intro i n _ y _
    obtain ⟨z,_,hz⟩ := (hg i).zero_dim
    rw [hz n,hz y,sub_self,norm_zero]
    positivity
  unfold windowTotal
  refine Finset.sum_congr rfl fun i _ => congrArg norm <| Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≠ 0 := by
    intro he
    have h := (annular_mass (by positivity) hx (Finset.mem_filter.mp hn).1).1
    rw [he,OrdinaryLaw.mass,Ideal.absNorm_eq_zero_iff.mpr (Ideal.span_singleton_eq_bot.mpr rfl),Nat.cast_zero] at h
    exact (by positivity : 0 < (X/(2*L))^dK).not_ge h
  simp [archPhase,hn',normOsc]

theorem NilReduction.exclude (red : NilReduction A e a b)
    (ha : 0 < a) (hb : 1 < b) (hB : b ≤ B) (hJ : 2 ≤ J)
    (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c)
    (hin : ∀ R : ℕ, ArchInput A a b B J L R) (r s : ℕ) :
    NilExclusion A e a b B J L β c r s := by
  have hex (R : ℕ) := (hin R).exclude e ha hb hL hβ.le hc
  induction r generalizing s with
  | zero =>
    obtain ⟨N,hN,he⟩ := hex 0
    refine ⟨N,hN,?_⟩
    filter_upwards [he,eventually_gt_atTop (0:ℝ)] with X ht hx
    intro i u H hw _ P hp hm D hi hd h
    exact ht hw P hp hm D hi hd (h.zero_dim (zero_lt_one.trans hL) hx)
  | succ r ih =>
    obtain ⟨N,M,R,hN,hM,hstep⟩ := red B hB J hJ L β c hL hβ hc r s
    obtain ⟨N₁,_,h₁⟩ := hex R
    obtain ⟨N₂,_,h₂⟩ := ih M
    refine ⟨max N (M*max N₁ N₂),lt_max_of_lt_left hN,?_⟩
    filter_upwards [hstep,h₁,h₂] with X hs htop hlow
    intro i u H hw hr P hp hm D hi hd h
    have hD : 0 < D := Nat.zero_lt_succ i |>.trans_le hi
    have hM' : i+1 ≤ D^M := hi.trans (Nat.le_self_pow hM.ne' _)
    have hpow (n : ℕ) (hn : n ≤ max N₁ N₂) : (D^M)^n ≤ 2^i := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hD ((Nat.mul_le_mul_left M hn).trans (le_max_right _ _))).trans hd
    rcases hs hw hr P hp hm D hi ((Nat.pow_le_pow_right hD (le_max_left _ _)).trans hd) h with ht|hl
    · exact htop hw P hp hm _ hM' (hpow _ (le_max_left _ _)) ht
    exact hlow hw hr P hp hm _ hM' (hpow _ (le_max_right _ _)) hl

end SarnakK.PrimeTransfer
