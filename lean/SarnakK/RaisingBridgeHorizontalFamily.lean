module

public import SarnakK.RaisingBridgeKernelPiece

/-!
# Horizontal relations on a significant family

The ambient group can be fixed in advance. Each vertex may choose
its own horizontal relation, kernel presentation and denominator.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw

def HorizontalFamily (e : Coordinates K) (f : 𝓞 K → ℂ)
    (L X H β c : ℝ) (r s D A E : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r+1 ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (F : ι → Space p.dim → ℂ) (g : ι → 𝓞 K → Space p.dim),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (F j)) ∧
      (∀ j, LatticeTrajectory e s (g j)) ∧
      (∀ j, ∃ U : NormalLine M s D, Nonempty (KernelModel U r A E) ∧
        HorizontalWindow U e (x j) (β*H) (g j)) ∧
      X^dK/(D:ℝ) ≤ windowTotal I L X f ψ (fun j => F j ∘ g j)

def boxOverlap (K : Type) [Field K] [NumberField K] (β c : ℝ) :=
  (2*(β+c)+1)^(Module.finrank ℚ K) / (c/2)^(Module.finrank ℚ K)

variable {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)} {e : Coordinates K}
    {x : ι → 𝓞 K} {L X H β c : ℝ} {k : ℕ}

theorem CutWindows.mass_bound (w : CutWindows e x I L X H β c k)
    (hc : 0 < c) (hβ : 0 ≤ β) (hH : 1 ≤ H) (S : Finset (𝓞 K)) (f : 𝓞 K → ℂ) :
    (∑ j, ∑ n ∈ S with n ∈ I j, ‖f n‖) ≤ boxOverlap K β c * ∑ n ∈ S, ‖f n‖ := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (w.overlap hc hβ hH n) (norm_nonneg _)

set_option maxHeartbeats 900000 in
theorem horizontal_family_bound (e : Coordinates K) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r D A E q : ℕ} {L X H β c ε : ℝ} {f : 𝓞 K → ℂ},
      0 < β → 0 < c → 1 ≤ H → 0 < q → C*(D+1:ℝ)/q ≤ ε → ε ≤ 1 →
      HorizontalFamily e f L X H β c r s D A E →
      ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
        k ≤ D+2*dK ∧ CutWindows e x I L X H β c k ∧
        ∃ ψ g : ι → 𝓞 K → ℂ, WindowPeriod ψ (D*D) ∧
          (∀ j, NilAtom e r (kernelDegree s A) E (g j)) ∧
          X^dK/(D:ℝ) ≤ pieceCount K q D * windowTotal I L X f ψ g +
            D*ε*(boxOverlap K β c * ∑ n ∈ annulus K (2*L) X, ‖f n‖) := by
  obtain ⟨C,hC,h⟩ := kernel_piece e s
  refine ⟨C,hC,?_⟩
  intro r D A E q L X H β c ε f hβ hc hH hq hle hε hFam
  obtain ⟨p,M,_,hM,ι,inst,x,I,k,hk,w,ψ,F,g,hψ,hF,hg,hw,hcorr⟩ := hFam
  have hp : 0 < β*H := mul_pos hβ (zero_lt_one.trans_le hH)
  let S := annulus K (2*L) X
  choose U hV hU using hw
  choose J ψ' g' hj using fun j => h (hV j).some hM (hF j) (hg j) hp (hU j) hq hle hε
    (w.region j) (w.sites j) (ψ := ψ j) (hψ j) S f
  have w' : CutWindows e x J L X H β c (k+2*dK) :=
    ⟨w.centre,w.apart,fun j => (hj j).2.1,fun j n hn => w.sites j n ((hj j).1 hn)⟩
  refine ⟨ι,inst,x,J,k+2*dK,Nat.add_le_add_right hk _,w',ψ',g',
    fun j => (hj j).2.2.1,fun j => (hj j).2.2.2.1,?_⟩
  have hε₀ : 0 ≤ ε := (by positivity : 0 ≤ C*(D+1:ℝ)/q).trans hle
  refine hcorr.trans ((Finset.sum_le_sum fun j _ => (hj j).2.2.2.2).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (w.mass_bound hc hβ.le hH S f) (by positivity))

end SarnakK.PrimeTransfer
