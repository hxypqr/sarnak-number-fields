module

public import SarnakK.RaisingBridgeBestPiece

/-!
# Quantitative reduction on one separated window
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw Horizontal MarkWave

def pieceCount (K : Type) [Field K] [NumberField K] (q D : ℕ) : ℕ :=
  (2*q)^(Module.finrank ℚ K)*D

set_option maxHeartbeats 1200000 in
theorem kernel_piece (e : Coordinates K) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {p : Presentation} {M : Realization p} {r D A E : ℕ} {U : NormalLine M s D},
      KernelModel U r A E → NilSize M s D →
      ∀ {F : Space p.dim → ℂ}, p.chart.Observable p.L F →
      ∀ {g : 𝓞 K → Space p.dim}, LatticeTrajectory e s g →
      ∀ {z : 𝓞 K} {R : ℝ}, 0 < R → HorizontalWindow U e z R g →
      ∀ {q k : ℕ} {ε : ℝ}, 0 < q → C*(D+1:ℝ)/q ≤ ε → ε ≤ 1 →
      ∀ {I : Set (𝓞 K)}, CutRegion k I → (∀ n ∈ I, n-z ∈ centredBox e R) →
      ∀ {ψ : 𝓞 K → ℂ}, PiecePeriod D ψ → ∀ (S : Finset (𝓞 K)) (f : 𝓞 K → ℂ),
      ∃ (J : Set (𝓞 K)) (ψ' g' : 𝓞 K → ℂ),
        J ⊆ I ∧ CutRegion (k+2*dK) J ∧ PiecePeriod (D*D) ψ' ∧
        NilAtom e r (kernelDegree s A) E g' ∧
        ‖∑ n ∈ S with n ∈ I, f n * ψ n * F (g n)‖ ≤
          pieceCount K q D * ‖∑ n ∈ S with n ∈ J, f n * ψ' n * g' n‖ +
            D*ε*(∑ n ∈ S with n ∈ I, ‖f n‖) := by
  obtain ⟨C,hC,h⟩ := kernel_freeze e s
  refine ⟨C,hC,?_⟩
  intro p M r D A E U V hM F hF g hg z R hR hw q k ε hq hle hε I hI hs ψ hp S f
  obtain ⟨d,hd,hd',key,hkey,happrox⟩ := h V hM hF hg hR hw
  obtain ⟨box,hbox⟩ := subwindow e hI hs hR hq
  let Ω := SubboxIndex K q × Fin d
  let slot (n : 𝓞 K) : Ω := (box n,key n)
  let J (a : Ω) := {n | n ∈ I ∧ box n = a.1}
  have hJ (a : Ω) (x) (hx : x ∈ J a) : rawTime e x ∈ Metric.closedBall (rawTime e z) R := by
    rw [Metric.mem_closedBall,dist_eq_norm,← map_sub]
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    exact (box_le_iff e hR.le _).mp (hs x hx.1)
  have hdia (a : Ω) (x) (hx : x ∈ J a) (y) (hy : y ∈ J a) :
      C * (D+1:ℝ) / R * ‖rawTime e x - rawTime e y‖ ≤ ε := by
    refine (mul_le_mul_of_nonneg_left ((hbox a.1).2 x hx.1 hx.2 y hy.1 hy.2)
      (by positivity : 0 ≤ C * (D+1:ℝ)/R)).trans ?_
    rw [← mul_div_assoc,div_mul_cancel₀ _ hR.ne']
    exact hle
  choose Y hY hY' using fun a : Ω => happrox a.2 (J a) (hJ a) ε hε (hdia a)
  let T := S.filter (fun n => n ∈ I)
  have hf (n : 𝓞 K) (hn : n ∈ T) :
      ‖f n * ψ n * F (g n) - f n * ψ n * Y (slot n) n‖ ≤ D*ε*‖f n‖ := by
    have hmem : n ∈ J (slot n) := ⟨(Finset.mem_filter.mp hn).2,rfl⟩
    rw [← mul_sub,norm_mul,norm_mul,mul_comm (D*ε)]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (hp.1 n))
      (hY' (slot n) n hmem rfl) (norm_nonneg _) (norm_nonneg _)
  let : Nonempty Ω := ⟨fun _ => ⟨0,by positivity⟩,⟨0,hd⟩⟩
  obtain ⟨a,ha⟩ := best_piece T slot (fun n => f n * ψ n * F (g n))
    (fun a n => f n * ψ n * Y a n) (fun n => D*ε*‖f n‖) hf
  refine ⟨J a,_,Y a,fun n hn => hn.1,(hbox _).1,hp.fibre hd hd' hkey a.2,hY a,?_⟩
  have hcard : Fintype.card Ω ≤ pieceCount K q D := by
    simp only [Ω,Fintype.card_prod,SubboxIndex,Fintype.card_fun,Fintype.card_fin,pieceCount]
    exact Nat.mul_le_mul_left _ hd'
  refine ha.trans (add_le_add ?_ (Finset.mul_sum _ _ _).symm.le)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (norm_nonneg _)).trans_eq ?_
  apply congrArg (fun x : ℂ => (pieceCount K q D:ℝ) * ‖x‖)
  convert fibre_sum S I box key f ψ (Y a) a using 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp [J]

end SarnakK.PrimeTransfer
