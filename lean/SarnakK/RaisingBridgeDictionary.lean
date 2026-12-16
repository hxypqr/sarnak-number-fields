module

public import SarnakK.RaisingBridgeEmpirical

/-!
# A finite, cost-preserving dictionary for every convex mixture

An input net for single signed atoms gives a dictionary indexed by
lists from that net. Both its log cardinality and its uniform error
are explicit. The dictionary is independent of the test to be rounded.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {V T : Type} {U : Set (V → ℂ)} {m : ℕ} {ρ η H : ℝ}

structure SignedCover {V : Type} (U : Set (V → ℂ)) (T : Type) (ρ : ℝ) where
  word : T → V → ℂ
  cost : ∀ i, WaveCost U 1 (word i)
  cover : ∀ a, SignedAtom U a → ∃ i, ∀ v, ‖word i v - a v‖ ≤ ρ

variable (N : SignedCover U T ρ)

def SignedCover.decode (H : ℝ) (a : Fin m → T) : V → ℂ :=
  H • ((m : ℝ)⁻¹ • ∑ k, N.word (a k))

theorem SignedCover.decode_cost (hH : 0 ≤ H) (hm : 0 < m) (a : Fin m → T) :
    WaveCost U H (N.decode H a) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := WaveCost.weighted Finset.univ (fun _ : Fin m => (m : ℝ)⁻¹)
    (fun k => N.word (a k)) (fun _ _ => (inv_pos.mpr hm').le) (fun k _ => N.cost _)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_inv_cancel₀ hm'.ne',one_mul,← Finset.smul_sum] at h
  simpa only [SignedCover.decode,abs_of_nonneg hH,mul_one] using h.scale H

theorem log_list_card [Fintype T] [Nonempty T] :
    log (Fintype.card (Fin m → T)) = (m : ℝ) * log (Fintype.card T) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]

theorem empirical_difference (hm : 0 < m) (f g : Fin m → V → ℂ)
    (h : ∀ k v, ‖f k v - g k v‖ ≤ ρ) (v : V) :
    ‖((m : ℝ)⁻¹ • ∑ k, f k) v - ((m : ℝ)⁻¹ • ∑ k, g k) v‖ ≤ ρ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h1 : (∑ _k : Fin m, (m : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hm'.ne']
  have he := mixture_bound (fun _ : Fin m => (m : ℝ)⁻¹)
    (fun _ => (inv_pos.mpr hm').le) h1 (fun k => f k - g k) h v
  simpa only [← Finset.smul_sum,Finset.sum_sub_distrib,smul_sub,Pi.sub_apply] using he

variable [Fintype V] [Nonempty V]

omit [Fintype V] [Nonempty V] in
theorem SignedAtom.unit_bound {a : V → ℂ} (h : SignedAtom U a)
    (hu : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1) (v : V) : ‖a v‖ ≤ 1 := by
  rcases h with h|h|h
  · simp [h]
  · exact hu _ h _
  simpa using hu _ h v

theorem SignedCover.round_unit (hu : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1)
    (hm : 0 < m) (he : 0 < η) (he' : η ≤ 4)
    (hs : 32 * log (4 * Fintype.card V) ≤ (m : ℝ) * η^2)
    {a : V → ℂ} (ha : WaveCost U 1 a) :
    ∃ b : Fin m → T, ∀ v, ‖N.decode 1 b v - a v‖ ≤ ρ + 2 * η := by
  obtain ⟨M,hc,hv⟩ := ha.mixture
  obtain ⟨l,hl⟩ := complex_sample M.w M.nonneg hc M.atom
    (fun i => (M.signed i).unit_bound hu) hm he he' hs
  choose b hb using fun k => N.cover _ (M.signed (l k))
  refine ⟨b,fun v => ?_⟩
  rw [SignedCover.decode,one_smul,← hv]
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (((m : ℝ)⁻¹ • ∑ k, M.atom (l k)) v) _) ?_
  exact add_le_add (empirical_difference hm (fun k => N.word (b k))
    (fun k => M.atom (l k)) hb v) (hl v)

theorem SignedCover.round (hu : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1)
    (hm : 0 < m) (he : 0 < η) (he' : η ≤ 4)
    (hs : 32 * log (4 * Fintype.card V) ≤ (m : ℝ) * η^2)
    (hH : 0 < H) {a : V → ℂ} (ha : WaveCost U H a) :
    ∃ b : Fin m → T, ∀ v, ‖N.decode H b v - a v‖ ≤ H * (ρ + 2 * η) := by
  have hn := ha.scale H⁻¹
  rw [abs_of_pos (inv_pos.mpr hH),inv_mul_cancel₀ hH.ne'] at hn
  obtain ⟨b,hb⟩ := N.round_unit hu hm he he' hs hn
  refine ⟨b,fun v => ?_⟩
  have heq : N.decode H b v - a v = H • (N.decode 1 b v - (H⁻¹ • a) v) := by
    simp only [SignedCover.decode,one_smul,smul_sub,Pi.smul_apply]
    rw [← mul_smul H H⁻¹,mul_inv_cancel₀ hH.ne',one_smul]
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos hH]
  exact mul_le_mul_of_nonneg_left (hb v) hH.le

end SarnakK.PrimeTransfer
