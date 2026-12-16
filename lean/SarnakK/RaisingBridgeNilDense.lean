module

public import SarnakK.RaisingBridgeNilStart

/-!
# A significant polynomial family from the initial dense graph

At each source there is at most one target with a given prime label.
Graph density therefore gives a lower bound for the number of centres,
independent of the number of labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Overlap Hecke

variable {e : Coordinates K} {T : Finset Letter} {d : Grades}
    {k r s D H N Q : ℕ} {L X θ β c : ℝ} {f : 𝓞 K → ℂ}
    {Z : Finset (𝓞 K)} {F : ↥Z → 𝓞 K → ℂ} {A : BallSupply K}

theorem LetterBounds.of_correlations (h : LetterBounds T d r s D)
    (hD : 0 < D) (hk : k+2*dK ≤ D)
    (hz : Z ⊆ annulus K L X)
    (hs : ∀ i j : ↥Z, i ≠ j → ∃ l, c*H ≤ |(e (i.val-j.val) l : ℝ)|)
    (hf : ∀ z, LocalCut e (weightedWaves e T d) k H z.val (F z))
    (ht : X^dK/(D:ℝ) ≤ ∑ z, ‖∑ n ∈ annulus K (2*L) X, f n * F z n‖) :
    NilFamily e f L X H 1 c r s D := by
  choose I hi hbox a ha g hg he using fun z => h.local_atom (hf z)
  refine ⟨↥Z,inferInstance,Subtype.val,I,k+2*dK,hk,⟨fun z => hz z.property,hs,hi,hbox⟩,
    fun z _ => a z,g,?_,hg,ht.trans_eq ?_⟩
  · exact fun z => ⟨fun _ => (ha z).le,1,by decide,hD,fun _ _ _ => rfl⟩
  unfold windowTotal
  refine Finset.sum_congr rfl fun z _ => congrArg norm ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [he z]
  split <;> ring

theorem LetterBounds.mono {E : ℕ} (h : LetterBounds T d r s D) (he : D ≤ E) :
    LetterBounds T d r s E := by
  refine ⟨h.dim,h.grades,?_⟩
  intro b hb
  obtain ⟨M,hM⟩ := h.size _ hb
  exact ⟨M,hM.mono le_rfl he⟩

theorem LetterBounds.of_dense (h : LetterBounds T d r s D)
    (g : SlideGeometry e β N)
    (hc : ∀ {H N : ℕ}, 0 < H → 0 < N → ∀ {Z : Finset (𝓞 K)},
      SeparatedCentres Z (N*H) →
      ∀ i j : ↥Z, i ≠ j → ∃ l, c*H ≤ |(e (i.val-j.val) l : ℝ)|)
    (hx : 0 < X) (hQ : 0 < Q) (hh : Q ≤ H) (hθ : 0 < θ)
    (hD : 0 < D) (hk : k+2*dK ≤ D) (ht : (θ⁻¹)^2 ≤ D)
    (hd : DenseOverlaps e (weightedWaves e T d) k H N L X θ f (A.T Q) Q) :
    NilFamily e f L X H 1 c r s D := by
  obtain ⟨Z,hz,hs,F,hf,hcorr,hgraph⟩ := hd
  have hu := g.unique (T := annulus K (4*L) (X/Q)) (w := 1) hQ hh hs hf A
  have hg := target_count hu (A.T Q) (fun a => a.2.property)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hg
  have he : θ*X^dK < Z.card*(H:ℝ)^dK := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ((A.T Q).card:ℝ))
    refine hgraph.trans_le ?_
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans hg))
      (by positivity)) ?_
    rw [Nat.cast_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  refine h.of_correlations hD hk hz (hc (hQ.trans_le hh) g.spacing hs) hf ?_
  calc
    _ ≤ X^dK/(θ⁻¹)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) ht
    _ = θ*(θ*X^dK) := by rw [inv_pow,div_inv_eq_mul]; ring
    _ ≤ θ*(Z.card*(H:ℝ)^dK) := mul_le_mul_of_nonneg_left he.le hθ.le
    _ = ∑ _ : ↥Z, θ*(H:ℝ)^dK := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun z _ => hcorr z

end SarnakK.PrimeTransfer
