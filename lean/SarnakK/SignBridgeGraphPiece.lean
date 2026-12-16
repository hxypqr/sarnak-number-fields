module

public import SarnakK.SignBridgeGraphReindex
public import SarnakK.RaisingBridgeArchWitness

/-!
# Rewriting centred periodic windows as the local words of the graph inequality
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {ι : Type} {x : ι → 𝓞 K}
  {I : ι → Set (𝓞 K)} {L X B c : ℝ} {H k : ℕ}

def piece (I : ι → Set (𝓞 K)) (ψ F : ι → 𝓞 K → ℂ) (i : ι) (n : 𝓞 K) :=
  if n ∈ I i then ψ i n * F i n else 0

theorem piece_cut (W : CutWindows e x I L X H B c k) (hB : 0 ≤ B) (hH : 0 < H)
    {S : Set (𝓞 K → ℂ)} {ψ F : ι → 𝓞 K → ℂ} (i : ι)
    (hf : (fun n => ψ i n * F i n) ∈ S) :
    LocalCut e S k (enlargement B*H) (x i + centredOffset e (B*H)) (piece I ψ F i) := by
  refine ⟨?_,?_⟩
  · obtain ⟨q,hq⟩ := W.region i
    refine ⟨_,hf,q,?_⟩
    intro n
    simp only [piece,hq]
  intro n hn
  exact offset_cube e hB hH (W.sites i n (by by_contra h; exact hn (ite_eq_right h)))

theorem piece_total [Fintype ι] (I : ι → Set (𝓞 K)) (L X : ℝ)
    (f : 𝓞 K → ℂ) (ψ F : ι → 𝓞 K → ℂ)
    (hI : ∀ i, I i ⊆ ↑(annulus K (2*L) X))
    (hI' : ∀ i, I i ⊆ ↑(annulus K (2*(2*L)) X)) :
    windowTotal I L X f ψ F =
      ∑ i, ‖∑ n ∈ annulus K (2*(2*L)) X, f n * piece I ψ F i n‖ := by
  refine Finset.sum_congr rfl fun i _ => congrArg norm ?_
  have he : (annulus K (2*L) X).filter (fun n => n ∈ I i) =
      (annulus K (2*(2*L)) X).filter (fun n => n ∈ I i) := by
    ext n
    exact ⟨fun hn => Finset.mem_filter.mpr ⟨hI' i (Finset.mem_filter.mp hn).2,
      (Finset.mem_filter.mp hn).2⟩,fun hn => Finset.mem_filter.mpr
      ⟨hI i (Finset.mem_filter.mp hn).2,(Finset.mem_filter.mp hn).2⟩⟩
  rw [he,Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n ∈ I i <;> simp [piece,hn,mul_assoc]

theorem piece_inside (W : CutWindows e x I L X H B c k) (hB : 0 ≤ B) (hH : 0 < H)
    (hi : ∀ z ∈ annulus K L X, ∀ n, n-z ∈ centredBox e (B*H) → n ∈ annulus K (2*L) X)
    (hc : ∀ z ∈ annulus K (2*L) X, ∀ v ∈ cube e (enlargement B*H),
      z+v ∈ annulus K (2*(2*L)) X) :
    (∀ i, x i + centredOffset e (B*H) ∈ annulus K (2*L) X) ∧
      (∀ i, I i ⊆ ↑(annulus K (2*L) X)) ∧ (∀ i, I i ⊆ ↑(annulus K (2*(2*L)) X)) := by
  have h (i) := hi _ (W.centre i) (x i + centredOffset e (B*H))
    (by rw [add_sub_cancel_left]; exact offset_mem e _)
  refine ⟨h,fun i n hn => hi _ (W.centre i) n (W.sites _ n hn),?_⟩
  intro i n hn
  change n ∈ annulus K (2*(2*L)) X
  simpa only [add_sub_cancel] using hc _ (h i) _ (offset_cube e hB hH (W.sites i n hn))

end SarnakK.PrimeTransfer.MarkGraph
