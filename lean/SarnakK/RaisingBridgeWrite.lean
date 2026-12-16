module

public import SarnakK.RaisingBridgeGrid

/-!
# Writing conditional means on the sampled blocks

Disjointness reassembles the finite words into a test on the integer
ring. Outside the sampled blocks the extension is zero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype V]
    {p : X → ℝ} {s δ : ℝ} (G : HarmonicGrid K V p s δ)

def HarmonicGrid.write (a : X → V → ℂ) (n : 𝓞 K) : ℂ :=
  if h : ∃ i : X × V, G.site i.1 i.2 = n then a h.choose.1 h.choose.2 else 0

theorem HarmonicGrid.read_write (a : X → V → ℂ) : G.read (G.write a) = a := by
  funext x v
  have h : ∃ i : X × V, G.site i.1 i.2 = G.site x v := ⟨(x,v),rfl⟩
  have he : h.choose = (x,v) := G.inj h.choose_spec
  rw [HarmonicGrid.read,HarmonicGrid.write,dite_eq_left h,he]

theorem HarmonicGrid.write_covered (a : X → V → ℂ) : G.covers (G.write a) := by
  intro n hn
  unfold HarmonicGrid.write at hn
  split at hn
  · rename_i h
    exact ⟨h.choose.1,h.choose.2,h.choose_spec⟩
  exact (hn rfl).elim

theorem HarmonicGrid.write_bound (a : X → V → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x v, ‖a x v‖ ≤ B) (n : 𝓞 K) : ‖G.write a n‖ ≤ B := by
  unfold HarmonicGrid.write
  split
  · exact hb _ _
  simpa using hB

theorem HarmonicGrid.write_supported {S : Finset (𝓞 K)}
    (h : ∀ x v, G.site x v ∈ S) (a : X → V → ℂ) (n : 𝓞 K) (hn : n ∉ S) :
    G.write a n = 0 := by
  by_contra he
  obtain ⟨x,v,rfl⟩ := G.write_covered a n he
  exact hn (h x v)

theorem HarmonicGrid.restore_uniform [Fintype X] [Nonempty V] (hp : ∀ x, 0 < p x)
    (h1 : ∑ x, p x = 1) (a b : 𝓞 K → ℂ) (hb : G.covers b) {B : ℝ}
    (hba : ∀ x v, ‖G.read a x v‖ ≤ B) (hbb : ∀ x v, ‖G.read b x v‖ ≤ B) :
    |testCross a b - s * ∑ x, p x * blockCross (G.read a x) (G.read b x)| ≤ δ * s * B^2 := by
  refine G.restore hp h1 a b hb fun x => ?_
  calc
    _ ≤ ∑ _v : V, B^2 := Finset.sum_le_sum fun v _ => by
      rw [sq]
      exact mul_le_mul (hba x v) (hbb x v) (norm_nonneg _) ((norm_nonneg _).trans (hba x v))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

end SarnakK.PrimeTransfer
