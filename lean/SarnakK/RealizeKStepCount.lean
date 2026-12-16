module

public import SarnakK.RealizeKStepEvaluation

/-!
# Many biased additive quadruples of integer test words

The fourth shift is determined by the other three, so the natural
counting scale is the cube of the interval length.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Step

variable {N : ℕ} {H : Finset (G N)} {w : G N → ℤ → ℂ} {f : ℤ → ℝ}
  {δ ε τ : ℝ}

def biased (N : ℕ) (A : Finset ℤ) (W : ℤ → ℤ → ℂ) (τ : ℝ) :=
  (A ×ˢ A ×ˢ A).filter fun p => p.2.1 + p.2.2 - p.1 ∈ A ∧ τ ≤ pattern W N p

def decode (N : ℕ) (t : ℤ × ℤ × ℤ) : G N × G N × G N :=
  (modMap N t.2.1 - modMap N t.1,modMap N t.2.2 - modMap N t.1,modMap N t.1)

theorem Active.decode_triple {d k h x : G N} (a : Active H d k h x)
    (hv : ∀ t ∈ H, valid t) : decode N (triple (d,k,h)) = (d,k,h) := by
  simp only [decode,triple,(shift_valid (hv _ a.i)).2,(shift_valid (hv _ a.j)).2,
    (shift_valid (hv _ a.l)).2,add_sub_cancel_left]

variable [NeZero N]

def triples (H : Finset (G N)) (w : G N → ℤ → ℂ) (τ : ℝ) :=
  Finset.univ.filter fun p => τ ≤ Derivative.bias (mask H w) p

theorem triples_card (hv : ∀ t ∈ H, valid t) (ht : 0 < τ) :
    (triples H w τ).card ≤ (biased N (H.image shift) (w ∘ modMap N) τ).card := by
  have hd (p) (hp : p ∈ triples H w τ) : decode N (triple p) = p := by
    obtain ⟨d,k,h⟩ := p
    obtain ⟨x,hx⟩ := active_of_bias (ht.trans_le (Finset.mem_filter.mp hp).2)
    exact hx.decode_triple hv
  apply Finset.card_le_card_of_injOn triple
  · rintro ⟨d,k,h⟩ hp
    have hb : τ ≤ Derivative.bias (mask H w) (d,k,h) := (Finset.mem_filter.mp hp).2
    obtain ⟨x,a⟩ := active_of_bias (ht.trans_le hb)
    have hs (t) (hh : t ∈ H) := Finset.mem_image_of_mem shift hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs _ a.i,
      Finset.mem_product.mpr ⟨hs _ a.j,hs _ a.l⟩⟩,?_,?_⟩
    · exact a.relation ▸ hs _ a.m
    rw [integer_bias hv (ht.trans_le hb)] at hb
    linarith
  intro p hp q hq he
  exact (hd p hp).symm.trans ((congrArg (decode N) he).trans (hd q hq))

def biasThreshold (δ ε : ℝ) := (δ*(ε/2)^2)^4/2

theorem biasThreshold_pos (hd : 0 < δ) (he : 0 < ε) : 0 < biasThreshold δ ε := by
  unfold biasThreshold
  positivity

theorem Family.many_quadruples (F : Family N f δ ε H w)
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1) (hd : 0 < δ) (he : 0 < ε) :
    biasThreshold δ ε * (N:ℝ)^3 ≤
      ((biased N (H.image shift) (w ∘ modMap N) (biasThreshold δ ε)).card:ℝ) := by
  have hh : biasThreshold δ ε * Fintype.card (G N × G N × G N) ≤
      ((triples H w (biasThreshold δ ε)).card:ℝ) :=
    Derivative.many_biased (cyclic_bound hf) F.mask_bound hd (half_pos he)
      F.many (fun _ h => F.mask_large h)
  have ht := biasThreshold_pos hd he
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    (hh.trans (Nat.cast_le.mpr (triples_card F.valid ht)))
  simp only [Fintype.card_prod,G,ZMod.card,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (2*(N:ℝ)) * (2*N * (2*N)) = (2*N)^3 by ring]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 3

end SarnakK.Hecke.CoordinateInverse.Step
