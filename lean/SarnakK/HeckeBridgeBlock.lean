module

public import SarnakK.HeckeBridgeDiscrepancy
public import SarnakK.HeckeBridgeTransfer
public import SarnakK.HeckeBridgeResidues
public import SarnakK.HeckeBridgeMesh

/-!
# Harmonic mark discrepancies on blocks of algebraic integers

All interfaces refer to the actual prime elements and their principal
quotients. The ambient window need only be covered by the blocks.
The tests vanish outside it, so boundary blocks are allowed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField RecordFit
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {Ω V J : Type}
    [Fintype Ω] [Fintype V]
local notation "Test" => (𝓞 K → ℂ)

def blockSite (x : Ω → 𝓞 K) (v : V → 𝓞 K) (p : Ω × V) := x p.1 + v p.2

structure BlockCover (S : Finset (𝓞 K)) (x : Ω → 𝓞 K) (v : V → 𝓞 K) : Prop where
  inj : Function.Injective (blockSite x v)
  covers : ∀ n ∈ S, ∃ i j, x i + v j = n

def blockWave (x : Ω → 𝓞 K) (v : V → 𝓞 K) (F : Test) (i : Ω) (j : V) := F (x i + v j)

def harmonicWeight (x : Ω → 𝓞 K) (v : V → 𝓞 K) (i : Ω) (j : V) :=
  (normN (x i + v j))⁻¹

variable {S : Finset (𝓞 K)} {x : Ω → 𝓞 K} {v : V → 𝓞 K}

theorem BlockCover.reindex (h : BlockCover S x v) (F W : Test) (hf : ∀ n ∉ S, F n = 0)
    (m : Ω → V → ℝ) (hm : ∀ i j, W (x i + v j) = m i j) :
    harmonic S (fun n => W n - 1) F =
     ∑ i, fluctuation (m i) (fun j => harmonicWeight x v i j * F (x i + v j)) := by
  let B := Finset.univ.image (blockSite x v)
  have hs : S ⊆ B := by
    intro n hn
    obtain ⟨i,j,he⟩ := h.covers n hn
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,he⟩
  unfold harmonic
  refine (Finset.sum_subset hs (fun n _ hn => by simp [hf n hn])).trans ?_
  unfold B
  rw [Finset.sum_image h.inj.injOn,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [blockSite,harmonicWeight,hm,Complex.ofReal_sub,Complex.ofReal_one]
  ring

variable [Fintype J] [Nonempty J]
variable {P Q : Finset (𝓞 K)}
    [∀ p, Fintype (𝓞 K ⧸ principalRow P p)]
    [∀ q, Fintype (𝓞 K ⧸ principalRow Q q)]

set_option maxHeartbeats 2000000 in
theorem BlockCover.discrepancy (h : BlockCover S x v) (hv : Function.Injective v)
    (hp : P.Nonempty) (hq : Q.Nonempty)
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p : ↥P, ∀ i j, Ideal.absNorm (Ideal.span {v i - v j}) <
      Ideal.absNorm (principalRow P p))
    (hd' : ∀ q : ↥Q, ∀ i j, Ideal.absNorm (Ideal.span {v i - v j}) <
      Ideal.absNorm (principalRow Q q))
    {b ε δ η C : ℝ} (hb : 1 ≤ b)
    (hb₁ : (realMass P)⁻¹ ≤ b) (hb₂ : (realMass Q)⁻¹ ≤ b)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hnet : Real.log (2 * (Fintype.card (J × J) : ℝ)) * b^3 ≤
      bandAllowance ε * Fintype.card V)
    (w : Ω → ℝ)
    (hw : BlockSample w (fun i => (bandStart P (x i),bandStart Q (x i))) C)
    (hfr : ∀ i j, ‖harmonicWeight x v i j - (w i : ℂ)‖ ≤ w i * η)
    (f : J → V → ℂ) (hf : ∀ k j, ‖f k j‖ ≤ 1)
    (X Y : Test) (hx : ∀ n, ‖X n‖ ≤ 1) (hy : ∀ n, ‖Y n‖ ≤ 1)
    (hout : ∀ n ∉ S, X n = 0)
    (hX : waveMesh f (blockWave x v X) δ) (hY : waveMesh f (blockWave x v Y) δ) :
    let F := fun n => X n * conj (Y n)
    let L := C * ((ε + 2*(η+2*δ)) * Fintype.card V)
    twoMarkError S P Q F ≤ L ∧ oneMarkError S P F ≤ L ∧ oneMarkError S Q F ≤ L := by
  intro F L
  have hF (n : 𝓞 K) (hn : n ∉ S) : F n = 0 := by simp [F,hout n hn]
  have hmesh := pair_mesh hf (fun i j => hx (x i + v j)) (fun i j => hy (x i + v j))
    hX hY hw.nonneg (harmonicWeight x v) hfr
  obtain ⟨R,t,hr⟩ := band_rate hb hε hnet
  let m (T : Finset (𝓞 K)) [∀ p, Fintype (𝓞 K ⧸ principalRow T p)] (i : Ω) :=
    localMark (bandSite T v) (fun p => primeWeight T p.val) (bandStart T (x i))
  have hm (T : Finset (𝓞 K)) [∀ p, Fintype (𝓞 K ⧸ principalRow T p)] (i : Ω) (j : V) :
      orderedMass T 1 (x i + v j) = m T i j := band_model v j (x i)
  have hm' (i : Ω) (j : V) :
      orderedMass P 1 (x i + v j) * orderedMass Q 1 (x i + v j) =
        ((m P i j * m Q i j : ℝ) : ℂ) := by rw [hm,hm,Complex.ofReal_mul]
  unfold twoMarkError oneMarkError
  rw [h.reindex _ _ hF (fun i j => m P i j * m Q i j) hm',
    h.reindex _ _ hF (m P) (hm P),h.reindex _ _ hF (m Q) (hm Q)]
  exact hr.transfer (short_band v hv hp hP hd) (short_band v hv hq hQ hd') hb₁ hb₂
    (pairRecord f) (pairRecord_unit hf) w (fun i => bandStart P (x i))
    (fun i => bandStart Q (x i)) hw _ (by positivity) hmesh

end SarnakK.PrimeTransfer
