module

public import SarnakK.RaisingBridgeTileLabel
public import SarnakK.RaisingBridgeTupleSample
public import SarnakK.RaisingBridgeGraphSlide

/-!
# Summing over lower tiles after opening the secondary labels
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Ordered
open scoped ComplexConjugate

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k h H c J Q : ℕ}
    {A : BallSupply K} {B L X Y C δ η θ : ℝ} {Z P : Finset (𝓞 K)}
    {F : ↥Z → 𝓞 K → ℂ} {b : 𝓞 K → ℝ}

omit [NumberField K] in
theorem BlockCover.counting {Ω V : Type} [Fintype Ω] [Fintype V]
    {T : Finset (𝓞 K)} {x : Ω → 𝓞 K} {v : V → 𝓞 K}
    (h : BlockCover T x v) (f : 𝓞 K → ℂ) (hf : ∀ n ∉ T, f n = 0) :
    (∑ n ∈ T, f n) = ∑ i, ∑ j, f (x i + v j) := by
  let U := Finset.univ.image (blockSite x v)
  have ht : T ⊆ U := by
    intro n hn
    obtain ⟨i,j,he⟩ := h.covers n hn
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,he⟩
  refine (Finset.sum_subset ht (fun n _ hn => hf n hn)).trans ?_
  unfold U
  rw [Finset.sum_image h.inj.injOn,Fintype.sum_prod_type]
  rfl

theorem SlideGeometry.sum_pair (g : SlideGeometry e B c) (ha : AffineStable S)
    (hQ : 0 < Q) (hH : 0 < H) (hh : Q*h ≤ H)
    (hs : SeparatedCentres Z (c*H)) (hf : ∀ z, LocalCut e S k H z.val (F z))
    (hb : LocalEnvelope e S k h P J b) {q p : 𝓞 K} (hq : q ∈ A.T Q) (hp : p ∈ A.T Q)
    {Ω : Type} [Fintype Ω] {T : Finset (𝓞 K)} {x : Ω → 𝓞 K}
    (ht : BlockCover T x (fun v : ↥(cube e h) => v.val))
    (hout : ∀ z, ∀ m ∉ T, F z (q*m) = 0) :
    (∑ z, ∑ y, edgeMarkError T P J (fun m => F z (q*m)) (fun m => F y (p*m))) ≤
      ∑ i, b (x i) := by
  let f (z y : ↥Z) (m) := (orderedMass P J m-1) * (F z (q*m) * conj (F y (p*m)))
  calc
    _ ≤ ∑ z, ∑ y, ∑ i, ‖∑ v : ↥(cube e h), f z y (x i + v.val)‖ := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => ?_
      change ‖∑ m ∈ T, f z y m‖ ≤ _
      rw [ht.counting _ (fun m hm => by simp [f,hout z m hm])]
      exact norm_sum_le _ _
    _ = ∑ i, ∑ z, ∑ y, ‖∑ v : ↥(cube e h), f z y (x i + v.val)‖ := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ↥Z)) (t := (Finset.univ : Finset Ω))]
    _ ≤ _ := Finset.sum_le_sum fun i _ => g.tile_error ha hQ hH hh hs hf hb hq hp (x i)

theorem SlideGeometry.sum_tiles (g : SlideGeometry e B c) (ha : AffineStable S)
    (hL : 0 < L) (hQ : 0 < Q) (hH : 0 < H) (hh : Q*h ≤ H)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (G : AnnulusGrid e (4*L) Y h C δ) (hY : (h:ℝ)*Y = X/Q)
    (hb : LocalEnvelope e S k h P J b)
    (havg : (∑ y : GridSet K (4*L) Y, b (gridStart h y)) ≤ θ*(h*Y)^dK) :
    MarkDeletion e S k H c L X θ P (A.T Q) J Q := by
  intro Z hz hs F hf
  have ht := G.block
  rw [hY] at ht havg
  rw [div_pow] at havg
  unfold totalMarkError
  calc
    _ ≤ ∑ _q : ↥(A.T Q), ∑ _p : ↥(A.T Q), θ*(X^dK/(Q:ℝ)^dK) := by
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ =>
        le_trans (g.sum_pair ha hQ hH hh hs hf hb q.property p.property ht ?_) havg
      intro z m hm
      apply (hf z).vanish (hgeom z.val (hz z.property))
      exact fun hn => hm (dyadic_mem_annulus_of_mul hQ hL (A.scaled Q _ q.property) hn)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      ring

theorem SlideGeometry.mark_deletion (g : SlideGeometry e B c) (ha : AffineStable S)
    (hL : 0 < L) (hQ : 0 < Q) (hH : 0 < H) (hh : Q*h ≤ H)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (G : AnnulusGrid e (4*L) Y h C δ) (hY : (h:ℝ)*Y = X/Q)
    [∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)]
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hi : Coprime P)
    (hd : ∀ p, (h:𝓞 K) ∉ principalRow P p)
    (hper : (Ideal.absNorm (period P J) : ℝ) ≤ Y)
    (henv : PeriodEnvelope e S k h P J (θ/(2*C)^dK)) :
    MarkDeletion e S k H c L X θ P (A.T Q) J Q := by
  obtain ⟨b,hb,havg⟩ := henv.grid G hp hi hd hper
  have hC := G.scale_pos.trans_le G.scale_upper
  rw [div_mul_cancel₀ _ (by positivity : (2*C)^dK ≠ 0)] at havg
  exact g.sum_tiles ha hL hQ hH hh hgeom G hY hb havg

end SarnakK.PrimeTransfer
