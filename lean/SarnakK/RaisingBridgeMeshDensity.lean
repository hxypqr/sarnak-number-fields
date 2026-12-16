module

public import SarnakK.RaisingBridgeJoint
public import SarnakK.RaisingBridgeTables
public import SarnakK.HeckeBridgeAnnulus

/-!
# Joint density for the actual annular grid

Passing from an address to the negative block start permutes every
residue alphabet when the mesh avoids each prime ideal. Packing can
therefore be applied to the smaller annulus of addresses.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem ProductDensity.relabel {X D : Type} [Fintype X] [Fintype D]
    {R : D → Type} [∀ d, Fintype (R d)] {μ : X → ℝ} {b : ∀ d, X → R d} {H : ℝ}
    (hd : ProductDensity μ b (uniformResidue R) H) (f : ∀ d, R d → R d)
    (hf : ∀ d, Function.Injective (f d)) :
    ProductDensity μ (fun d x => f d (b d x)) (uniformResidue R) H := by
  intro g hg h1
  refine hd (fun d r => g d (f d r)) (fun d r => hg d _) (fun d => ?_)
  let σ := Equiv.ofBijective (f d) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf d,rfl⟩)
  exact (Equiv.sum_comp σ (fun r => uniformResidue R d r * g d r)).trans (h1 d)

theorem distinct_prime_ideals {P : Finset (𝓞 K)}
    (hP : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P) :
    Pairwise (fun d j : ↥P => IsCoprime (Ideal.span {d.val}) (Ideal.span {j.val})) := by
  intro d j hd
  have h := hP d.val d.property
  have h' := hP j.val j.property
  exact prime_ideal_coprime (Ideal.isPrime_of_prime h) h.ne_zero (Ideal.isPrime_of_prime h')
    h'.ne_zero (fun he => hd (Subtype.ext (hi d.property j.property he)))

theorem grid_dilation {X : Type} [Fintype X] {P : Finset (𝓞 K)}
    [∀ d, Fintype (PrimeAlphabet P d)] {μ : X → ℝ} {H : ℝ}
    (v : X → 𝓞 K) (a : 𝓞 K)
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (ha : ∀ d : ↥P, a ∉ Ideal.span {d.val})
    (hd : ProductDensity μ (fun d : ↥P => fun x => latticeClass d.val (v x))
      (uniformResidue (PrimeAlphabet P)) H) :
    ProductDensity μ (fun d : ↥P => fun x => latticeClass d.val (-(a*v x)))
      (uniformResidue (PrimeAlphabet P)) H := by
  let f (d : ↥P) (u : PrimeAlphabet P d) := -(latticeClass d.val a * u)
  have hi (d : ↥P) : Function.Injective (f d) := by
    let _ := Ideal.isPrime_of_prime (hP d.val d.property)
    have hn : latticeClass d.val a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (ha d)
    intro x y h
    exact mul_left_cancel₀ hn (neg_injective h)
  simpa only [f,map_neg,map_mul] using hd.relabel f hi

set_option maxHeartbeats 290000 in
theorem eventual_grid_density (e : Coordinates K) {C : ℝ} (hC : 0 < C) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ Y : ℝ in atTop, ∀ {L δ : ℝ} {n : ℕ},
    AnnulusGrid e L Y n C δ → ∀ (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)],
    (∀ p ∈ P, Prime (Ideal.span {p})) →
    Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P →
    (∀ d : ↥P, (n : 𝓞 K) ∉ Ideal.span {d.val}) →
    (∏ d : ↥P, OrdinaryLaw.mass d.val) ≤ Y ^ dK →
    ProductDensity (fun x : GridSet K L Y => gridProb x)
      (fun d : ↥P => fun x => latticeClass d.val (-((n : 𝓞 K)*x.val)))
      (uniformResidue (PrimeAlphabet P)) H := by
  obtain ⟨c,hc,hpack⟩ := eventual_ideal_product_density e
  obtain ⟨t,ht⟩ := eventually_atTop.1 hpack
  refine ⟨(1+c)*(C*C^dK),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop t] with Y hY
  intro L δ n G P _ hP hi hn hs
  obtain ⟨a,N,hN,hN',hbox⟩ := G.box
  have hy := G.large
  have hN₀ := hy.trans_le hN
  have hdiam (x y : GridSet K L Y) (i : Fin dK) : |(e (x.val - y.val) i : ℝ)| ≤ N := by
    obtain ⟨v,hv,hx⟩ := Finset.mem_image.mp (hbox x.property)
    obtain ⟨w,hw,hy⟩ := Finset.mem_image.mp (hbox y.property)
    rw [← hx,← hy,add_sub_add_left_eq_sub]
    have h := neg_cube_diameter e (⟨w,hw⟩ : ↥(cube e N)) ⟨v,hv⟩ i
    simpa only [neg_sub_neg] using h
  have hw (x : GridSet K L Y) : gridProb x ≤ C*C^dK / (N : ℝ)^dK := by
    refine (G.prob_le x).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN₀.le hN' _) hC.le).trans ?_
    rw [mul_pow,mul_assoc]
  have hd := ht (N : ℝ) (hY.trans hN) (fun x : GridSet K L Y => x.val)
    Subtype.val_injective hdiam (fun d : ↥P => Ideal.span {d.val})
    (fun x : GridSet K L Y => gridProb x)
    (fun d => (hP d.val d.property).ne_zero) (distinct_prime_ideals hP hi)
    (M := C*C^dK) (by positivity) hw (hs.trans (pow_le_pow_left₀ hy.le hN _))
  exact grid_dilation (X := GridSet K L Y) (P := P) (μ := fun x => gridProb x)
    (H := (1+c)*(C*C^dK)) (fun x => x.val) (n : 𝓞 K) hP hn hd

end SarnakK.PrimeTransfer
