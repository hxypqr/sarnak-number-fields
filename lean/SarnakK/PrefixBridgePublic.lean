module

public import SarnakK.PrefixBridgeCount
public import SarnakK.Transversal
public import SarnakK.PrefixBridgeAlign
public import SarnakK.BallCodes

/-!
# Public modulus of the aligned row reconstruction

Use the intersection of the seed, prefix and alignment ideals. It
resolves all three residues and is coprime to the top primes even
when the alignment modulus shares factors with the other periods.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory CellLaw Hecke PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def prefixPublic (c r : Ideal (𝓞 K)) (n : ℕ) : Ideal (𝓞 K) :=
  c ⊓ r ⊓ Ideal.span {((2^n : ℕ) : 𝓞 K)}

variable {c r p : Ideal (𝓞 K)} {n : ℕ}

omit [NumberField K] in
theorem prefix_inf_ne (hc : c ≠ ⊥) (hr : r ≠ ⊥) : c ⊓ r ≠ ⊥ :=
  fun h => (mul_ne_zero hc hr) (bot_unique (Ideal.mul_le_inf.trans h.le))

omit [NumberField K] in
theorem prefix_inf_coprime (hc : IsCoprime c p) (hr : IsCoprime r p) :
    IsCoprime (c ⊓ r) p := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Ideal.isCoprime_iff_exists.mp (hc.mul_left hr)
  exact Ideal.isCoprime_iff_exists.mpr ⟨x,Ideal.mul_le_inf hx,y,hy,hxy⟩

theorem prefix_dyadic_ne (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Ideal.span ({((2^n : ℕ) : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (show (2:ℕ)^n ≠ 0 by positivity))

theorem prefixPublic_ne (hc : c ≠ ⊥) (hr : r ≠ ⊥) (n : ℕ) : prefixPublic c r n ≠ ⊥ :=
  prefix_inf_ne (prefix_inf_ne hc hr) (prefix_dyadic_ne K n)

omit [NumberField K] in
theorem prefixPublic_start : prefixPublic c r n ≤ c := inf_le_left.trans inf_le_left

omit [NumberField K] in
theorem prefixPublic_cells : prefixPublic c r n ≤ r := inf_le_left.trans inf_le_right

omit [NumberField K] in
theorem prefixPublic_align : prefixPublic c r n ≤ Ideal.span {((2^n : ℕ) : 𝓞 K)} := inf_le_right

theorem prefixPublic_across (hc : IsCoprime c p) (hr : IsCoprime r p) (hp : p.IsPrime)
    (hs : 2 ^ Module.finrank ℚ K < Ideal.absNorm p) (n : ℕ) :
    IsCoprime (prefixPublic c r n) p :=
  prefix_inf_coprime (prefix_inf_coprime hc hr) (dyadic_prime_coprime n hp hs)

theorem prefixPublic_cost (hc : c ≠ ⊥) (hr : r ≠ ⊥) {Z H B : ℝ}
    (hz : 1 ≤ Z) (hh : 1 ≤ H) (hb : 0 < B)
    (hn : ((2^n : ℕ) : ℝ)^Module.finrank ℚ K ≤ B*(Z*H)) :
    Real.log (Ideal.absNorm (prefixPublic c r n)) ≤
      Real.log (Ideal.absNorm c) + Real.log (Ideal.absNorm r) +
        (2*B+1)*Real.log (2*Z*H) :=
  (prefix_log_intersection (prefix_inf_ne hc hr) (prefix_dyadic_ne K n)).trans
    (add_le_add (prefix_log_intersection hc hr) (prefix_alignment_log (by positivity) hz hh hb hn))

local notation "Y" => TimedOrbit K
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A₀ : BallSupply K} (L : UpperBox e Ω R U A₀)

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} (F : PrefixFrame P m)
    [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]

def PrefixFrame.publicWeight (n : ℕ) (j : ∀ s, J s) :
    (𝓞 K ⧸ prefixPublic F.c (⨅ t, P t) n) → ℝ :=
  prefixUpperWeight prefixPublic_start prefixPublic_cells F.W (prefixCellWeight P (iInf_le P) j)

abbrev PrefixFrame.topData (F : PrefixFrame P m) (L : UpperBox e Ω R U A₀)
    (N k n : ℕ) (j : ∀ s, J s) (D : Type) (δ ε : ℝ) : Type :=
  letI := A₀.single N
  PrefixFitData e (L.law (3*N*k) : Measure Y) (A₀.T N)
    (Subtype.val : ↥(cube e (2^n)) → 𝓞 K) (F.publicWeight n j)
    (prefixPublic_ne F.hc F.period_ne n) (fun i => (A₀.bounds N i.val i.property).1.ne_zero)
    D δ ε

set_option maxHeartbeats 1800000 in
theorem PrefixFrame.choose_data_word {D : Type} [Fintype D] [Nonempty D] {N k n : ℕ}
    [Nonempty ↥(A₀.T N)] (hR : Tendsto R (U : Filter ℕ) atTop)
    (hc : ∀ p ∈ A₀.T N, IsCoprime F.c (Ideal.span {p}))
    (hr : ∀ p ∈ A₀.T N, IsCoprime (⨅ t, P t) (Ideal.span {p}))
    (hs : (2 : ℝ)^dK < 3/4 * (N : ℝ)^dK)
    {δ ε : ℝ} (j : ∀ s, J s) (G : F.topData L N k n j D δ ε) :
    ∃ B : PrefixAligned e, B.H = 2^n ∧
      B.cost = Real.log (Ideal.absNorm (prefixPublic F.c (⨅ t, P t) n)) +
        Real.log (Fintype.card D) ∧
      (∫ y, markedError e (A₀.T N)
        (fun z => F.W (readIdeal e F.c F.hc z.2) *
          prefixCellWeight P (iInf_le P) j (readIdeal e _ F.period_ne z.2))
        B.word (prediction (L.law (3*N*k)) 0) y
          ∂(L.law (3*N*k) : Measure Y)) ≤
      (L.law (3*N*k) : Measure Y).real Set.univ * (δ+ε) := by
  let _ := A₀.single N
  have hq := prefixPublic_ne F.hc F.period_ne n
  let _ := @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff _).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hq))
  have hp := principal_primes_coprime (A₀.T N) (fun p h => (A₀.bounds N p h).1) (A₀.inj N)
  have hn (i : ↥(A₀.T N)) : principalRow (A₀.T N) i ≠ ⊥ :=
    (A₀.bounds N i.val i.property).1.ne_zero
  have hcop (i : ↥(A₀.T N)) :
      IsCoprime (prefixPublic F.c (⨅ t, P t) n) (principalRow (A₀.T N) i) := by
    have hi := A₀.bounds N i.val i.property
    refine prefixPublic_across (hc _ i.property) (hr _ i.property)
      (Ideal.isPrime_of_prime hi.1) ?_ n
    exact_mod_cast hs.trans_le hi.2.1
  exact (L.samples (3*N*k)).choose_prefix_word (L.stationary hR _) hq hn hcop hp
    (by positivity : 0 < (2:ℕ)^n) prefixPublic_align F.hc F.period_ne
    prefixPublic_start prefixPublic_cells F.W (prefixCellWeight P (iInf_le P) j)
    F.keep (prefixCellWeight_nonneg P (iInf_le P) j) G

end SarnakK.OrdinaryLaw
