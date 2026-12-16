module

public import SarnakK.PrefixBridgeSlice
public import SarnakK.PrefixBridgeSmooth
public import SarnakK.PrefixBridgePublic
public import SarnakK.RowBridgeVerified

/-!
# Entropy rows for the actual sliced dictionaries

A single norm cutoff suffices for the public residue, the suffix
labels and the sampled top primes. The two geometric links are
constructed before estimating the price of the lower dictionary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory CellLaw Metric Hecke PrimeTransfer RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
theorem prefixPublic_smooth {c r : Ideal (𝓞 K)} {X : ℝ} (hc : PrefixSmooth c X)
    (hr : PrefixSmooth r X) (hx : (2 : ℝ)^dK ≤ X) (n : ℕ) :
    PrefixSmooth (prefixPublic c r n) X := by
  refine (hc.inf hr).inf ?_
  intro p hp hd
  by_contra! h
  have hs : 2^dK < Ideal.absNorm p := by exact_mod_cast hx.trans_lt h
  exact hp.not_isUnit ((dyadic_prime_coprime n (Ideal.isPrime_of_prime hp) hs).symm.isUnit_of_dvd hd)

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A₀ : BallSupply K}
    {N : ℕ} {A : RowAnalysis e} {S : EntropySlots K} {b : S.Tuple}
    {lo up : EntropyState e R U} {ε : ℝ}

set_option maxHeartbeats 1600000 in
theorem RowChecks.prefix_coprime (s : RowChecks A S b lo up (A₀.T N) ε)
    (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    (hN : 0 < N) (hH : 2 ≤ s.H)
    (hY : s.Y = (N : ℝ)^dK / 2) (hZ : s.Z ≤ 2 * (N : ℝ)^dK)
    {q : Ideal (𝓞 K)} (hq : PrefixSmooth q ((s.H : ℝ)^3)) :
    (∀ l, IsCoprime q (chosenIdeals S.ideals b l)) ∧
      (∀ t, IsCoprime q (principalRow (A₀.T N) t)) ∧
      (∀ l t, IsCoprime (chosenIdeals S.ideals b l) (principalRow (A₀.T N) t)) := by
  have hz : 0 < (N : ℝ)^dK := by positivity
  have ht (t : ↥(A₀.T N)) : (N : ℝ)^dK / 2 <
      (Ideal.absNorm (principalRow (A₀.T N) t) : ℝ) :=
    (show (N : ℝ)^dK / 2 < 3/4 * (N : ℝ)^dK by linarith).trans_le
      (A₀.bounds N t.val t.property).2.1
  have hn (l) := S.ne (chooseLabel b l)
  refine ⟨fun l => hq.across (Ideal.prime_of_isPrime (hn l) (s.slots l)) ?_,?_,?_⟩
  · exact_mod_cast s.cutoff l
  · exact fun t => hq.across (A₀.bounds N t.val t.property).1
      (s.bound.trans_lt (hY.le.trans_lt (ht t)))
  · intro l t
    have hh : (2 : ℝ) ≤ s.H := by exact_mod_cast hH
    have hd : (4 : ℝ) ≤ (s.H : ℝ)^12 :=
      (by norm_num : (4 : ℝ) ≤ 2^12).trans (pow_le_pow_left₀ (by norm_num) hh _)
    have hb : s.Z / (s.H : ℝ)^12 ≤ (N : ℝ)^dK / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hZ,mul_le_mul_of_nonneg_left hd hz.le]
    have hl := label_norm_budget (chosenIdeals S.ideals b) (chosenIdeals_coprime S.ideals hp b)
      (by linarith : (1:ℝ) ≤ s.H) s.label_lo s.high s.count l
    exact (prefixSmooth_of_norm (hn l) (hl.trans hb)).across
      (A₀.bounds N t.val t.property).1 (ht t)

variable (L : UpperBox e Ω R U A₀)
    {H G : EntropyHistory e R U} {F : EntropyLayout H G} {i : H.Index} {j : F.slots.Tuple}
    {ξ ζ : ℝ} {V : EntropySlice (H.state i) ξ}
    {W : EntropySlice (G.state (F.suffix.join (i,F.index j))) ζ}
    {q k n : ℕ} {X : ℝ}

local notation "p₀" => chosenIdeals F.slots.ideals j

set_option maxHeartbeats 4200000 in
theorem RowChecks.prefix_rows {T : Finset (𝓞 K)} [∀ t, Fintype (𝓞 K ⧸ principalRow T t)]
    (hT : T = A₀.T N)
    (s : RowChecks A F.slots j V.state W.state T ε)
    (Q : EntropyPublic V.state)
    (hp : Pairwise (fun k l => IsCoprime (F.slots.ideals k) (F.slots.ideals l)))
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hN : 0 < N) (hk : 0 < k) (hn : 0 < n) (hx : 1 ≤ X)
    (hq : X ≤ (q : ℝ)^dK) (hQ : (q : ℝ)^dK ≤ 2^dK * X)
    (hs : (N : ℝ)^dK * X ≤ (n : ℝ)^dK) (hs' : (n : ℝ)^dK ≤ 2^dK * ((N : ℝ)^dK * X))
    (hH : 2 ≤ s.H) (hY : s.Y = (N : ℝ)^dK / 2) (hZ : s.Z ≤ 2 * (N : ℝ)^dK)
    (hsmooth : PrefixSmooth Q.q ((s.H : ℝ)^3))
    (hgen : ∀ l, ∃ x : 𝓞 K, Ideal.span {x} = p₀ l)
    (hlo : V.inner = L.prefixWindow hR (Nat.mul_pos (prefixPadding_pos e) hk)
      (prefix_centre_nonempty e ((prefixPadding e : ℝ)*q)))
    (hup : W.inner = L.prefixWindow hR (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hN) hk)
      (s := cube e n) (by rw [← Finset.card_pos,card_cube]; positivity))
    (a : EntropyWord V.state) :
    ∃ B : EntropyRows F i j V W Q T (prefixRowPrice dK (prefixPadding e)),
      B.scale.price (Fintype.card (↥a.words × ↥a.words)) (Fintype.card V.state.V) ≤
        36000 * A.C * ε := by
  subst T
  choose r hr using hgen
  obtain ⟨h₁,h₂,h₃⟩ := s.prefix_coprime hp hN hH hY hZ hsmooth
  have hc := chosenIdeals_coprime F.slots.ideals hp j
  have hlinks : Nonempty ((∀ d, RowLink e W.inner.region V.inner.region
      W.inner.law V.inner.law W.inner.site V.inner.site
      (prefixRowPrice dK (prefixPadding e)) (rowModulus p₀ d)) ×
      (∀ t, RowLink e W.inner.region V.inner.region
      W.inner.law V.inner.law W.inner.site V.inner.site
      (prefixRowPrice dK (prefixPadding e)) (principalRow (A₀.T N) t))) := by
    rw [hlo,hup]
    refine L.prefix_links hR hN hk hx hq hQ hs hs' p₀ hc r hr ?_
    intro d
    rw [← Nat.cast_prod,← map_prod,← rowModulus_product p₀ hc]
    exact ⟨hY.ge.trans (s.low d),(s.high d).trans hZ⟩
  obtain ⟨⟨c,p⟩⟩ := hlinks
  exact s.rows hp h₁ h₂ h₃ c p a

end SarnakK.OrdinaryLaw
