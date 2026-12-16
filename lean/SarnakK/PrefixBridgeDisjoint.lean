module

public import SarnakK.PrefixBridgeBands
public import SarnakK.PrefixBridgeSmooth
public import SarnakK.LawEntropyResolved

/-!
# Fresh residues for every lower history

The period of a lower history divides the seed period times the
prefix-cell period. No suffix label or candidate top prime can
divide it, by the common cutoff on prime norms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem PrefixSmooth.of_le {p q : Ideal (𝓞 K)} {X : ℝ}
    (h : PrefixSmooth p X) (hle : p ≤ q) : PrefixSmooth q X :=
  fun i hi hd => h i hi (hd.trans (Ideal.dvd_iff_le.mpr hle))

variable {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {A : EntropyState e R U} {G : EntropyHistory e R U}
    {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}
    (C : EntropyLayout (EntropyHistory.start A) G)
    (F : PrefixFrame C.slots.ideals r) (hC : C.Resolves) (hq : F.c ≤ A.q)

include hC hq in
theorem EntropyLayout.prefix_smooth {X : ℝ} (hseed : PrefixSmooth F.c X)
    (hbase : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ X)
    (j : G.Index) : PrefixSmooth (G.state j).q X := by
  obtain ⟨i,rfl⟩ := C.baseIndex.surjective j
  exact (hseed.inf (F.period_smooth hbase)).of_le
    ((le_inf (inf_le_left.trans hq) inf_le_right).trans (hC () i))

include hC hq in
theorem EntropyLayout.prefix_disjoint {P : BallSupply K}
    (S : EntropySlots K) (N : S.Tuple → ℕ)
    (hne : ∀ b, Nonempty ↥(P.T (N b))) (hk : ∀ b, 0 < N b)
    {H : ℝ} (hseed : PrefixSmooth F.c (H^3))
    (hbase : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ H^3)
    (hprime : ∀ i, (S.ideals i).IsPrime)
    (hcut : ∀ i, H^3 < (Ideal.absNorm (S.ideals i) : ℝ))
    (hsep : ∀ b, H^3 ≤ (N b : ℝ)^dK/2) :
    (∀ j i, IsCoprime (G.state j).q (S.ideals i)) ∧
      (∀ j (i : ↥(prefixBands P N hne).pool), IsCoprime (G.state j).q i.val) := by
  have h := C.prefix_smooth F hC hq hseed hbase
  refine ⟨fun j i => (h j).across (Ideal.prime_of_isPrime (S.ne i) (hprime i)) (hcut i),
    fun j i => (h j).across (prefixPool_prime P N i) ?_⟩
  obtain ⟨b,t,ht⟩ := prefixPool_covered P N i
  rw [← ht]
  have hz : 0 < (N b : ℝ)^dK := by have := hk b; positivity
  exact lt_of_lt_of_le (by linarith only [hsep b,hz]) (P.bounds _ t.val t.property).2.1

end SarnakK.OrdinaryLaw
