module

public import SarnakK.PrefixBridgeBands
public import SarnakK.PrefixBridgeResample
public import SarnakK.PrefixBridgeThin
public import SarnakK.LawEntropyBatch

/-!
# Atom cost at a fixed top prime

After the other slots are fixed, the last nominal norm lies in
a bounded-ratio interval determined by the top prime. The lower
prime count leaves a logarithm, which is absorbed by summing the
logarithms of the distinct prime ideals of the surviving cells.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke CellLaw
open scoped Classical BigOperators

theorem prefix_atom_interval {x y z r : ℝ} (hy : 0 < y)
    (h₁ : z ≤ x*y) (h₂ : x*y ≤ 4/3*z) (h₃ : 3/4*z ≤ r) (h₄ : r ≤ 5/4*z) :
    r/y ≤ 2*x ∧ x ≤ 2*(r/y) := by
  rw [div_le_iff₀ hy,← mul_div_assoc,le_div_iff₀ hy]
  constructor <;> linarith

theorem prefix_atom_log {N d : ℕ} (hd : 0 < d) (hN : 0 < N)
    {x r κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m)
    (h₁ : (N : ℝ)^d ≤ x^2) (h₂ : r ≤ 5/4*(N : ℝ)^d)
    (h₃ : 2*(N : ℝ)^d ≤ κ * Real.log N * m) :
    r/m ≤ 2*κ * Real.log x := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.log_le_log (Nat.cast_pos.mpr hN)
    ((le_self_pow₀ hn hd.ne').trans h₁)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  calc
    _ ≤ κ * Real.log N := (div_le_iff₀ hm).mpr
      ((show r ≤ 2*(N : ℝ)^d by linarith only [h₂,show 0 ≤ (N : ℝ)^d by positivity]).trans h₃)
    _ ≤ κ * (2 * Real.log x) := mul_le_mul_of_nonneg_left h hκ
    _ = _ := by ring

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable (P : BallSupply K)

def prefixSampleCost (p : Ideal (𝓞 K)) (N : ℕ) : ℝ :=
  if p ∈ (P.T N).image (fun x => Ideal.span {x}) then
    (Ideal.absNorm p : ℝ) / Fintype.card ↥(P.T N) else 0

theorem prefixSampleCost_nonneg (p : Ideal (𝓞 K)) (N : ℕ) :
    0 ≤ prefixSampleCost P p N := by unfold prefixSampleCost; split <;> positivity

variable (S : EntropySlots K) (N : S.Tuple → ℕ) (hne : ∀ b, Nonempty ↥(P.T (N b)))

theorem prefixBands_cost (i : ↥(prefixBands P N hne).pool) :
    bandAtom S.prob (prefixBands P N hne).label i * Ideal.absNorm i.val =
      ∑ b, S.prob b * prefixSampleCost P i.val (N b) := by
  rw [(prefixBands P N hne).atom,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold prefixSampleCost
  change (if i.val ∈ (P.T (N b)).image (fun x => Ideal.span {x}) then
    S.prob b / Fintype.card ↥(P.T (N b)) else 0) * _ = _
  split <;> ring

set_option maxHeartbeats 1800000 in
theorem prefixBands_atom (s : S.S)
    (hp : ∀ l, (S.ideals l).IsPrime)
    (hc : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    (hN : ∀ b, 0 < N b)
    (hlo : ∀ b, (N b : ℝ)^dK ≤ S.spanSize b)
    (hhi : ∀ b, S.spanSize b ≤ 4/3 * (N b : ℝ)^dK)
    (hspan : ∀ b, S.spanSize b ≤ (S.x s (b s))^2)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hprime : ∀ b, 2*(N b : ℝ)^dK ≤ κ * Real.log (N b) * Fintype.card ↥(P.T (N b)))
    (i : ↥(prefixBands P N hne).pool) :
    bandAtom S.prob (prefixBands P N hne).label i * Ideal.absNorm i.val ≤
      (8 * (2*κ) * (dK : ℝ) * Real.log 4) / S.v s := by
  rw [prefixBands_cost P S N hne]
  refine S.prefix_uniform s (fun b => prefixSampleCost P i.val (N b)) (fun b => ?_)
  let y := ∏ t ∈ Finset.univ.erase s, S.x t (b t)
  have hy : 0 < y := Finset.prod_pos fun t _ => S.norm_pos _ _
  have hnorm : 0 < Ideal.absNorm i.val := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (prefixPool_prime P N i).ne_zero)
  refine S.prefix_log_band s hp hc (L := (Ideal.absNorm i.val : ℝ)/y)
    (by positivity) (by positivity) _ (fun _ => prefixSampleCost_nonneg P _ _) ?_
  intro j h
  let a : S.Tuple := Function.update b s j
  have ha : a s = j := Function.update_self _ _ _
  have he : S.spanSize a = S.x s j * y := S.prefix_update s S.x b j
  change 0 < prefixSampleCost P i.val (N a) at h
  have hmem : i.val ∈ (P.T (N a)).image (fun x => Ideal.span {x}) := by
    by_contra hn
    simp [prefixSampleCost,hn] at h
  obtain ⟨p,hp',he'⟩ := Finset.mem_image.mp hmem
  have hb := (P.bounds _ p hp').2
  rw [he'] at hb
  obtain ⟨h₁,h₂⟩ := prefix_atom_interval hy ((hlo a).trans he.le) (he.ge.trans (hhi a))
    hb.1 hb.2
  refine ⟨h₁,h₂,?_⟩
  change prefixSampleCost P i.val (N a) ≤ _
  simp only [prefixSampleCost,hmem,ite_true]
  have ht := hspan a
  rw [ha] at ht
  have := hne a
  exact prefix_atom_log Module.finrank_pos (hN a) hκ
    (by exact_mod_cast Fintype.card_pos (α := ↥(P.T (N a))))
    ((hlo a).trans ht) hb.2 (hprime a)

end SarnakK.OrdinaryLaw
