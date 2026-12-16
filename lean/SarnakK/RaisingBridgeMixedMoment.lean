module

public import SarnakK.RaisingBridgeMajorant

/-!
# Two ordered marks on the same prime window

Lower the first tuple and charge any overlap with the second tuple
at a cost of at most J divided by the reciprocal mass. The other
factor is allowed to be a mark on a disjoint family.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

open Hecke
variable {A : BallSupply K} {i : ℕ} {L X M : ℝ} {F : 𝓞 K → ℝ}

set_option maxHeartbeats 1200000 in
theorem mixed_iter (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (hF : ∀ m, 0 ≤ F m) (h : ∀ p ∈ P, ∀ m, F (p*m) = F m) (r : ℕ)
    (hbase : ∀ b ≤ J, moment (2^r*L) (X/((2^i : ℕ) : ℝ)^r)
      (fun x => ‖orderedMass P b x‖ * F x) ≤ M) :
    ∀ b ≤ J, moment L X (fun x => ‖orderedMass P r x‖ * (‖orderedMass P b x‖ * F x)) ≤
      (1+J/realMass P)^r * M := by
  have hpr : ∀ p ∈ P, Prime (Ideal.span {p}) := fun p h => (A.bounds _ p (hp h)).1
  have hin : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P :=
    fun _ h _ h' he => A.inj _ (hp h) (hp h') he
  have hm := realMass_pos hn hpr
  induction r generalizing L X with
  | zero =>
    intro b hb
    simpa only [orderedMass,norm_one,one_mul,pow_zero,div_one] using hbase b hb
  | succ r ih =>
    intro b hb
    let g (t : ℕ) (x : 𝓞 K) := ‖orderedMass P t x‖ * F x
    let a := J/realMass P
    have ha : 0 ≤ a := by unfold a; positivity
    let f x := g b x + a * g (b-1) x
    have hg (t x) : 0 ≤ g t x := mul_nonneg (norm_nonneg _) (hF x)
    have hf (x) : 0 ≤ f x := add_nonneg (hg _ _) (mul_nonneg ha (hg _ _))
    have hle (p) (h' : p ∈ P) (x) : ‖orderedMass P b (p*x)‖ * F (p*x) ≤ f x := by
      rw [h p h']
      have hh : (b:ℝ)/realMass P ≤ a := div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hm.le
      refine (mul_le_mul_of_nonneg_right ((increment hpr hin h' b x).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))) (hF x)).trans_eq ?_
      unfold f g
      ring
    rw [pow_succ (2:ℝ),mul_assoc (2^r:ℝ),pow_succ' (((2^i : ℕ) : ℝ)),← div_div] at hbase
    have h₀ := ih (by positivity) hbase
    refine (shift_majorant hL hp hn hf hle r).trans ?_
    have he : (fun x => ‖orderedMass P r x‖ * f x) =
        (fun x => ‖orderedMass P r x‖ * g b x + a * (‖orderedMass P r x‖ * g (b-1) x)) := by
      funext x
      unfold f
      ring
    rw [he,moment_add,moment_mul]
    refine (add_le_add (h₀ b hb) (mul_le_mul_of_nonneg_left (h₀ (b-1) (by omega)) ha)).trans_eq ?_
    unfold a
    rw [pow_succ]
    ring

theorem second_iter (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (hF : ∀ m, 0 ≤ F m) (h : ∀ p ∈ P, ∀ m, F (p*m) = F m)
    (hbase : ∀ b ≤ J, moment (2^(J+b)*L) (X/((2^i : ℕ) : ℝ)^(J+b)) F ≤ M) :
    moment L X (fun x => ‖orderedMass P J x‖^2 * F x) ≤ (1+J/realMass P)^J * M := by
  have ht (b) (hb : b ≤ J) : moment (2^J*L) (X/((2^i : ℕ) : ℝ)^J)
      (fun x => ‖orderedMass P b x‖ * F x) ≤ M := by
    refine (first_iter (by positivity) hp hn hF h b).trans ?_
    rw [← mul_assoc,mul_comm (2^b:ℝ),← pow_add,div_div,← pow_add]
    exact hbase b hb
  simpa only [sq,mul_assoc] using mixed_iter hL hp hn hF h J ht J le_rfl

theorem second_plain (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (hbase : ∀ b ≤ J, harmonicMoment (annulus K (2^(J+b)*L)
      (X/((2^i : ℕ) : ℝ)^(J+b))) (fun _ => 1) ≤ M) :
    moment L X (fun x => ‖orderedMass P J x‖^2) ≤ (1+J/realMass P)^J * M := by
  have ht (b) (hb : b ≤ J) :
      moment (K := K) (2^(J+b)*L) (X/((2^i : ℕ) : ℝ)^(J+b)) (fun _ => 1) ≤ M := by
    simpa only [moment,harmonicMoment,norm_one,one_pow] using hbase b hb
  simpa only [mul_one] using second_iter hL hp hn (fun _ => zero_le_one) (fun _ _ _ => rfl) ht

end Ordered
end SarnakK.PrimeTransfer
