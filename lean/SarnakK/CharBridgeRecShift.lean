module

public import SarnakK.CharBridgeRecNear

/-! # A shift argument on the actual coordinate lattice -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {R Q : ℕ} {S : Finset (𝓞 K)} {t : 𝓞 K}

/-- One of the first Q multiples is a difference of two members of S.
No progression theorem is needed. -/
theorem shift_pair (hs : S ⊆ centredBox e R)
    (hcard : 2^dK * (centredBox e R).card ≤ Q * S.card)
    (ht : ∀ i, (e t i).natAbs ≤ 1) (k : ℕ) (hk : k*Q ≤ R) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Q ∧ ∃ x ∈ S, x + d • k • t ∈ S := by
  have hb : 0 < (centredBox e R).card := by rw [centredBox_card]; positivity
  have hp : 0 < S.card := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos (by positivity : 0 < 2^dK) hb).trans_le hcard)
  have hn : (centredBox e ((2*R:ℕ):ℝ)).card < (S ×ˢ Finset.range (Q+1)).card := by
    rw [Finset.card_product,Finset.card_range,mul_add,mul_one,mul_comm S.card]
    refine lt_of_le_of_lt (le_trans ?_ hcard) (Nat.lt_add_of_pos_right hp)
    simp only [centredBox_card,Nat.floor_natCast,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  let f : 𝓞 K × ℕ → 𝓞 K := fun a => a.1 + a.2 • k • t
  have hmap : Set.MapsTo f ↑(S ×ˢ Finset.range (Q+1)) ↑(centredBox e ((2*R:ℕ):ℝ)) := by
    rintro ⟨x,m⟩ hx
    obtain ⟨hx,hm⟩ := Finset.mem_product.mp hx
    have hm' : m ≤ Q := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hm'' : m*k ≤ R := by rw [mul_comm]; exact (Nat.mul_le_mul_left _ hm').trans hk
    refine (mem_centredBox _ _ _).mpr fun i => ?_
    have hh := (mem_centredBox _ _ _).mp (hs hx) i
    rw [Nat.floor_natCast] at hh
    change (e x i).natAbs ≤ R at hh
    change (e (x + m • k • t) i).natAbs ≤ _
    rw [map_add,map_nsmul,map_nsmul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      nsmul_eq_mul,nsmul_eq_mul,Nat.floor_natCast]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      ← mul_assoc]
    have hh' := (Nat.mul_le_mul_left (m*k) (ht i)).trans (by simpa using hm'' : m*k*1 ≤ R)
    omega
  obtain ⟨⟨x,m⟩,hx,⟨y,n⟩,hy,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hn hmap
  obtain ⟨hx,hm⟩ := Finset.mem_product.mp hx
  obtain ⟨hy,hn⟩ := Finset.mem_product.mp hy
  have hm' : m ≤ Q := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hn' : n ≤ Q := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  change x + m • k • t = y + n • k • t at he
  rcases lt_trichotomy m n with h|h|h
  · refine ⟨n-m,by omega,by omega,y,hy,?_⟩
    have hy' : y + (n-m) • k • t = x := by
      apply add_right_cancel (b := m • k • t)
      rw [add_assoc,← add_smul,Nat.sub_add_cancel h.le,he]
    rwa [hy']
  · subst n
    exact (hne (Prod.ext (add_right_cancel he) rfl)).elim
  · refine ⟨m-n,by omega,by omega,x,hx,?_⟩
    have hx' : x + (m-n) • k • t = y := by
      apply add_right_cancel (b := n • k • t)
      rw [add_assoc,← add_smul,Nat.sub_add_cancel h.le,he]
    rwa [hx']

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport