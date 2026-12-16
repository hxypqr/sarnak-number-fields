module

public import SarnakK.RaisingBridgeRound
public import SarnakK.RowBridgeOffsets

/-!
# Recovering the lower dictionary word by its address

Every lower block has a start on the same translated integer mesh.
An absent address evaluates to zero, exactly as in the test obtained
by writing the available words on the lower grid.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    {h : ℕ} (hh : 0 < h) {T : Type}

include hh in
theorem cube_address (a : 𝓞 K) (u : ↥(cube e h)) :
    address e h (h • a + u.val) = a := by
  apply e.injective
  funext i
  have hu := (mem_cube_coords e h u.val).mp u.property i
  have hp : (0 : ℤ) < h := by exact_mod_cast hh
  rw [address,AddEquiv.apply_symm_apply,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,
    nsmul_eq_mul]
  have hl : e a i ≤ ((h : ℤ) * e a i + e u.val i) / (h : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hp,mul_comm]
    exact le_add_of_nonneg_right hu.1
  have hr : ((h : ℤ) * e a i + e u.val i) / (h : ℤ) < e a i + 1 := by
    rw [Int.ediv_lt_iff_lt_mul hp,add_mul,one_mul,mul_comm (e a i)]
    exact add_lt_add_right hu.2 _
  omega

def optionWord {V : Type} (f : T → V → ℂ) : Option T → V → ℂ
  | none => 0
  | some j => f j

def addressCode {J : Finset (𝓞 K)} (b : ↥J → T) (k : 𝓞 K) : Option T :=
  if hk : k ∈ J then some (b ⟨k,hk⟩) else none

variable {J : Finset (𝓞 K)} {p : ↥J → ℝ} {s δ : ℝ}
    (G : HarmonicGrid K ↥(cube e h) p s δ) (z : 𝓞 K)
    (hs : ∀ y u, G.site y u = z + h • y.val + u.val)

include hh hs in
theorem HarmonicGrid.at_address (b : ↥J → T) (f : T → ↥(cube e h) → ℂ)
    (k : 𝓞 K) (u : ↥(cube e h)) :
    G.write (fun y => f (b y)) (z + h • k + u.val) =
      optionWord f (addressCode b k) u := by
  by_cases hk : k ∈ J
  · have he := congrFun (congrFun (G.read_write (fun y => f (b y))) ⟨k,hk⟩) u
    simpa only [HarmonicGrid.read,hs,addressCode,dite_eq_left hk,optionWord] using he
  rw [addressCode,dite_eq_right hk,optionWord,Pi.zero_apply]
  by_contra hn
  obtain ⟨y,v,hy⟩ := G.write_covered _ _ hn
  rw [hs,add_assoc,add_assoc z (h • k)] at hy
  have he := congrArg (address e h) (add_left_cancel hy)
  rw [cube_address e hh,cube_address e hh] at he
  exact hk (he ▸ y.property)

end SarnakK.PrimeTransfer
