module

public import SarnakK.RaisingBridgeNesting
public import SarnakK.RaisingBridgeTight
public import SarnakK.RaisingBridgeMetric

/-!
# Pulling back patched upper atoms

An upper atom on a mesh of side N pulls back to one bounded-size
table on each lower block. Control of its individual pieces gives
a global cost independent of the number of lower blocks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


theorem dilation_diameter (e : Coordinates K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n h N : ℕ}, N = n*h → ∀ p ∈ annulus K 2 n,
      ∀ v : ↥(cube e h), p * v.val ∈ centredBox e (M*N) := by
  obtain ⟨B,hB,hb⟩ := cube_embedding_cap e
  obtain ⟨C,hC,hc⟩ := coordinates_cap e
  refine ⟨C*(2*B),by positivity,?_⟩
  rintro n h N rfl p hp v
  rw [mul_assoc,Nat.cast_mul]
  refine hc (by positivity) _ fun φ => ?_
  simp only [map_mul,norm_mul]
  exact (mul_le_mul (mem_annulus.mp hp φ).2 (hb h _ v.property φ) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

variable {e : Coordinates K} {L L' Y C C' δ δ' : ℝ} {h N : ℕ}
    (G : AnnulusGrid e L Y h C δ) (G' : AnnulusGrid e L' Y N C' δ')
    {U : Set (↥(cube e h) → ℂ)} {B : Set (↥(cube e N) → ℂ)}
    {M c H : ℝ} {p : 𝓞 K}

def PullPieces (e : Coordinates K) (hN : 0 < N) (p : 𝓞 K)
    (M c : ℝ) (U : Set (↥(cube e h) → ℂ)) (B : Set (↥(cube e N) → ℂ)) : Prop :=
  ∀ a (j : ↥(tiles e (M+1))), ∀ b ∈ B, WaveCost U c
    (tilePiece e hN (fun v : ↥(cube e h) => p*v.val) a j b)

set_option maxHeartbeats 800000 in
theorem AnnulusGrid.pull_cost (hM : 0 ≤ M) (hc : 0 ≤ c) (hH : 0 < H)
    (ht : ((tiles e (M+1)).card : ℝ) * c ≤ H)
    (hd : ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N))
    (hp : PullPieces e G'.side p M c U B)
    (hcov : ∀ x : 𝓞 K, (∃ j v, G'.toGrid.site j v = p*x) →
      ∃ k u, G.toGrid.site k u = x)
    (A : 𝓞 K → ℂ) (hA : A ∈ G'.words B) :
    WaveCost (G.words U) H (primePull p A) := by
  obtain ⟨b,hb,rfl⟩ := hA
  have hcov' : G.toGrid.covers (primePull p (G'.toGrid.write b)) := by
    intro n hn
    exact hcov n (G'.toGrid.write_covered b (p*n) (fun he => hn (by simp [primePull,he])))
  refine (G.toGrid.write_read hcov') ▸ ?_
  refine G.toGrid.patch (U := fun _ => U) (Set.Subset.refl _) hH _ ?_
  intro x
  let z := p * ((h : 𝓞 K) * x.val)
  let a := tileMessage e G'.side M (fun j : GridSet K L' Y => j) z
  let u (v : ↥(cube e h)) := p*v.val
  have hs (j v) : G'.toGrid.site j v = 0 + N • j.val + v.val := by
    rw [zero_add,nsmul_eq_mul]
    rfl
  have he : G.toGrid.read (primePull p (G'.toGrid.write b)) x =
      fun v => tileDecode e G'.side b a (u v) := by
    funext v
    have hd' := G'.toGrid.decode_at e G'.side 0 hs (fun j => j) b z (u v) hM (hd v)
    rw [zero_add] at hd'
    refine Eq.trans ?_ hd'.symm
    change -G'.toGrid.write b (p * ((h : 𝓞 K)*x.val + v.val)) = _
    rw [mul_add]
  rw [he]
  have ht' := tileDecode_cost e G'.side u b hc zero_le_one (fun j => (hb j).cost) a (hp a.1)
  rw [mul_one] at ht'
  exact ht'.increase ht

end SarnakK.PrimeTransfer
