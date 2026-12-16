module

public import SarnakK.RowBridgeChoice
public import SarnakK.RowBridgeCompare

/-!
# Fitting two dictionaries without ever recording the top residue
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V D I : Type} [Fintype V] [Fintype D] [Nonempty D] [Fintype I]
    {Z L : I → Type} [∀ i, Fintype (Z i)] [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    {J : D → Type} [∀ d, Fintype (J d)] [∀ d, Nonempty (J d)]

def chosenRows (u : D → V → ℝ) (A : V → ℝ) (C : ∀ d, J d → V → ℝ) (d : D) : V → ℝ :=
  chooseComposite (u d) A (C d)

def recordRows (r : ∀ i, V → Z i) (W : V → ℝ) (g : V → D → ℝ)
    (u : D → V → ℝ) (A : V → ℝ) (C : ∀ d, J d → V → ℝ)
    (B : ∀ i, Z i → L i → V → ℝ) : V → I → ℝ :=
  hypothetical r W g (chosenRows u A C) B

def actualRows (r : ∀ i, V → Z i) (W : V → ℝ) (g : V → D → ℝ)
    (u : D → V → ℝ) (A : V → ℝ) (C : ∀ d, J d → V → ℝ)
    (B : ∀ i, Z i → L i → V → ℝ) (z : ∀ i, Z i) (x : V) (i : I) : ℝ :=
  bestRow r W g (chosenRows u A C) B i (z i) x

/-- The four comparison errors, two classes of lower-row losses and
one upper-word loss enter linearly. No maximum over the anchor words
is needed. -/
def fittingCost (upper comp tail top rest δu δt δv δo : ℝ) : ℝ :=
  2048 * (comp + upper) + 256 * (δu + δt + tail) + 128 * top + 8 * (2 * δv + δo + rest)

omit [Nonempty D] [Fintype I] in
theorem recordRows_hit (r : ∀ i, V → Z i) (W : V → ℝ) (g : V → D → ℝ)
    (u : D → V → ℝ) (A : V → ℝ) (C : ∀ d, J d → V → ℝ)
    (B : ∀ i, Z i → L i → V → ℝ) (z : ∀ i, Z i) (x : V) (i : I)
    (hx : markVector (residueHit r) z x i ≠ 0) :
    recordRows r W g u A C B x i = actualRows r W g u A C B z x i :=
  hypothetical_hit r W g (chosenRows u A C) B z x i hx

omit [Nonempty D] [Fintype I] in
theorem recordRows_bound (r : ∀ i, V → Z i) (W : V → ℝ) (g : V → D → ℝ)
    (u : D → V → ℝ) (A : V → ℝ) (C : ∀ d, J d → V → ℝ)
    (B : ∀ i, Z i → L i → V → ℝ)
    (hb : ∀ i a j x, |B i a j x| ≤ 1) (x : V) (i : I) :
    |recordRows r W g u A C B x i| ≤ 1 :=
  hypothetical_bound r W g (chosenRows u A C) B hb x i

set_option maxHeartbeats 1800000 in
theorem fit_record (r : ∀ i, V → Z i) (W : V → ℝ) (g : V → D → ℝ)
    (u : D → V → ℝ) (A Y : V → ℝ) (C : ∀ d, J d → V → ℝ)
    (B : ∀ i, Z i → L i → V → ℝ) (z : ∀ i, Z i)
    (a : ∀ d, J d) (b : ∀ i, L i) (δu δt : D → ℝ) (δv δo : I → ℝ)
    (hW : ∀ x, 0 ≤ W x) (hg : ∀ x d, 0 ≤ g x d) (hu : ∀ d x, 0 ≤ u d x)
    (hU : ∀ d j l, loss (onRow W g d) (C d j) (C d l) ≤
      loss (u d) (C d j) (C d l) + δu d)
    (hT : ∀ d j l, loss (withMean (onRow W g d) (markVector (residueHit r) z))
        (C d j) (C d l) ≤ loss (onRow W g d) (C d j) (C d l) + δt d)
    (hV : ∀ i j l, let w := onRow W (markVector (residueHit r) z) i
                   let R := B i (z i)
                   loss w (R j) (R l) ≤ loss (withMean w g) (R j) (R l) + δv i)
    (hO : ∀ i j l, let w := onRow W (markVector (residueHit r) z) i
                   let R := B i (z i)
                   loss (fun x => w x * others (markVector (residueHit r) z x) i) (R j) (R l) ≤
                     loss w (R j) (R l) + δo i) :
    let k := markVector (residueHit r) z
    let c := fun d => C d (a d)
    let p := fun i => B i (z i) (b i)
    fitBill W k (actualRows r W g u A C B z) Y ≤
      fittingCost (𝔼 d, loss (u d) A Y) (𝔼 d, loss (u d) (c d) Y)
        (𝔼 d, loss (withMean (onRow W g d) k) (c d) Y)
        (𝔼 i, loss (withMean (onRow W k i) g) (p i) Y)
        (𝔼 i, loss (primeTest W k i) (p i) Y)
        (𝔼 d, δu d) (𝔼 d, δt d) (𝔼 i, δv i) (𝔼 i, δo i) := by
  intro k c p
  have hk (x : V) (i : I) : 0 ≤ k x i := by
    dsimp only [k,markVector,residueHit]
    split <;> positivity
  let f := chosenRows u A C
  have hh := fit_composite_bound W k g u c f A Y (fun d => δu d + δt d) hW hk hg hu
    (fun d => chooseComposite_le (u d) A (C d) (a d)) (fun d => by
      let j := lowestScore (fun j => loss (u d) (C d j) A)
      exact (hT d j (a d)).trans ((add_le_add_left (hU d j (a d)) (δt d)).trans_eq
        (add_assoc _ _ _)))
  have hp := fit_prime_bound W k g f p (actualRows r W g u A C B z) Y
    (fun i => 2 * δv i + δo i) hW hk hg
    (fun i => bestRow_le r W g f B z i (b i)) (fun i => by
      let w := onRow W k i
      let j := lowestScore (fun j =>
        loss (jointWeight w g) (expand D (B i (z i) j)) (fun x => f x.2 x.1))
      exact one_sided_test w (B i (z i) j) (p i) g (fun x => others (k x) i)
        (hV i j (b i)) (hO i j (b i)))
  simp only [Finset.expect_add_distrib,← Finset.mul_expect] at hh hp
  unfold fittingCost
  linarith only [hh,hp]

end SarnakK.RecordFit
