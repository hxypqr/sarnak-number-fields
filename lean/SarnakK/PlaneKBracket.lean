module

public import SarnakK.PlaneKBracketMixed
public import SarnakK.PlaneKBracketDefect

/-!
# The exact and approximate bracket-linear inverse lemmas

These are quantitative interval versions of Lemmas A.2 and A.1 in
Leng–Sah–Sawhney, *Quasipolynomial bounds on the inverse theorem
for the Gowers U^{s+1}[N]-norm*. The interval is enlarged to the
integer difference window (−N,N). The frequency denominator may be
any integer from 2N to 256N. The parameter k measures the reciprocal
density in binary logarithms. Both rank and loss exponent are fixed
polynomials, independent of dimension in the exact case.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

variable {A B C D : Finset ℤ} {Q : Finset Tuple} {f g h j : ℤ → V d} {ε : V d}

def model (A : Finset ℤ) (f : ℤ → V d) (ε : V d) (M N k : ℕ) : Prop :=
  ∃ H ⊆ A, N ≤ 2^cost k * H.card ∧ ∃ r ≤ rank k,
    ∃ (l : Fin r → ℤ) (v : Fin r → V d) (b : V d), ∀ x ∈ H, ∀ i, ∃ z : ℤ,
      |f x i - (∑ a, v a i * bracket (l a*(x:ℝ)/M)) - b i - z| ≤ ε i

theorem model_of_relation {F : ℤ → V d} {G J K : ℤ → Target d}
    (hn : 0 < N) (hm : 2*N ≤ M) (hm' : M ≤ 256*N)
    (ha : inWindow N A) (hb : inWindow N B) (hc : inWindow N C) (hd : inWindow N D)
    (hq : ∀ t ∈ Q, admissible A B C D t) (hs : N^3 ≤ 2^k*Q.card)
    (he : ∀ t ∈ Q, phases d (F t.1) + G t.2.1 = J t.2.2.1 + K t.2.2.2)
    (hf : ∀ x i, |f x i - F x i| ≤ ε i) :
    model A f ε M N k := by
  obtain ⟨H,hH,hh,r,hr,l,L,b,hL⟩ :=
    linear_mixed (f := fun x => phases d (F x)) hn hm hm' ha hb hc hd hq hs he
  obtain ⟨v,hv⟩ := linear_coefficients L
  refine ⟨H,hH,hh,r,hr,l,v,b,fun x hx i => ?_⟩
  have heq := congrFun (hL x hx) i
  rw [phases_apply,phases_apply,Pi.add_apply,hv] at heq
  obtain ⟨z,hz⟩ := phase_eq heq
  refine ⟨z,?_⟩
  change |f x i - (∑ a, v a i * coordinates M l x a) - b i - z| ≤ ε i
  simpa only [hz,sub_add_eq_sub_sub] using hf x i

theorem bracket_exact (hn : 0 < N) (hm : 2*N ≤ M) (hm' : M ≤ 256*N)
    (ha : inWindow N A) (hb : inWindow N B) (hc : inWindow N C) (hd : inWindow N D)
    (hq : ∀ t ∈ Q, admissible A B C D t) (hs : N^3 ≤ 2^k*Q.card)
    (he : ∀ t ∈ Q, closeTuple 0 f g h j t) :
    model A f 0 M N k := by
  refine model_of_relation (F := f) (G := phases d ∘ g) (J := phases d ∘ h)
    (K := phases d ∘ j) hn hm hm' ha hb hc hd hq hs ?_ (fun _ _ => by simp)
  intro t ht
  funext i
  obtain ⟨z,hz⟩ := he t ht i
  have heq := congrArg phase (sub_eq_zero.mp (abs_nonpos_iff.mp hz))
  rw [map_sub,map_sub,map_add,phase_int] at heq
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp heq)).trans (add_comm ..)

theorem bracket_approx (hn : 0 < N) (hm : 2*N ≤ M) (hm' : M ≤ 256*N)
    (ha : inWindow N A) (hb : inWindow N B) (hc : inWindow N C) (hd : inWindow N D)
    (hq : ∀ t ∈ Q, admissible A B C D t) (hs : N^3 ≤ 2^k*Q.card)
    (hε : ∀ i, 0 ≤ ε i) (he : ∀ t ∈ Q, closeTuple ε f g h j t) :
    model A f ε M N (k+4*d) := by
  obtain ⟨Q',hQ',hh,J,hJ⟩ := select_defect hε he
  have hs' : N^3 ≤ 2^(k+4*d)*Q'.card := by
    rw [pow_add,mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ hh)
  exact model_of_relation (F := approximate ε f) (G := roundedMap ε g)
    (J := roundedMap ε h) (K := J) hn hm hm' ha hb hc hd
    (fun t ht => hq t (hQ' ht)) hs' hJ (fun _ i => rounded_bound (hε i) _)

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
