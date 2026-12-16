module

public import SarnakK.PlaneKBracket
public import SarnakK.RealizeKComplexity

/-!
# Polynomial complexity of the bracket-linear model
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

open Cost (Small)
open Cost.Small (param)

variable {f : ℕ → ℕ}

theorem clean_small (m : ℕ) (hf : Small f) : Small (fun z => cleanBits m (f z)) := by
  have h := (Small.const 48).add ((Small.const 20).mul hf)
  have h' := (h.mul (Small.const (m+1+m))).add (Small.const 1)
  exact (hf.add (Small.const 3)).add (h'.mul (Small.const (coverPrice (8*m))))

theorem rank_comp (hf : Small f) : Small (fun z => rank (f z)) := by
  have hh := clean_small 6 ((Small.const 4).mul ((Small.const 24).add hf))
  exact ((Small.const (2^40)).mul (hh.pow 5)).add (Small.const 1)

theorem cost_comp (hf : Small f) : Small (fun z => cost (f z)) := by
  have hh := clean_small 6 ((Small.const 4).mul ((Small.const 24).add hf))
  have hr := rank_comp hf
  exact hh.add (((Small.const 7).add ((Small.const 4).mul hr)).mul hr)

theorem rank_small : Small rank := rank_comp param

theorem cost_small : Small cost := cost_comp param

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
