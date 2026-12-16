module

public import SarnakK.SignBridgeLiftPrices

/-!
# Polynomial floors for the quantitative core, paths and spectral cut
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

variable {C t : ℝ}

def seed (B : ℝ) := B^(-150:ℤ)

/-- The constants in this certificate depend on the initial parameters alone. -/
structure Floors (B N C t : ℝ) : Prop where
  cap : Upper B N C 1 0
  cap_pos : 0 < C
  degree : Lower B N t (-1) 0
  first : Lower B N (firstDegree C (t/2)/2) (-29) 0
  paths : Lower B N (seedFloor C (t/2) (seed B)/2) (-1303) 0
  layer : Lower B N (layerDegree C (t/2) (seed B)) (-1303) 0
  noise : Lower B N (errorLimit C (t/2) (seed B)) (-2606) 0

set_option maxHeartbeats 1100000 in
theorem floors (hc : Upper B N C 1 0) (hp : 0 < C) (ht : Lower B N t (-1) 0) :
    Floors B N C t := by
  have s := hc.scale
  have h₁ := s.low 1
  have h₂ := s.num 2
  have hd : Lower B N (t/2) (-2) 0 := ht.div h₂ (by norm_num)
  have hu : Lower B N (1/(2*C)*(t/2)^3/2) (-9) 0 :=
    ((h₁.div (h₂.mul hc) (by positivity)).mul (hd.pow 3)).div h₂ (by norm_num)
  have hm : Lower B N (coreMass C (t/2)) (-25) 0 := by
    unfold coreMass
    exact (hu.pow 2).div (((s.num 1).add (h₂.mul hc)).pow 2 |>.mul (s.num 5)) (by positivity)
  have hf : Lower B N (firstDegree C (t/2)) (-28) 0 :=
    (hd.mul hm).div (s.num 100) (by norm_num)
  have ha : Lower B N (seed B) (-150) 0 := s.high_le _
  have hb : Lower B N (coreMass C (t/2)^2*(seed B)^4) (-650) 0 :=
    (hm.pow 2).mul (ha.pow 4)
  have hz : Lower B N (seedFloor C (t/2) (seed B)) (-1302) 0 :=
    (hb.div (s.num 400) (by norm_num)).pow 2
  have hq : Lower B N (spectralCut C (t/2) (seed B)) (-651) 0 :=
    h₁.min (hu.min (hb.div (s.num 200) (by norm_num)))
  refine ⟨hc,hp,ht,hf.div h₂ (by norm_num),hz.div h₂ (by norm_num),
    hf.min (hz.div (s.num 1000) (by norm_num)),?_⟩
  exact (hd.div h₂ (by norm_num)).min (((hq.pow 2).div h₂ (by norm_num)).min
    ((hq.pow 4).div ((s.num 4).mul hc) (by positivity)))

end Pricing

end SarnakK.SimLift
