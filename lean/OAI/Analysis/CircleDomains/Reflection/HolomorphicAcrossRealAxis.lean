import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Conformal.Removability.Basic

namespace OAI

/-! A continuous complex function holomorphic off the real axis is
holomorphic across it. This is the gluing step needed for Schwarz reflection. -/
open Set Complex MeasureTheory
open scoped Interval Topology
noncomputable section
namespace CircleDomainRigidity

lemma differentiableOn_of_continuousOn_off_real {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀z∈U,z.im≠0 → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U :=
  TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hU hc
    fun z hz => (hd z hz.1 hz.2).differentiableWithinAt

end CircleDomainRigidity

end

end OAI
