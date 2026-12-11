import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Conformal.Removability.Basic

namespace OAI

/-! A continuous function holomorphic on both sides of the real line is
holomorphic across it. -/
noncomputable section
open Complex Set
open scoped Topology Interval

namespace SLEExactGauge

theorem differentiableOn_of_continuousOn_off_real {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hC : ContinuousOn f U)
    (hf : ∀ a∈U, a.im≠0 → DifferentiableAt ℂ f a) : DifferentiableOn ℂ f U :=
  TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hU hC
    fun z hz => (hf z hz.1 hz.2).differentiableWithinAt

end SLEExactGauge

end

end OAI
