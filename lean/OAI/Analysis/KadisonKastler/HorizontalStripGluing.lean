import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Conformal.Removability.Basic

namespace OAI

/-! # Holomorphic gluing across one horizontal line

This is the local analytic step for extending a bounded KMS strip
whose two boundary values agree.
-/

namespace KadisonKastler

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

/-- Continuity and holomorphicity on both sides suffice across a horizontal seam. -/
theorem differentiableOn_horizontal_strip_glue
    {f : ℂ → ℂ} {a b s : ℝ} (_has : a < s) (_hsb : s < b)
    (hc : ContinuousOn f {z | a < z.im ∧ z.im < b})
    (hd : ∀ z, a < z.im → z.im < b → z.im ≠ s → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f {z | a < z.im ∧ z.im < b} :=
  TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_im_eq (c := s)
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
    hc fun z hz => (hd z hz.1.1 hz.1.2 hz.2).differentiableWithinAt

end

end KadisonKastler

end OAI
