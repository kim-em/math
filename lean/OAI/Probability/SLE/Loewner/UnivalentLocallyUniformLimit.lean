import OAI.Probability.SLE.Loewner.UnivalentInverseAnalytic
import TauCeti.Analysis.Complex.Conformal.Hurwitz

namespace OAI

/-! A nonconstant locally uniform limit of injective holomorphic maps is
injective (Hurwitz). -/
noncomputable section
open Set Filter Metric Function
open scoped Topology

namespace SLEExactGauge

lemma tendstoLocallyUniformlyOn_injOn
    {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hF : ∀ n, DifferentiableOn ℂ (F n) D) (hi : ∀ n, InjOn (F n) D)
    (hlim : TendstoLocallyUniformlyOn F f atTop D)
    (hnon : ¬∃ c, ∀ z∈D, f z=c) : InjOn f D :=
  (TauCeti.hurwitz_injOn hD hconn (.of_forall hF) hlim (.of_forall hi)).resolve_right hnon

end SLEExactGauge

end

end OAI
