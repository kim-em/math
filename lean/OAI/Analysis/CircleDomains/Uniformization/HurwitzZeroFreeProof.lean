import OAI.Analysis.CircleDomains.Uniformization.LimitConformality
import TauCeti.Analysis.Complex.Conformal.Hurwitz

namespace OAI

/-! Discharge the zero-free Hurwitz input from `TauCeti.hurwitz`. -/
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity

theorem hurwitzZeroFreeLimit : HurwitzZeroFreeLimit := by
  intro D F f hD hconn hF hlim
  exact (TauCeti.hurwitz hD hconn.isPreconnected (hF.mono fun _ h => h.1) hlim
    (hF.mono fun _ h => h.2)).symm

end CircleDomainRigidity

end

end OAI
