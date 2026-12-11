import OAI.Analysis.CircleDomains.Uniformization.HurwitzZeroFreeProof
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

namespace OAI

/-! Discharge injective-limit Hurwitz from `TauCeti.hurwitz_injOn`. -/
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity

theorem hurwitzUnivalentLimit : HurwitzUnivalentLimit := by
  intro D F f hD hconn hF hlim hnonconstant
  exact (TauCeti.hurwitz_injOn hD hconn.isPreconnected (hF.mono fun _ h => h.1) hlim
    (hF.mono fun _ h => h.2)).resolve_right hnonconstant

end CircleDomainRigidity

end

end OAI
