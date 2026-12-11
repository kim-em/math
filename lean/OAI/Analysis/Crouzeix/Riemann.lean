import Mathlib
import OAI.Analysis.Crouzeix.DiskAutomorphism
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization

namespace OAI

/-! Riemann. -/

noncomputable section

open Set Filter Metric Topology Function

namespace CrouzeixHilbert.Conformal

structure DiskEmbedding (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f U
  injective : InjOn f U
  into_disk : ∀ z ∈ U, ‖f z‖ < 1
  normalized : f a = 0

theorem riemann_mapping_bounded {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : IsSimplyConnected U) {a : ℂ} (ha : a ∈ U) :
    ∃ f, DiskEmbedding U a f ∧ deriv f a ≠ 0 ∧ BijOn f U (ball 0 1) := by
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
  obtain ⟨f, hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn hU hc hne ha
  exact ⟨f, ⟨hf.differentiableOn, hf.injOn, fun z hz => mem_ball_zero_iff.mp (hf.mapsTo hz),
    hf.map_base⟩, hf.deriv_ne_zero_base, hf.bijOn⟩

end CrouzeixHilbert.Conformal

end

end OAI
