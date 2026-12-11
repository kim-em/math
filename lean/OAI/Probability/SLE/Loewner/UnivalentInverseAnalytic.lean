import Mathlib
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

namespace OAI

/-! The local inverse of an injective holomorphic map is holomorphic, and an injective
holomorphic map has nonvanishing derivative. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology

namespace SLEExactGauge

lemma univalent_not_eventually_constant {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hi : InjOn f D) {a : ℂ} (ha : a ∈ D) :
    ¬∀ᶠ z in 𝓝 a, f z=f a := by
  intro h
  have he : ∀ᶠ z in 𝓝[≠] a, z=a := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝 a, z∈D from hD.mem_nhds ha).filter_mono
        nhdsWithin_le_nhds] with z hz hDz
    exact hi hDz ha hz
  have hn : ∀ᶠ z in 𝓝[≠] a, z≠a := self_mem_nhdsWithin
  obtain ⟨z,hz,hnz⟩ := (he.and hn).exists
  exact hnz hz

lemma univalent_nhds_le_map {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hi : InjOn f D)
    {a : ℂ} (ha : a ∈ D) : 𝓝 (f a) ≤ map f (𝓝 a) :=
  ((hf.analyticAt (hD.mem_nhds ha)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    (univalent_not_eventually_constant hD hi ha)

lemma univalent_inverse_continuousAt {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hi : InjOn f D)
    {a : ℂ} (ha : a ∈ D) : ContinuousAt (invFunOn f D) (f a) :=
  (TauCeti.hasDerivAt_invFunOn hf hD hi ha).continuousAt

lemma univalent_inverse_analyticAt {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hi : InjOn f D)
    {a : ℂ} (ha : a ∈ D) : AnalyticAt ℂ (invFunOn f D) (f a) :=
  (hf.invFunOn hD hi).analyticAt
    ((TauCeti.isOpen_image_of_differentiableOn_of_injOn hD hf hi).mem_nhds (mem_image_of_mem f ha))

lemma univalent_deriv_ne_zero {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hi : InjOn f D)
    {a : ℂ} (ha : a ∈ D) : deriv f a≠0 :=
  TauCeti.deriv_ne_zero_of_injOn hf hD hi ha

end SLEExactGauge

end

end OAI
