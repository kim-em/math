import Mathlib
import OAI.Analysis.Crouzeix.HomologicalCauchy
import OAI.Analysis.Crouzeix.Riemann
import TauCeti.Analysis.Complex.Conformal.LocalDegree

namespace OAI

/-! Univalent. -/

noncomputable section

open Set Filter Metric Topology Function

namespace CrouzeixHilbert.Conformal

theorem deriv_ne_zero_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) {a : ℂ} (ha : a ∈ U) :
    deriv f a ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf hU hi ha

theorem hasStrictDerivAt_invFunOn {U V : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U V) {w : ℂ} (hw : w ∈ V) :
    HasStrictDerivAt (invFunOn f U) (deriv f (invFunOn f U w))⁻¹ w := by
  obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
  have hinv := hbij.invOn_invFunOn
  have he : ∀ᶠ v in 𝓝 z, invFunOn f U (f v) = v := by
    filter_upwards [hU.mem_nhds hz] with v hv
    exact hinv.1 hv
  rw [hinv.1 hz]
  exact ((hf.analyticOnNhd hU z hz).hasStrictDerivAt).to_local_left_inverse
    (deriv_ne_zero_of_injOn hU hf hbij.injOn hz) he

theorem riemann_biholomorphic_bounded {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : IsSimplyConnected U) {a : ℂ} (ha : a ∈ U) :
    ∃ f g : ℂ → ℂ,
      DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      BijOn f U (ball 0 1) ∧ BijOn g (ball 0 1) U ∧
      InvOn g f U (ball 0 1) ∧ f a = 0 ∧
      (∀ z ∈ U, deriv f z ≠ 0) ∧ (∀ w ∈ ball 0 1, deriv g w ≠ 0) := by
  obtain ⟨f, hf, _, hbij⟩ := riemann_mapping_bounded hU hb hc ha
  let g := invFunOn f U
  have hd : DifferentiableOn ℂ g (ball 0 1) := fun w hw =>
    (hasStrictDerivAt_invFunOn hU hf.holomorphic hbij hw).hasDerivAt.differentiableAt.differentiableWithinAt
  have hinv : InvOn g f U (ball 0 1) := hbij.invOn_invFunOn
  have hg : BijOn g (ball 0 1) U := hbij.symm hinv.symm
  exact ⟨f, g, hf.holomorphic, hd, hbij, hg, hinv, hf.normalized,
    fun z hz => deriv_ne_zero_of_injOn hU hf.holomorphic hf.injective hz,
    fun w hw => deriv_ne_zero_of_injOn isOpen_ball hd hg.injOn hw⟩

end CrouzeixHilbert.Conformal

end

end OAI
