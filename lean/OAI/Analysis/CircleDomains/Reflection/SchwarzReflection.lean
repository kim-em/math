import OAI.Analysis.CircleDomains.Reflection.HolomorphicAcrossRealAxis
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Order.OrderClosed

namespace OAI

/-! Schwarz reflection across a real interval, with continuity and
holomorphy proved for the actual piecewise extension. -/
open Set Function Complex Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity

def schwarzReflect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0≤z.im then f z else conj (f (conj z))

lemma schwarzReflect_eq {f : ℂ → ℂ} {z : ℂ} (hz : 0≤z.im) :
    schwarzReflect f z=f z := ite_eq_left hz

lemma continuousOn_schwarzReflect {U : Set ℂ} {f : ℂ → ℂ}
    (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hr : ∀z∈U,z.im=0 → (f z).im=0) : ContinuousOn (schwarzReflect f) U :=
  TauCeti.continuousOn_schwarzReflection_of_symmetric hs hc hr

lemma differentiableOn_schwarzReflect {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hd : ∀z∈U,0<z.im → DifferentiableAt ℂ f z)
    (hr : ∀z∈U,z.im=0 → (f z).im=0) : DifferentiableOn ℂ (schwarzReflect f) U :=
  TauCeti.differentiableOn_schwarzReflection_of_symmetric hU hs hc
    (fun z hz => (hd z hz.1 hz.2).differentiableWithinAt) hr

lemma schwarzReflect_conj {U : Set ℂ} {f : ℂ → ℂ}
    (hr : ∀z∈U,z.im=0 → (f z).im=0) {z : ℂ} (hz : z∈U) :
    schwarzReflect f (conj z)=conj (schwarzReflect f z) := by
  by_cases hp : 0<z.im
  · simp [schwarzReflect,conj_im,hp.le,not_le_of_gt (neg_neg_of_pos hp)]
  · by_cases hn : z.im<0
    · simp [schwarzReflect,conj_im,hn.le,not_le_of_gt hn]
    · have hz0 : z.im=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      rw [conj_eq_iff_im.mpr hz0,schwarzReflect_eq hz0.ge,
        conj_eq_iff_im.mpr (hr z hz hz0)]

end CircleDomainRigidity

end

end OAI
