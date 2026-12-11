import Mathlib
import TauCeti.Analysis.Complex.Poisson.Integral

namespace OAI

/-! Poisson Extension. -/

noncomputable section

open Set Filter Metric Topology Function Complex InnerProductSpace Real

open scoped Classical ComplexConjugate

namespace CrouzeixHilbert.Conformal

def poissonExtension (R : ℝ) (u : ℂ → ℝ) (w : ℂ) : ℝ :=
  circleAverage (fun ζ => poissonKernel 0 w ζ * u ζ) 0 R

def schwarzExtension (R : ℝ) (u : ℂ → ℝ) (w : ℂ) : ℂ :=
  circleAverage (fun ζ => herglotzRieszKernel 0 w ζ * (u ζ : ℂ)) 0 R

theorem schwarzExtension_re {R : ℝ} {u : ℂ → ℝ} (hu : CircleIntegrable u 0 R)
    {w : ℂ} (hw : w ∈ ball 0 R) : (schwarzExtension R u w).re = poissonExtension R u w := by
  simpa only [schwarzExtension, poissonExtension, poissonKernel_eq_re_herglotzRieszKernel,
    Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.mul_def] using
    re_circleAverage_herglotzRieszKernel_smul hu (by
      rw [mem_sphere]
      exact ne_of_lt ((mem_ball.mp hw).trans_le (le_abs_self R)))

theorem analyticOnNhd_schwarzExtension {R : ℝ} {u : ℂ → ℝ} (hR : 0 ≤ R)
    (hu : ContinuousOn u (sphere 0 R)) : AnalyticOnNhd ℂ (schwarzExtension R u) (ball 0 R) := by
  intro w hw
  exact analyticOnNhd_circleAverage_herglotzRieszKernel_smul
    (ContinuousOn.circleIntegrable hR (continuous_ofReal.comp_continuousOn hu)) w (by
      rw [mem_compl_iff, mem_sphere]
      exact ne_of_lt ((mem_ball.mp hw).trans_le (le_abs_self R)))

theorem harmonicOnNhd_poissonExtension {R : ℝ} {u : ℂ → ℝ} (hR : 0 ≤ R)
    (hu : ContinuousOn u (sphere 0 R)) : HarmonicOnNhd (poissonExtension R u) (ball 0 R) := by
  intro w hw
  have he : (fun z => (schwarzExtension R u z).re) =ᶠ[𝓝 w] poissonExtension R u := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact schwarzExtension_re (ContinuousOn.circleIntegrable hR hu) hz
  exact (harmonicAt_congr_nhds he).mp (analyticOnNhd_schwarzExtension hR hu w hw).harmonicAt_re

theorem tendsto_poissonExtension_at_sphere {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContinuousOn u (sphere 0 R)) {p : ℂ} (hp : p ∈ sphere 0 R) :
    Tendsto (poissonExtension R u) (𝓝[ball 0 R] p) (𝓝 (u p)) := by
  have h := TauCeti.tendsto_planarPoissonIntegral (g := u) (c := 0) (R := R)
    (by rwa [abs_of_pos hR]) (by rwa [abs_of_pos hR])
  rw [abs_of_pos hR] at h
  exact h

def dirichletExtension (R : ℝ) (u : ℂ → ℝ) : ℂ → ℝ :=
  (ball (0 : ℂ) R).piecewise (poissonExtension R u) u

theorem dirichletExtension_eq_on_sphere {R : ℝ} {u : ℂ → ℝ} :
    EqOn (dirichletExtension R u) u (sphere 0 R) := by
  intro p hp
  exact piecewise_eq_of_notMem _ _ _ (not_lt.mpr (mem_sphere.mp hp).ge)

theorem dirichletExtension_eventuallyEq {R : ℝ} {u : ℂ → ℝ} {p : ℂ}
    (hp : p ∈ ball 0 R) : dirichletExtension R u =ᶠ[𝓝 p] poissonExtension R u := by
  filter_upwards [isOpen_ball.mem_nhds hp] with z hz
  exact piecewise_eq_of_mem _ _ _ hz

theorem harmonicContOnCl_dirichletExtension {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContinuousOn u (sphere 0 R)) :
    HarmonicContOnCl (dirichletExtension R u) (ball 0 R) := by
  refine HarmonicContOnCl.mk_ball (fun p hp => ?_) ?_
  · exact (harmonicAt_congr_nhds (dirichletExtension_eventuallyEq hp)).mpr
      (harmonicOnNhd_poissonExtension hR.le hu p hp)
  · intro p hp
    rcases lt_or_eq_of_le (mem_closedBall.mp hp) with hi | hb
    · exact ((harmonicOnNhd_poissonExtension hR.le hu p hi).1.continuousAt.congr
        (dirichletExtension_eventuallyEq hi).symm).continuousWithinAt
    · have hs : p ∈ sphere (0 : ℂ) R := hb
      have he := dirichletExtension_eq_on_sphere (u := u) hs
      have hball : ContinuousWithinAt (dirichletExtension R u) (ball 0 R) p := by
        rw [ContinuousWithinAt, he]
        apply (tendsto_poissonExtension_at_sphere hR hu hs).congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (piecewise_eq_of_mem _ _ _ hz).symm
      have hsphere : ContinuousWithinAt (dirichletExtension R u) (sphere 0 R) p :=
        (hu p hs).congr dirichletExtension_eq_on_sphere he
      simpa only [ball_union_sphere] using hball.union hsphere

theorem circleAverage_comp_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (R : ℝ) : circleAverage (fun z => f (conj z)) 0 R = circleAverage f 0 R := by
  rw [circleAverage_eq_circleAverage_zero_one, circleAverage_eq_circleAverage_zero_one (f := f)]
  calc
    _ = circleAverage (fun z => f ((R : ℂ) * z⁻¹ + 0)) 0 1 := by
      apply circleAverage_congr_sphere
      intro z hz
      have hzN : ‖z‖ = 1 := by simpa only [abs_one] using mem_sphere_zero_iff_norm.mp hz
      simp only [Complex.inv_eq_conj hzN, map_add, map_mul, Complex.conj_ofReal, map_zero]
    _ = _ := circleAverage_zero_one_congr_inv (f := fun z => f ((R : ℂ) * z + 0))

theorem poissonExtension_conj {R : ℝ} (hR : 0 ≤ R) {u : ℂ → ℝ}
    (hu : ∀ z ∈ sphere 0 R, u (conj z) = -u z) (w : ℂ) :
    poissonExtension R u (conj w) = -poissonExtension R u w := by
  unfold poissonExtension
  rw [← circleAverage_comp_conj (fun z => poissonKernel 0 (conj w) z * u z) R]
  calc
    _ = circleAverage (fun z => (-1 : ℝ) • (poissonKernel 0 w z * u z)) 0 R := by
      apply circleAverage_congr_sphere
      intro z hz
      have he : poissonKernel 0 (conj w) (conj z) = poissonKernel 0 w z := by
        simp only [poissonKernel, sub_zero, ← map_sub, Complex.norm_conj]
      dsimp only
      rw [he, hu z (by simpa only [abs_of_nonneg hR] using hz)]
      simp
    _ = _ := by rw [circleAverage_fun_smul, neg_one_smul]

end CrouzeixHilbert.Conformal

end

end OAI
