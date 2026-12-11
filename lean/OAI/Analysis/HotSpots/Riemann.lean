
import OAI.Analysis.HotSpots.Conformal
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Conformal

namespace OAI

section RiemannBiholomorphic

noncomputable section
open Set Filter Metric Complex Function
open scoped Topology

noncomputable section
open Set Filter Metric Complex Function
open scoped Topology

noncomputable section
open Set Filter Metric Complex Function
open scoped Topology ComplexConjugate
namespace StrictHotSpots.Riemann

def mobius (a z : ℂ) : ℂ := (z-a)/(1-conj a*z)

lemma mobius_denom_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1-conj a*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hh : ‖conj a*z‖ < 1 := by
    rw [norm_mul,norm_conj]
    nlinarith [norm_nonneg a,norm_nonneg z]
  rw [← he,norm_one] at hh
  exact lt_irrefl _ hh

lemma mobius_norm_identity (a z : ℂ) :
    ‖1-conj a*z‖^2-‖z-a‖^2=(1-‖a‖^2)*(1-‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sub_re,sub_im,
    one_re,one_im,mul_re,mul_im,conj_re,conj_im]
  ring

lemma norm_mobius_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖mobius a z‖ < 1 := by
  have hden : 0 < ‖1-conj a*z‖ := norm_pos_iff.mpr (mobius_denom_ne ha hz)
  rw [mobius,norm_div,div_lt_one₀ hden]
  have hpos : 0 < (1-‖a‖^2)*(1-‖z‖^2) := mul_pos
    (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  have hh := mobius_norm_identity a z
  nlinarith [norm_nonneg (z-a)]

@[simp] lemma mobius_self (a : ℂ) : mobius a a=0 := by simp [mobius]
@[simp] lemma mobius_zero (a : ℂ) : mobius a 0 = -a := by simp [mobius]

lemma mobius_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mobius a) (ball 0 1) := by
  intro x hx y hy he
  have hx' := mobius_denom_ne ha (mem_ball_zero_iff.mp hx)
  have hy' := mobius_denom_ne ha (mem_ball_zero_iff.mp hy)
  have haa := mobius_denom_ne ha ha
  have hcross := (div_eq_div_iff hx' hy').mp he
  have hmul : (x-y)*(1-conj a*a)=0 := by linear_combination hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right haa)

lemma hasDerivAt_mobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mobius a) ((1-conj a*a)/(1-conj a*z)^2) z := by
  have hh := ((hasDerivAt_id z).sub_const a).div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul (conj a))) (mobius_denom_ne ha hz)
  change HasDerivAt (fun w => (w-a)/(1-conj a*w))
    ((1*(1-conj a*z)-(z-a)*(0-conj a*1))/(1-conj a*z)^2) z at hh
  have he : 1*(1-conj a*z)-(z-a)*(0-conj a*1)=1-conj a*a := by ring
  rw [he] at hh
  exact hh

lemma hasDerivAt_mobius_zero {a : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (mobius a) (1-conj a*a) 0 := by
  simpa using hasDerivAt_mobius ha (by simp : ‖(0:ℂ)‖<1)

lemma norm_mobius_self_deriv {a : ℂ} (ha : ‖a‖ < 1) :
    ‖(1-conj a*a)/(1-conj a*a)^2‖=1/(1-‖a‖^2) := by
  have hh : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  norm_cast
  rw [norm_div,norm_pow,Real.norm_of_nonneg hh.le]
  field_simp

lemma norm_mobius_zero_deriv {a : ℂ} (ha : ‖a‖ < 1) :
    ‖1-conj a*a‖=1-‖a‖^2 := by
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  norm_cast
  exact Real.norm_of_nonneg (by nlinarith [norm_nonneg a])

end StrictHotSpots.Riemann

noncomputable section
open Set Filter Metric Complex Function
open scoped Topology

namespace StrictHotSpots.Riemann

theorem exists_disk_biholomorphism {U : Set ℂ} (ho : IsOpen U)
    (hs : IsSimplyConnected U) (_hne : U.Nonempty) (hU : U ≠ univ) :
    ∃ Φ : OpenPartialHomeomorph ℂ ℂ, Φ.source = ball 0 1 ∧ Φ.target = U ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧ DifferentiableOn ℂ Φ.symm U ∧
      (∀ z ∈ ball (0:ℂ) 1, deriv Φ z ≠ 0) ∧
      (∀ w ∈ U, deriv Φ.symm w ≠ 0) := by
  obtain ⟨e, hes, het, hed, hesd, -, -⟩ := TauCeti.riemannMapping_openPartialHomeomorph ho hs hU
  have heinj : InjOn e U := hes ▸ e.injOn
  have hesinj : InjOn e.symm (ball 0 1) := het ▸ e.symm.injOn
  exact ⟨e.symm, by simpa using het, by simpa using hes, hesd, by simpa using hed,
    fun z hz => TauCeti.deriv_ne_zero_of_injOn hesd isOpen_ball hesinj hz,
    fun w hw => TauCeti.deriv_ne_zero_of_injOn hed ho heinj hw⟩

end StrictHotSpots.Riemann
end
end
end
end
end RiemannBiholomorphic

section RiemannDomain

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace StrictHotSpots.Conformal

lemma conjugate_contDiffOn {f : ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hd : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ (fun x : Plane => coordinate (f (coordinate.symm x)))
      (coordinate.symm ⁻¹' U) := by
  exact coordinate.contDiff.comp_contDiffOn
    (((hd.contDiffOn ho).restrict_scalars ℝ).comp coordinate.symm.contDiff.contDiffOn
      (fun _ hx => hx))

lemma conjugate_hasFDerivAt {f : ℂ → ℂ} {x : Plane}
    (hd : DifferentiableAt ℂ f (coordinate.symm x)) :
    HasFDerivAt (fun y : Plane => coordinate (f (coordinate.symm y)))
      (planeMul (deriv f (coordinate.symm x))) x :=
  coordinate.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    ((hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp x
      coordinate.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)

theorem exists_interior_chart {Ω : Set Plane} (ho : IsOpen Ω)
    (hs : IsSimplyConnected Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (d d' : Plane → ℂ),
      e.source = DiskH10.disk ∧ e.target = Ω ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, HasFDerivAt e (planeMul (d x)) x) ∧
      (∀ y ∈ e.target, HasFDerivAt e.symm (planeMul (d' y)) y) ∧
      (∀ x ∈ e.source, d x ≠ 0) ∧ (∀ y ∈ e.target, d' y ≠ 0) := by
  let U : Set ℂ := coordinate ⁻¹' Ω
  have hUo : IsOpen U := ho.preimage coordinate.continuous
  have hUs : IsSimplyConnected U :=
    coordinate.toHomeomorph.isSimplyConnected_preimage.mpr hs
  have hUne : U.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨coordinate.symm x,by simpa [U] using hx⟩
  have hproper : U ≠ univ := by
    intro hh
    have hu : Ω = univ := by
      apply eq_univ_of_forall
      intro x
      have hx : coordinate.symm x ∈ U := hh ▸ mem_univ _
      simpa [U] using hx
    exact NormedSpace.unbounded_univ ℝ Plane (hu ▸ hb)
  obtain ⟨Φ,hΦs,hΦt,hΦ,hΦi,hd,hd'⟩ :=
    Riemann.exists_disk_biholomorphism hUo hUs hUne hproper
  let e := planeChart Φ
  have hes : e.source = DiskH10.disk := by
    rw [planeChart_source,hΦs]
    ext x
    simp only [mem_preimage,mem_ball,dist_zero_right,coordinate.symm.norm_map,
      DiskH10.disk]
  have het : e.target = Ω := by
    rw [planeChart_target,hΦt]
    ext x
    simp [U]
  have heq : (e : Plane → Plane) = fun x => coordinate (Φ (coordinate.symm x)) := rfl
  have hiq : (e.symm : Plane → Plane) = fun x => coordinate (Φ.symm (coordinate.symm x)) := rfl
  have hsrc (x : Plane) (hx : x ∈ e.source) : coordinate.symm x ∈ ball (0:ℂ) 1 := by
    rwa [planeChart_source,hΦs] at hx
  have htgt (x : Plane) (hx : x ∈ e.target) : coordinate.symm x ∈ U := by
    rwa [planeChart_target,hΦt] at hx
  refine ⟨e,fun x => deriv Φ (coordinate.symm x),
    fun y => deriv Φ.symm (coordinate.symm y),hes,het,?_,?_,?_,?_,?_,?_⟩
  · rw [heq,planeChart_source,hΦs]
    exact conjugate_contDiffOn isOpen_ball hΦ
  · rw [hiq,planeChart_target,hΦt]
    exact conjugate_contDiffOn hUo hΦi
  · intro x hx
    rw [heq]
    exact conjugate_hasFDerivAt ((hΦ _ (hsrc x hx)).differentiableAt
      (isOpen_ball.mem_nhds (hsrc x hx)))
  · intro y hy
    rw [hiq]
    exact conjugate_hasFDerivAt ((hΦi _ (htgt y hy)).differentiableAt
      (hUo.mem_nhds (htgt y hy)))
  · intro x hx
    exact hd _ (hsrc x hx)
  · intro y hy
    exact hd' _ (htgt y hy)

end StrictHotSpots.Conformal
end
end RiemannDomain

section ConformalPotential

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace StrictHotSpots.Conformal

variable (e : OpenPartialHomeomorph Plane Plane) (d : Plane → ℂ)
variable (hd : ∀ x ∈ e.source, HasFDerivAt e (planeMul (d x)) x)

include hd in
lemma chartMeasure_univ : chartMeasure e d univ = volume e.target := by
  have hh := congrArg (fun ν : Measure Plane => ν univ) (map_chartMeasure e d hd)
  rw [Measure.map_apply_of_aemeasurable (chart_aemeasurable e d) MeasurableSet.univ] at hh
  simpa only [preimage_univ,Measure.restrict_apply_univ] using hh

include hd in
lemma chartMeasure_finite (hb : Bornology.IsBounded e.target) :
    IsFiniteMeasure (chartMeasure e d) :=
  ⟨(chartMeasure_univ e d hd).trans_lt hb.measure_lt_top⟩

def potentialMeasure (μ : ℝ) : Measure Plane :=
  ENNReal.ofReal μ • chartMeasure e d

lemma potentialMeasure_density {μ : ℝ} (hμ : 0 ≤ μ) :
    potentialMeasure e d μ = (volume.restrict e.source).withDensity
      (fun x => ENNReal.ofReal (μ*‖d x‖^2)) := by
  have hh := withDensity_smul' (μ:=volume.restrict e.source) (ENNReal.ofReal μ)
    (fun x => ENNReal.ofReal (‖d x‖^2)) ENNReal.ofReal_ne_top
  simpa only [potentialMeasure,chartMeasure,Pi.smul_def,smul_eq_mul,
    ENNReal.ofReal_mul hμ] using hh.symm

lemma potentialMeasure_integral {μ : ℝ} (hμ : 0 ≤ μ) (f : Plane → ℝ) :
    (∫ x, f x ∂potentialMeasure e d μ) = μ * ∫ x, f x ∂chartMeasure e d := by
  rw [potentialMeasure,integral_smul_measure,ENNReal.toReal_ofReal hμ,smul_eq_mul]

include hd in
lemma potentialMeasure_map (μ : ℝ) :
    (potentialMeasure e d μ).map e = ENNReal.ofReal μ • volume.restrict e.target := by
  rw [potentialMeasure,Measure.map_smul _ (chart_aemeasurable e d),map_chartMeasure e d hd]

include hd in
lemma potentialMeasure_finite (μ : ℝ) (hb : Bornology.IsBounded e.target) :
    IsFiniteMeasure (potentialMeasure e d μ) := by
  let := chartMeasure_finite e d hd hb
  exact Measure.smul_finite (chartMeasure e d) ENNReal.ofReal_ne_top

lemma scale_gap {μ L A B : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (h : L*A ≤ B) : μ*A ≤ (μ/L)*B := by
  have he : μ*A = (μ/L)*(L*A) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hL.ne']
  exact he ▸ mul_le_mul_of_nonneg_left h (div_pos hμ hL).le

include hd in

theorem potentialMeasure_subcritical (he : ContDiffOn ℝ ∞ e.symm e.target)
    (hb : Bornology.IsBounded e.target) (hne : e.target.Nonempty)
    (hμ : 0 < firstPositiveNeumannValue e.target) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ v : H10 e.open_source,
        (∫ x, (H10.value e.open_source v x)^2
          ∂potentialMeasure e d (firstPositiveNeumannValue e.target)) ≤
        δ*‖H10.grad e.open_source v‖^2 := by
  apply Exists.elim (weighted_subcritical e he d hd hb hne)
  intro L h
  refine ⟨firstPositiveNeumannValue e.target/L,div_pos hμ h.1,
    (div_lt_one h.1).mpr h.2.1,fun v => ?_⟩
  rw [potentialMeasure_integral e d hμ.le]
  exact scale_gap hμ h.1 (h.2.2 v)

theorem exists_actual_subcritical_potential {Ω : Set Plane} {u : Plane → ℝ}
    (hΩ : AdmissibleDomain Ω) (hu : InFirstNeumannEigenspace Ω u)
    (hu0 : ∃ x ∈ Ω, u x ≠ 0) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (d d' : Plane → ℂ),
      e.source = DiskH10.disk ∧ e.target = Ω ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, HasFDerivAt e (planeMul (d x)) x) ∧
      (∀ y ∈ e.target, HasFDerivAt e.symm (planeMul (d' y)) y) ∧
      (∀ x ∈ e.source, d x ≠ 0) ∧ (∀ y ∈ e.target, d' y ≠ 0) ∧
      IsFiniteMeasure (potentialMeasure e d (firstPositiveNeumannValue Ω)) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ v : H10 e.open_source,
          (∫ x, (H10.value e.open_source v x)^2
            ∂potentialMeasure e d (firstPositiveNeumannValue Ω)) ≤
          δ*‖H10.grad e.open_source v‖^2 := by
  apply Exists.elim (exists_interior_chart hΩ.2.1 hΩ.2.2.2.1 hΩ.1 hΩ.2.2.1)
  intro e h
  apply Exists.elim h
  intro d h
  apply Exists.elim h
  intro d' h
  have hes := h.1
  have het := h.2.1
  have he := h.2.2.1
  have he' := h.2.2.2.1
  have hd := h.2.2.2.2.1
  have hd' := h.2.2.2.2.2.1
  have hn := h.2.2.2.2.2.2.1
  have hn' := h.2.2.2.2.2.2.2
  have hb : Bornology.IsBounded e.target := het.symm ▸ hΩ.2.2.1
  have hne : e.target.Nonempty := het.symm ▸ hΩ.1
  have hμ : 0 < firstPositiveNeumannValue e.target :=
    het.symm ▸ firstPositiveNeumannValue_pos_of_eigenfunction hΩ hu hu0
  refine ⟨e,d,d',hes,het,he,he',hd,hd',hn,hn',
    potentialMeasure_finite e d hd _ hb,?_⟩
  have hh := potentialMeasure_subcritical e d hd he' hb hne hμ
  simpa only [het] using hh

end StrictHotSpots.Conformal
end
end ConformalPotential

section RiemannSchwarz

noncomputable section
open Set Filter Metric Function
open scoped Topology ComplexConjugate
namespace StrictHotSpots.Riemann

lemma mobius_neg_zero (z : ℂ) : mobius (-z) 0 = z := by simp

theorem schwarz_mobius_ball {f : ℂ → ℂ} {c x : ℂ} {r : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r))
    (hm : MapsTo f (ball c r) (ball 0 1)) (hx : x ∈ ball c r) :
    ‖mobius (f c) (f x)‖ ≤ dist x c / r := by
  have hr : 0 < r := nonempty_ball.mp ⟨x,hx⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  have hfc : ‖f c‖ < 1 := mem_ball_zero_iff.mp (hm hc)
  let g : ℂ → ℂ := fun y => mobius (f c) (f y)
  have hg0 : g c = 0 := mobius_self _
  have hgd : DifferentiableOn ℂ g (ball c r) := by
    intro y hy
    exact ((hasDerivAt_mobius hfc (mem_ball_zero_iff.mp (hm hy))).differentiableAt.comp y
      ((hd y hy).differentiableAt (isOpen_ball.mem_nhds hy))).differentiableWithinAt
  have hgm : MapsTo g (ball c r) (closedBall (g c) 1) := by
    intro y hy
    rw [hg0,mem_closedBall_zero_iff]
    exact (norm_mobius_lt hfc (mem_ball_zero_iff.mp (hm hy))).le
  have H := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hgm hx
  simpa only [g,hg0,dist_zero_right,one_div,div_eq_mul_inv,mul_comm,mul_one] using H

theorem schwarz_pick_deriv {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖deriv f z‖ * (1-‖z‖^2) ≤ 1-‖f z‖^2 := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hm hz)
  have hneg : ‖-z‖ < 1 := by simpa only [norm_neg] using hz'
  let g : ℂ → ℂ := fun w => mobius (f z) (f (mobius (-z) w))
  have hg0 : g 0 = 0 := by simp [g]
  have hgd (w : ℂ) (hw : w ∈ ball 0 1) : DifferentiableAt ℂ g w := by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hmw : mobius (-z) w ∈ ball 0 1 := mem_ball_zero_iff.mpr (norm_mobius_lt hneg hw')
    exact ((hasDerivAt_mobius hfz (mem_ball_zero_iff.mp (hm hmw))).differentiableAt.comp w
      (((hd _ hmw).differentiableAt (isOpen_ball.mem_nhds hmw)).comp _
        (hasDerivAt_mobius hneg hw').differentiableAt))
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    intro w hw
    rw [hg0,mem_closedBall_zero_iff]
    exact (norm_mobius_lt hfz (mem_ball_zero_iff.mp
      (hm (mem_ball_zero_iff.mpr (norm_mobius_lt hneg (mem_ball_zero_iff.mp hw)))))).le
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball
    (fun w hw => (hgd w hw).differentiableWithinAt) hgm (by norm_num : (0:ℝ)<1)
  have hdf : HasDerivAt f (deriv f z) (mobius (-z) (0:ℂ)) := by
    simpa only [mobius_neg_zero] using
      ((hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hinner : HasDerivAt (fun w : ℂ => f (mobius (-z) w))
      (deriv f z * (1-conj (-z)*(-z))) (0:ℂ) := by
    exact hdf.comp (0:ℂ) (hasDerivAt_mobius_zero hneg)
  have houter : HasDerivAt (mobius (f z))
      ((1-conj (f z)*f z)/(1-conj (f z)*f z)^2) (f (mobius (-z) (0:ℂ))) := by
    simpa only [mobius_neg_zero] using hasDerivAt_mobius hfz hfz
  have hd0 := houter.comp (0:ℂ) hinner
  change HasDerivAt g
    (((1-conj (f z)*f z)/(1-conj (f z)*f z)^2)*
      (deriv f z*(1-conj (-z)*(-z)))) 0 at hd0
  rw [hd0.deriv,norm_mul,norm_mul,norm_mobius_self_deriv hfz,
    norm_mobius_zero_deriv hneg,norm_neg] at hle
  have hpos : 0 < 1-‖f z‖^2 := by nlinarith [norm_nonneg (f z)]
  have hh : (‖deriv f z‖*(1-‖z‖^2))/(1-‖f z‖^2) ≤ 1 := by
    simpa only [one_div,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,one_mul] using hle
  exact (div_le_one hpos).mp hh

lemma mobius_deficit_identity {a y : ℂ} (ha : ‖a‖ < 1) (hy : ‖y‖ < 1) :
    (1-‖mobius a y‖^2)*‖1-conj a*y‖^2 = (1-‖a‖^2)*(1-‖y‖^2) := by
  have hn : ‖1-conj a*y‖ ≠ 0 := norm_ne_zero_iff.mpr (mobius_denom_ne ha hy)
  rw [mobius,norm_div,div_pow]
  calc
    _ = ‖1-conj a*y‖^2-‖y-a‖^2 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    _ = _ := mobius_norm_identity a y

lemma mobius_boundary_deficit {a y : ℂ} {m t : ℝ}
    (hm : m < 1) (ha : ‖a‖ ≤ m) (hy : ‖y‖ < 1)
    (ht : t < 1) (hmt : ‖mobius a y‖ ≤ t) :
    (1-m)^2*(1-t) ≤ 2*(1-‖y‖) := by
  have ha' : ‖a‖ < 1 := ha.trans_lt hm
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hmt
  have hm0 : 0 ≤ m := (norm_nonneg _).trans ha
  have hmul : ‖a‖*‖y‖ ≤ m :=
    (mul_le_of_le_one_right (norm_nonneg _) hy.le).trans ha
  have hden : 1-m ≤ ‖1-conj a*y‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (conj a*y)
    simp only [norm_one,norm_mul,_root_.Complex.norm_conj] at hh
    linarith
  have hden2 : (1-m)^2 ≤ ‖1-conj a*y‖^2 :=
    pow_le_pow_left₀ (by linarith) hden 2
  have hmt2 : ‖mobius a y‖^2 ≤ t := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hmt 2
    nlinarith
  have hn : 0 ≤ 1-‖mobius a y‖^2 := by nlinarith
  calc
    _ ≤ ‖1-conj a*y‖^2*(1-‖mobius a y‖^2) :=
      mul_le_mul hden2 (by linarith) (by linarith) (sq_nonneg _)
    _ = (1-‖a‖^2)*(1-‖y‖^2) :=
      (mul_comm _ _).trans (mobius_deficit_identity ha' hy)
    _ ≤ 1-‖y‖^2 := mul_le_of_le_one_left
      (by nlinarith [norm_nonneg y]) (by nlinarith [sq_nonneg ‖a‖])
    _ ≤ 2*(1-‖y‖) := by nlinarith [sq_nonneg (1-‖y‖)]

theorem disk_distance_from_interior_ball {f : ℂ → ℂ} {c x : ℂ} {r m : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r))
    (hf : MapsTo f (ball c r) (ball 0 1)) (hx : x ∈ ball c r)
    (hm : m < 1) (hfc : ‖f c‖ ≤ m) :
    (1-m)^2*(r-dist x c) ≤ 2*r*(1-‖f x‖) := by
  have hr : 0 < r := nonempty_ball.mp ⟨x,hx⟩
  have ht : dist x c/r < 1 := (div_lt_one hr).mpr hx
  have H := mobius_boundary_deficit hm hfc (mem_ball_zero_iff.mp (hf hx)) ht
    (schwarz_mobius_ball hd hf hx)
  have H' := mul_le_mul_of_nonneg_left H hr.le
  have hcancel : r*((1-m)^2*(1-dist x c/r)) = (1-m)^2*(r-dist x c) := by
    field_simp
  rw [hcancel] at H'
  nlinarith only [H']

end StrictHotSpots.Riemann
end
end RiemannSchwarz

end OAI
