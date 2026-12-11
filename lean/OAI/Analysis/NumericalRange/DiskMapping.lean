import OAI.Analysis.NumericalRange.ConformalGluing
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization

namespace OAI

noncomputable section

namespace CompleteCrouzeix

open Complex Metric Set Filter Real
open scoped Topology ComplexConjugate
open Complex InnerProductSpace Metric Set Filter
open scoped Topology ComplexConjugate
open Complex InnerProductSpace Metric Set Filter
open scoped Topology ComplexConjugate
open Complex InnerProductSpace Metric Set Filter
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology
open Set Filter Metric Complex
open scoped Topology
open Set Filter Metric Complex
open scoped Topology
open Set Metric Filter Topology

open Set Metric Filter Topology
section

theorem bounded_riemann_mapping {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsSimplyConnected U) (hUb : Bornology.IsBounded U) {a : ℂ} (ha : a ∈ U) :
    ∃ f, NormalizedUnivalent U a f ∧ deriv f a ≠ 0 ∧ f '' U = ball 0 1 := by
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hUb)
  obtain ⟨f, hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn hU hUc hne ha
  exact ⟨f, ⟨hf.differentiableOn, hf.injOn, hf.mapsTo, hf.map_base⟩,
    hf.deriv_ne_zero_base, hf.image_eq⟩

end

open Set Filter Topology Complex

theorem holomorphic_injective_inverse {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (_hconn : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hinj : InjOn f U)
    {a : ℂ} (_ha : a ∈ U) (_hda : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (f '' U) ∧
      MapsTo g (f '' U) U ∧ (∀ z ∈ U, g (f z) = z) ∧
      (∀ w ∈ f '' U, f (g w) = w) ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  refine ⟨Function.invFunOn f U, (hf.differentiableOn.invFunOn hU hinj).analyticOnNhd
      (TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf.differentiableOn hinj), ?_,
    fun z hz => hinj.leftInvOn_invFunOn hz, ?_,
    fun z hz => TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn hU hinj hz⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Function.invFunOn_mem ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Function.invFunOn_eq ⟨z, hz, rfl⟩

open Complex
lemma analytic_local_inverse_neighborhood {F : ℂ → ℂ} {p : ℂ}
    (ha : AnalyticAt ℂ F p) (hd : deriv F p ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ IsOpen (F '' V) ∧
      ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ (F '' V) ∧
        (∀ z ∈ V, ψ (F z) = z) ∧ (∀ w ∈ F '' V, F (ψ w) = w) := by
  have he : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ F z ∧ deriv F z ≠ 0 ∧
      ha.hasStrictDerivAt.localInverse F (deriv F p) p hd (F z) = z := by
    filter_upwards [ha.eventually_analyticAt,ha.deriv.continuousAt.eventually_ne hd,
      ha.hasStrictDerivAt.eventually_left_inverse hd] with z hza hzd hze
    exact ⟨hza,hzd,hze⟩
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp he
  have hi : InjOn F (ball p r) := by
    intro x hx y hy hxy
    rw [← (hrV hx).2.2, ← (hrV hy).2.2,hxy]
  obtain ⟨ho,ψ,hψa,hψto,hψF,hFψ⟩ := noncritical_holomorphic_inverse
    isOpen_ball (fun z hz => (hrV hz).1) hi (fun z hz => (hrV hz).2.1)
  exact ⟨ball p r,isOpen_ball,mem_ball_self hr,ho,ψ,hψa,hψF,hFψ⟩

lemma conformal_extension_boundary_norm {U : Set ℂ} (hU : IsOpen U)
    {f g F : ℂ → ℂ} (hf : MapsTo f U (ball 0 1))
    (hg : ContinuousOn g (ball 0 1)) (hgU : MapsTo g (ball 0 1) U)
    (hgf : ∀ z ∈ U, g (f z) = z) (he : EqOn F f U)
    {p : ℂ} (hp : p ∈ frontier U) (hFc : ContinuousAt F p) : ‖F p‖ = 1 := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hp.1
  have hlim := conformal_modulus_boundary hU hf hg hgU hgf hp
  have heq : (fun z => ‖F z‖) =ᶠ[𝓝[U] p] (fun z => ‖f z‖) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [he hz]
  exact tendsto_nhds_unique (hFc.norm.tendsto.mono_left nhdsWithin_le_nhds)
    (hlim.congr' heq.symm)

theorem conformal_inverse_boundary_limit {U : Set ℂ} (hU : IsOpen U)
    {F g : ℂ → ℂ} (hf : MapsTo F U (ball 0 1))
    (hgf : ∀ z ∈ U, g (F z) = z)
    (hb : ∀ z ∈ frontier U, ‖F z‖ = 1)
    {p : ℂ} (hp : p ∈ frontier U) (ha : AnalyticAt ℂ F p)
    (hd : deriv F p ≠ 0) : Tendsto g (𝓝[ball 0 1] (F p)) (𝓝 p) := by
  obtain ⟨V,hVo,hpV,hWo,ψ,hψa,hψF,hFψ⟩ := analytic_local_inverse_neighborhood ha hd
  have hpW : F p ∈ F '' V := ⟨p,hpV,rfl⟩
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hWo (F p) hpW
  let L := ball (F p) r ∩ ball (0 : ℂ) 1
  have hLc : IsPreconnected L := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hψc : ContinuousOn ψ L := hψa.continuousOn.mono (fun _ hz => hrW hz.1)
  have hpc : IsPreconnected (ψ '' L) := hLc.image ψ hψc
  have hmeet : (ψ '' L ∩ U).Nonempty := by
    have hN : V ∩ F ⁻¹' ball (F p) r ∈ 𝓝 p :=
      inter_mem (hVo.mem_nhds hpV) (ha.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
    obtain ⟨z,hz,hzu⟩ := mem_closure_iff_nhds.mp hp.1 _ hN
    refine ⟨z,⟨F z,⟨hz.2,hf hzu⟩,hψF z hz.1⟩,hzu⟩
  have hto : MapsTo ψ L U := by
    have hs : ψ '' L ⊆ U := hpc.subset_of_closure_inter_subset hU hmeet (by
      rintro z ⟨hzc,ζ,hζ,rfl⟩
      by_contra hn
      have hzb : ψ ζ ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hzc,hn⟩
      have hh := hb _ hzb
      rw [hFψ ζ (hrW hζ.1)] at hh
      have hl := mem_ball_zero_iff.mp hζ.2
      linarith)
    exact fun z hz => hs ⟨z,hz,rfl⟩
  have he : g =ᶠ[𝓝[ball 0 1] (F p)] ψ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))] with z hz hzr
    have hh := hgf (ψ z) (hto ⟨hzr,hz⟩)
    rwa [hFψ z (hrW hzr)] at hh
  have hlim := (hψa _ hpW).continuousAt.tendsto.mono_left
    (show 𝓝[ball 0 1] (F p) ≤ 𝓝 (F p) from nhdsWithin_le_nhds)
  rw [hψF p hpV] at hlim
  exact hlim.congr' he.symm

theorem conformal_extension_injOn_closure {U : Set ℂ} (hU : IsOpen U)
    {F g : ℂ → ℂ} (hf : MapsTo F U (ball 0 1))
    (hgf : ∀ z ∈ U, g (F z) = z)
    (hb : ∀ z ∈ frontier U, ‖F z‖ = 1)
    (ha : AnalyticOnNhd ℂ F (closure U)) (hd : ∀ z ∈ closure U, deriv F z ≠ 0) :
    InjOn F (closure U) := by
  intro p hp q hq he
  by_cases hpu : p ∈ U
  · by_cases hqu : q ∈ U
    · rw [← hgf p hpu, ← hgf q hqu,he]
    · have hqb : q ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hq,hqu⟩
      have hh := mem_ball_zero_iff.mp (hf hpu)
      rw [he,hb q hqb] at hh
      exact (lt_irrefl _ hh).elim
  · have hpb : p ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hp,hpu⟩
    by_cases hqu : q ∈ U
    · have hh := mem_ball_zero_iff.mp (hf hqu)
      rw [← he,hb p hpb] at hh
      exact (lt_irrefl _ hh).elim
    · have hqb : q ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hq,hqu⟩
      have hFp : F p ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
        simp [hb p hpb]
      have := mem_closure_iff_nhdsWithin_neBot.mp hFp
      have hlp := conformal_inverse_boundary_limit hU hf hgf hb hpb (ha p hp) (hd p hp)
      have hlq := conformal_inverse_boundary_limit hU hf hgf hb hqb (ha q hq) (hd q hq)
      rw [← he] at hlq
      exact tendsto_nhds_unique hlp hlq


end CompleteCrouzeix

end

end OAI
