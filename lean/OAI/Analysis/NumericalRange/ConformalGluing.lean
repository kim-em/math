import OAI.Analysis.NumericalRange.HerglotzReflection

namespace OAI

noncomputable section

namespace CompleteCrouzeix

universe u_1 u_2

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
section

theorem analytic_open_gluing {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    (he : EqOn f g (U ∩ V)) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (U ∪ V) ∧ EqOn q f U ∧ EqOn q g V := by
  classical
  let q := fun z => if z ∈ U then f z else g z
  have hqf : EqOn q f U := fun _ hz => ite_eq_left hz
  have hqg : EqOn q g V := by
    intro z hz
    dsimp [q]
    split_ifs with hi
    · exact he ⟨hi,hz⟩
    · rfl
  refine ⟨q,?_,hqf,hqg⟩
  intro z hz
  rcases hz with hz | hz
  · apply (hf z hz).congr
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hqf hw).symm
  · apply (hg z hz).congr
    filter_upwards [hV.mem_nhds hz] with w hw
    exact (hqg hw).symm

theorem noncritical_holomorphic_inverse {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hinj : InjOn f U)
    (hd : ∀ z ∈ U, deriv f z ≠ 0) :
    IsOpen (f '' U) ∧ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (f '' U) ∧
      MapsTo g (f '' U) U ∧ (∀ z ∈ U, g (f z) = z) ∧
      (∀ w ∈ f '' U, f (g w) = w) := by
  classical
  have hopen : ∀ s ⊆ U, IsOpen s → IsOpen (f '' s) := by
    intro s hsU hs
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    rw [← (hf z (hsU hz)).hasStrictDerivAt.map_nhds_eq (hd z (hsU hz))]
    exact image_mem_map (hs.mem_nhds hz)
  let e₀ := hinj.toPartialEquiv f U
  have ho : IsOpenMap (e₀.source.domRestrict e₀) := by
    intro s hs
    have hsub : (Subtype.val '' s : Set ℂ) ⊆ U := by
      rintro _ ⟨z,hz,rfl⟩
      exact z.property
    have hh := hopen (Subtype.val '' s) hsub (hU.isOpenMap_subtype_val s hs)
    convert hh using 1
    exact (Set.image_image f Subtype.val s).symm
  let e : OpenPartialHomeomorph ℂ ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hf.continuousOn ho hU
  have hg : AnalyticOnNhd ℂ (e.symm : ℂ → ℂ) e.target := by
    apply DifferentiableOn.analyticOnNhd _ e.open_target
    intro w hw
    have hz := e.map_target hw
    have hi := (hf (e.symm w) hz).hasStrictDerivAt.to_local_left_inverse
      (hd _ hz) (e.eventually_left_inverse hz)
    have hew : f (e.symm w) = w := e.right_inv hw
    rw [hew] at hi
    exact hi.hasDerivAt.differentiableAt.differentiableWithinAt
  exact ⟨hopen U Subset.rfl hU,e.symm,hg,e.symm.mapsTo,(fun z hz => e.left_inv hz),(fun w hw => e.right_inv hw)⟩


open Set Filter Metric Complex
open scoped Topology

theorem conformal_chart_extension {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (hfa : AnalyticOnNhd ℂ f U)
    (hf : MapsTo f U (ball 0 1)) (hg : ContinuousOn g (ball 0 1))
    (hgU : MapsTo g (ball 0 1) U) (hgf : ∀ z ∈ U, g (f z) = z)
    {χ : ℂ → ℂ} (hχa : AnalyticOnNhd ℂ χ (ball 0 2))
    (hχi : InjOn χ (ball 0 2)) (hχd : ∀ z ∈ ball 0 2, deriv χ z ≠ 0)
    (hside : ∀ z ∈ ball 0 2, χ z ∈ U ↔ 0 < z.im)
    (hboundary : ∀ z ∈ ball 0 2, z.im = 0 → χ z ∈ frontier U)
    (hn : ∀ z ∈ upperClosedDisk, 0 < z.im → f (χ z) ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ χ 0 ∈ V ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧ deriv F (χ 0) ≠ 0 ∧
        EqOn F f (V ∩ U) := by
  have h12 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hca : ∀ z ∈ upperClosedDisk, 0 < z.im → AnalyticAt ℂ (f ∘ χ) z := by
    intro z hz him
    exact (hfa _ ((hside z (h12 hz.1)).mpr him)).comp (hχa z (h12 hz.1))
  obtain ⟨G,hGa,hGn,hGd,hGe⟩ := conformal_reflection_upperDisk hca hn
    (fun z hz him => mem_ball_zero_iff.mp (hf ((hside z (h12 hz.1)).mpr him))) (by
      intro p hp hpi
      have hp2 := h12 hp.1
      have hb := conformal_modulus_boundary hU hf hg hgU hgf (hboundary p hp2 hpi)
      apply hb.comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(hχa p hp2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hp2)] with z him hz
      exact (hside z hz).mpr him)
  obtain ⟨ho,ψ,hψa,hψto,hψχ,hχψ⟩ := noncritical_holomorphic_inverse isOpen_ball hχa hχi hχd
  let V := χ '' ball (0 : ℂ) 1
  have hVsub : V ⊆ χ '' ball 0 2 := image_mono (ball_subset_ball (by norm_num))
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    have hz2 := (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hz
    rw [← (hχa z hz2).hasStrictDerivAt.map_nhds_eq (hχd z hz2)]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  have h02 : (0 : ℂ) ∈ ball 0 2 := by simp
  have hψ0 : ψ (χ 0) = 0 := hψχ 0 h02
  have hpV : χ 0 ∈ V := ⟨0,by simp,rfl⟩
  have hψd : deriv ψ (χ 0) ≠ 0 := by
    have hc := ((hψa _ (hVsub hpV)).differentiableAt.hasDerivAt).comp 0
      ((hχa 0 h02).differentiableAt.hasDerivAt)
    have he : (ψ ∘ χ) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [isOpen_ball.mem_nhds h02] with z hz
      exact hψχ z hz
    have hd := (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id 0)
    intro h
    simp [h] at hd
  refine ⟨V,hVo,hpV,G ∘ ψ,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hw2 := (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hw
    apply (hGa w hw).comp_of_eq (hψa _ ⟨w,hw2,rfl⟩)
    exact hψχ w hw2
  · have hd := ((hGa 0 (by simp)).differentiableAt.hasDerivAt).comp_of_eq (χ 0)
      ((hψa _ (hVsub hpV)).differentiableAt.hasDerivAt) hψ0.symm
    rw [hd.deriv]
    exact mul_ne_zero hGd hψd
  · rintro z ⟨⟨w,hw,rfl⟩,hwu⟩
    have hw2 := (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hw
    dsimp only [Function.comp_def]
    rw [hψχ w hw2]
    exact hGe ⟨hw,(hside w hw2).mp hwu⟩

end

open Set Filter Metric Complex
open scoped Topology
section

theorem analytic_family_gluing {ι : Type u_1} (U : ι → Set ℂ)
    (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (U i))
    (he : ∀ i j, EqOn (f i) (f j) (U i ∩ U j)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (⋃ i, U i) ∧ ∀ i, EqOn F (f i) (U i) := by
  classical
  let F : ℂ → ℂ := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have hFe (i : ι) : EqOn F (f i) (U i) := by
    intro z hz
    have hh : ∃ i, z ∈ U i := ⟨i,hz⟩
    rw [show F z = f hh.choose z by simp only [F,dite_eq_left hh]]
    exact he hh.choose i ⟨hh.choose_spec,hz⟩
  refine ⟨F,?_,hFe⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  apply (hf i z hi).congr
  filter_upwards [(hU i).mem_nhds hi] with w hw
  exact (hFe i hw).symm

lemma analytic_boundary_lens_agreement {U : Set ℂ} (hU : IsOpen U)
    {p q : ℂ} (hp : p ∈ frontier U) (hq : q ∈ frontier U)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {F G f : ℂ → ℂ} (hFa : AnalyticOnNhd ℂ F (ball p r))
    (hGa : AnalyticOnNhd ℂ G (ball q s))
    (hFe : EqOn F f (ball p r ∩ U)) (hGe : EqOn G f (ball q s ∩ U))
    (hm : (ball p (r/3) ∩ ball q (s/3)).Nonempty) :
    EqOn F G (ball p r ∩ ball q s) := by
  have hc : IsPreconnected (ball p r ∩ ball q s) :=
    ((convex_ball p r).inter (convex_ball q s)).isPreconnected
  have hopen : IsOpen (ball p r ∩ ball q s) := isOpen_ball.inter isOpen_ball
  have hmeet : (ball p r ∩ ball q s ∩ U).Nonempty := by
    obtain ⟨z,hzp,hzq⟩ := hm
    have hpq : dist p q < (r+s)/3 := by
      calc dist p q ≤ dist p z + dist z q := dist_triangle _ _ _
        _ < r/3+s/3 := add_lt_add (by simpa only [mem_ball,dist_comm] using hzp) hzq
        _ = (r+s)/3 := by ring
    rcases le_total s r with hsr | hrs
    · have hmem : q ∈ ball p r ∩ ball q s := by
        constructor
        · rw [mem_ball,dist_comm]
          linarith
        · exact mem_ball_self hs
      exact (mem_closure_iff.mp hq.1 _ hopen hmem)
    · have hmem : p ∈ ball p r ∩ ball q s := by
        constructor
        · exact mem_ball_self hr
        · rw [mem_ball]
          linarith
      exact (mem_closure_iff.mp hp.1 _ hopen hmem)
  obtain ⟨z,hz,hzu⟩ := hmeet
  apply (hFa.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hGa.mono inter_subset_right) hc hz
  filter_upwards [(hopen.inter hU).mem_nhds ⟨hz,hzu⟩] with w hw
  exact (hFe ⟨hw.1.1,hw.2⟩).trans (hGe ⟨hw.1.2,hw.2⟩).symm

theorem analytic_boundary_patch {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hd : ∀ z ∈ U, deriv f z ≠ 0)
    (hloc : ∀ p ∈ frontier U, ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧ deriv F p ≠ 0 ∧ EqOn F f (V ∩ U)) :
    ∃ W : Set ℂ, IsOpen W ∧ closure U ⊆ W ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F W ∧ EqOn F f U ∧ ∀ z ∈ closure U, deriv F z ≠ 0 := by
  classical
  have hballs (p : frontier U) : ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (ball (p : ℂ) r) ∧ deriv F p ≠ 0 ∧
      EqOn F f (ball (p : ℂ) r ∩ U) := by
    obtain ⟨V,hVo,hp,F,hFa,hFd,hFe⟩ := hloc p p.property
    obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hVo p hp
    exact ⟨r,hr,F,hFa.mono hrV,hFd,fun z hz => hFe ⟨hrV hz.1,hz.2⟩⟩
  choose r hr g hga hgd hge using hballs
  let V : Option (frontier U) → Set ℂ := fun i => match i with
    | none => U
    | some p => ball (p : ℂ) (r p/3)
  let G : Option (frontier U) → ℂ → ℂ := fun i => match i with
    | none => f
    | some p => g p
  have hvo (i) : IsOpen (V i) := by cases i <;> simp only [V]; exact hU; exact isOpen_ball
  have hga' (i) : AnalyticOnNhd ℂ (G i) (V i) := by
    cases i with
    | none => exact hf
    | some p => exact (hga p).mono (ball_subset_ball (by have := hr p; linarith))
  have hcompat (i j) : EqOn (G i) (G j) (V i ∩ V j) := by
    cases i with
    | none =>
      cases j with
      | none => exact fun _ _ => rfl
      | some q =>
        intro z hz
        exact (hge q ⟨ball_subset_ball (by have := hr q; linarith) hz.2,hz.1⟩).symm
    | some p =>
      cases j with
      | none =>
        intro z hz
        exact hge p ⟨ball_subset_ball (by have := hr p; linarith) hz.1,hz.2⟩
      | some q =>
        intro z hz
        have he := analytic_boundary_lens_agreement hU p.property q.property
          (hr p) (hr q) (hga p) (hga q) (hge p) (hge q) ⟨z,hz⟩
        exact he ⟨ball_subset_ball (by have := hr p; linarith) hz.1,
          ball_subset_ball (by have := hr q; linarith) hz.2⟩
  obtain ⟨F,hFa,hFe⟩ := analytic_family_gluing V hvo G hga' hcompat
  refine ⟨⋃ i, V i,isOpen_iUnion hvo,?_,F,hFa,hFe none,?_⟩
  · intro z hz
    by_cases hzu : z ∈ U
    · exact mem_iUnion.mpr ⟨none,hzu⟩
    · have hzf : z ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hz,hzu⟩
      exact mem_iUnion.mpr ⟨some ⟨z,hzf⟩,mem_ball_self (div_pos (hr ⟨z,hzf⟩) (by norm_num))⟩
  · intro z hz
    by_cases hzu : z ∈ U
    · have he : F =ᶠ[𝓝 z] f := Filter.Eventually.mono (hU.mem_nhds hzu) (hFe none)
      rw [he.deriv_eq]
      exact hd z hzu
    · have hzf : z ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hz,hzu⟩
      let p : frontier U := ⟨z,hzf⟩
      have hp : z ∈ V (some p) := mem_ball_self (div_pos (hr p) (by norm_num))
      have he : F =ᶠ[𝓝 z] g p := Filter.Eventually.mono ((hvo (some p)).mem_nhds hp) (hFe (some p))
      rw [he.deriv_eq]
      exact hgd p

end

open Set Metric Filter Topology

def NormalizedUnivalent (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ InjOn f U ∧ MapsTo f U (ball 0 1) ∧ f a = 0


end CompleteCrouzeix

end

end OAI
