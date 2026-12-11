import Mathlib
import OAI.Analysis.SymmetricDomains.CompactPeakRatio
import TauCeti.Analysis.Complex.Conformal.Hurwitz

namespace OAI


namespace Release061
open Set Filter Metric
open scoped Topology

theorem hurwitz_zero_interior {S : Set ℂ} (hS : IsOpen S)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hfg : TendstoLocallyUniformlyOn f g atTop S)
    (hf : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j) S)
    (hne : ∀ᶠ j in atTop, ∀ z ∈ S, f j z ≠ 0)
    {p : ℂ} (hp : p ∈ S) (hgp : g p = 0) :
    ∀ᶠ z in 𝓝 p, g z = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hS p hp
  rcases TauCeti.hurwitz isOpen_ball (convex_ball p r).isPreconnected
      (hf.mono fun _ h => h.mono hsub) (hfg.mono hsub)
      (hne.mono fun _ h z hz => h z (hsub hz)) with h | h
  · exact absurd hgp (h p (mem_ball_self hr))
  · filter_upwards [ball_mem_nhds p hr] with z hz using h z hz

theorem hurwitz_zero_interior_finiteDim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} (hS : IsOpen S) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hfg : TendstoLocallyUniformlyOn f g atTop S)
    (hf : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j) S)
    (hne : ∀ᶠ j in atTop, ∀ z ∈ S, f j z ≠ 0)
    {p : E} (hp : p ∈ S) (hgp : g p = 0) :
    ∀ᶠ z in 𝓝 p, g z = 0 := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hp)
  filter_upwards [ball_mem_nhds p (half_pos hR)] with y hy
  let l : ℂ → E := fun z => p+z • (y-p)
  have hl : Differentiable ℂ l := by
    intro z
    exact (differentiableAt_const p).add (differentiableAt_id.smul_const _)
  have hm : MapsTo l (ball 0 2) S := by
    intro z hz
    apply hsub
    rw [mem_ball,dist_eq_norm]
    have hy' : ‖y-p‖ < R/2 := by simpa only [mem_ball,dist_eq_norm] using hy
    have hz' : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
    simp only [l,add_sub_cancel_left,norm_smul]
    nlinarith [norm_nonneg z,norm_nonneg (y-p)]
  have hconv := hfg.comp l hm hl.continuous.continuousOn
  have hdiff : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j ∘ l) (ball 0 2) :=
    hf.mono fun j hj => hj.comp hl.differentiableOn hm
  have hnonzero : ∀ᶠ j in atTop, ∀ z ∈ ball 0 2, (f j ∘ l) z ≠ 0 :=
    hne.mono fun j hj z hz => hj (l z) (hm hz)
  have h0 : (g ∘ l) 0 = 0 := by simpa [l] using hgp
  have he := hurwitz_zero_interior isOpen_ball hconv hdiff hnonzero
    (mem_ball_self (by norm_num : (0:ℝ)<2)) h0
  have hg := (hconv.differentiableOn hdiff isOpen_ball).analyticOnNhd isOpen_ball
  have hall := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) he
  have h1 := hall (by norm_num : (1:ℂ) ∈ ball 0 2)
  simpa [l,Function.comp_def] using h1

theorem hurwitz_zero_free_or_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} (hS : IsOpen S) (hconn : IsPreconnected S)
    {f : ℕ → E → ℂ} {g : E → ℂ}
    (hfg : TendstoLocallyUniformlyOn f g atTop S)
    (hf : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j) S)
    (hne : ∀ᶠ j in atTop, ∀ z ∈ S, f j z ≠ 0) :
    (∀ z ∈ S, g z ≠ 0) ∨ (∀ z ∈ S, g z = 0) := by
  by_cases hn : ∀ z ∈ S, g z ≠ 0
  · exact Or.inl hn
  right
  push Not at hn
  obtain ⟨p,hp,hgp⟩ := hn
  have hc := hfg.continuousOn (hf.mono fun _ hj => hj.continuousOn).frequently
  let Z := {z | z ∈ S ∧ g z = 0}
  let N := {z | z ∈ S ∧ g z ≠ 0}
  have hZ : IsOpen Z := isOpen_iff_mem_nhds.mpr fun z hz =>
    inter_mem (hS.mem_nhds hz.1)
      (hurwitz_zero_interior_finiteDim hS hfg hf hne hz.1 hz.2)
  have hN : IsOpen N := isOpen_iff_mem_nhds.mpr fun z hz =>
    inter_mem (hS.mem_nhds hz.1)
      (((hc z hz.1).continuousAt (hS.mem_nhds hz.1)).eventually_ne hz.2)
  have hdis : Disjoint Z N := Set.disjoint_left.mpr fun _ hz hn => hn.2 hz.2
  have hcover : S ⊆ Z ∪ N := by
    intro z hz
    by_cases hg : g z = 0
    · exact Or.inl ⟨hz,hg⟩
    · exact Or.inr ⟨hz,hg⟩
  have hsub := hconn.subset_left_of_subset_union hZ hN hdis hcover
    ⟨p,hp,hp,hgp⟩
  exact fun z hz => (hsub hz).2

end Release061



end OAI
