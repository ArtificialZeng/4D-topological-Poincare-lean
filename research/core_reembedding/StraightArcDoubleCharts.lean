import StraightArcWholeMove
import DifferentialNormalComplement

/-! The arbitrarily narrow actual Casson move supplies the differential data
and whole-image normal charts consumed by the complement fundamental-group
theorem. Normal charts and transverse derivatives are outputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.StraightArcDoubleCharts
open Set Filter Metric Topology
open StraightArcCassonMove StraightArcWholeMove
open Poincare4D.CoreNormalImmersionAtlas
open scoped ContDiff

theorem contDiff_exitSheet : ContDiff ℝ ∞ exitSheet :=
  (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul contDiff_const)).prodMk
    (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

theorem new_double_differential_data
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f : N → M) (g : C(N,M)) (r : ℝ) (hr : 0 < r)
    (hab : Disjoint a.source b.source)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (hfixed : ∀ x, x ∉ a.source → g x = f x)
    (s : ℝ) (hs : s = r ∨ s = -r)
    (hp : (s : ℂ) ∈ a.target) (hn : (s : ℂ)*Complex.I ∈ b.target) :
    DifferentialNormalComplement.DoubleDifferentialData g (g (a.symm (s : ℂ))) := by
  let p : ℂ := s
  let n : ℂ := (s : ℂ)*Complex.I
  let v := move r hr 1 p
  let ap := (Homeomorph.addLeft p).toOpenPartialHomeomorph.trans a.symm
  let bn := (Homeomorph.addLeft n).toOpenPartialHomeomorph.trans b.symm
  let cv := (Homeomorph.addLeft v).toOpenPartialHomeomorph.trans D
  have hba {x : N} (hx : x ∈ b.source) : x ∉ a.source :=
    fun hx' => Set.disjoint_left.mp hab hx' hx
  have he : move r hr 1 p = exitSheet n := by
    apply (final_intersections r hr p n).mpr
    rcases hs with h|h
    · left; simp [p,n,h]
    · right; simp [p,n,h]
  have hp0 : (0 : ℂ) ∈ ap.source := by
    change 0 ∈ univ ∧ p+0 ∈ a.target
    exact ⟨mem_univ _,by simpa only [add_zero] using hp⟩
  have hn0 : (0 : ℂ) ∈ bn.source := by
    change 0 ∈ univ ∧ n+0 ∈ b.target
    exact ⟨mem_univ _,by simpa only [add_zero] using hn⟩
  have hvD : v ∈ D.source := by
    have hh := htrace (a.symm p) (a.map_target hp)
    rw [a.right_inv (show p ∈ a.target from hp)] at hh
    exact hh
  have hv0 : (0 : Ambient) ∈ cv.source := by
    change 0 ∈ univ ∧ v+0 ∈ D.source
    exact ⟨mem_univ _,by simpa only [add_zero] using hvD⟩
  have hap0 : ap 0 = a.symm p := by change a.symm (p+0)=_; rw [add_zero]
  have hbn0 : bn 0 = b.symm n := by change b.symm (n+0)=_; rw [add_zero]
  have hcv0 : cv 0 = D v := by change D (v+0)=_; rw [add_zero]
  have hgp : g (ap 0) = D v := by rw [hap0,hlocal _ (a.map_target hp),a.right_inv hp]
  have hgn : g (bn 0) = D v := by
    rw [hbn0,hfixed _ (hba (b.map_target hn)),hexit _ (b.map_target hn),b.right_inv hn,← he]
  have hfiber : ∀ x, g x = cv 0 → x = ap 0 ∨ x = bn 0 := by
    intro x hx
    rw [hcv0] at hx
    by_cases hxa : x ∈ a.source
    · left
      have hx' : a x = p := move_injective r hr 1
        (D.injOn (htrace x hxa) hvD ((hlocal x hxa).symm.trans hx))
      rw [hap0,← hx',a.left_inv hxa]
    · right
      have hxD : f x ∈ D.target := by rw [← hfixed x hxa,hx]; exact D.map_source hvD
      have hxb : x ∈ b.source := (hclean hxD).resolve_left hxa
      have hh : move r hr 1 p = exitSheet (b x) := by
        apply D.injOn hvD (hexitD x hxb)
        rw [← hexit x hxb,← hfixed x hxa]
        exact hx.symm
      have hb : b x = n := by
        rcases (final_intersections r hr p (b x)).mp hh with h|h
        · exact h.2.trans (by change (r : ℂ)*Complex.I=p*Complex.I; rw [h.1])
        · exact h.2.trans (by change (-r : ℂ)*Complex.I=p*Complex.I; rw [h.1])
      rw [hbn0,← hb,b.left_inv hxb]
  have hsMove : ContDiff ℝ ∞ (move r hr 1) :=
    (contDiff_move r hr).comp (contDiff_const.prodMk contDiff_id)
  have hcoordsA : WholeDoubleChart.branchCoordinates g ap cv =ᶠ[𝓝 0]
      (fun u : ℂ => move r hr 1 (p+u)-v) := by
    have ho : IsOpen {u : ℂ | p+u ∈ a.target} :=
      a.open_target.preimage (continuous_const.add continuous_id)
    filter_upwards [ho.mem_nhds (by simpa only [mem_ofPred_eq,add_zero] using hp)] with u hu
    change -v + D.symm (g (a.symm (p+u))) = move r hr 1 (p+u)-v
    rw [hlocal _ (a.map_target hu),a.right_inv hu,D.left_inv (by
      simpa only [a.right_inv hu] using htrace _ (a.map_target hu))]
    abel
  have hcoordsB : WholeDoubleChart.branchCoordinates g bn cv =ᶠ[𝓝 0]
      (fun u : ℂ => exitSheet (n+u)-v) := by
    have ho : IsOpen {u : ℂ | n+u ∈ b.target} :=
      b.open_target.preimage (continuous_const.add continuous_id)
    filter_upwards [ho.mem_nhds (by simpa only [mem_ofPred_eq,add_zero] using hn)] with u hu
    change -v + D.symm (g (b.symm (n+u))) = exitSheet (n+u)-v
    rw [hfixed _ (hba (b.map_target hu)),hexit _ (b.map_target hu),b.right_inv hu,D.left_inv (by
      simpa only [b.right_inv hu] using hexitD _ (b.map_target hu))]
    abel
  have hsA : ContDiff ℝ 1 (fun u : ℂ => move r hr 1 (p+u)-v) :=
    ((hsMove.comp (contDiff_const.add contDiff_id)).sub contDiff_const).of_le (by simp)
  have hsB : ContDiff ℝ 1 (fun u : ℂ => exitSheet (n+u)-v) :=
    ((contDiff_exitSheet.comp (contDiff_const.add contDiff_id)).sub contDiff_const).of_le (by simp)
  have hdA : fderiv ℝ (fun u : ℂ => move r hr 1 (p+u)-v) 0 = fderiv ℝ (move r hr 1) p := by
    have hd := ((hsMove.differentiable (by simp) (p+id 0)).hasFDerivAt.comp (0 : ℂ)
      ((hasFDerivAt_id (0 : ℂ)).const_add p)).sub_const v
    simpa only [id_eq,add_zero,ContinuousLinearMap.comp_id,Function.comp_def] using hd.fderiv
  have hdB : fderiv ℝ (fun u : ℂ => exitSheet (n+u)-v) 0 = fderiv ℝ exitSheet n := by
    have hd := ((contDiff_exitSheet.differentiable (by simp) (n+id 0)).hasFDerivAt.comp (0 : ℂ)
      ((hasFDerivAt_id (0 : ℂ)).const_add n)).sub_const v
    simpa only [id_eq,add_zero,ContinuousLinearMap.comp_id,Function.comp_def] using hd.fderiv
  refine ⟨ap,bn,cv,hp0,hn0,hv0,?_,?_,?_,?_,
    hsA.contDiffAt.congr_of_eventuallyEq hcoordsA,
    hsB.contDiffAt.congr_of_eventuallyEq hcoordsB,?_⟩
  · rw [hap0]
  · rw [hgn,← hgp,hap0]
  · rw [hcv0,← hgp,hap0]
  · intro x hx
    apply hfiber x
    exact hx.trans (by rw [← hap0,hgp,← hcv0])
  · rw [hcoordsA.fderiv_eq,hcoordsB.fderiv_eq,hdA,hdB]
    exact crossing_bijective r hr s hs

theorem exists_whole_new_double_chart
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f : N → M) (g : C(N,M)) (hgclosed : IsClosedMap g) (r : ℝ) (hr : 0 < r)
    (hab : Disjoint a.source b.source)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (hfixed : ∀ x, x ∉ a.source → g x = f x)
    (s : ℝ) (hs : s = r ∨ s = -r)
    (hp : (s : ℂ) ∈ a.target) (hn : (s : ℂ)*Complex.I ∈ b.target) :
    ∃ d : OpenPartialHomeomorph Ambient M,
      (0 : Ambient) ∈ d.source ∧ d 0 = g (a.symm (s : ℂ)) ∧
      ∀ q ∈ d.source, d q ∈ range g ↔ q.1 = 0 ∨ q.2 = 0 := by
  obtain ⟨ap,bn,cv,hp0,hn0,hv0,hgp,hgn,hcv,hfiber,hA,hB,htrans⟩ :=
    new_double_differential_data a b D f g r hr hab hclean hexit hexitD htrace hlocal hfixed s hs hp hn
  obtain ⟨d,hd0,hdcenter,_,hdrange⟩ := WholeDoubleChart.exists_whole_double_chart
    g hgclosed ap bn cv hp0 hn0 hv0 (hgp.trans hcv.symm) (hgn.trans hcv.symm)
      (fun x hx => hfiber x (hx.trans hcv)) hA hB htrans
  exact ⟨d,hd0,hdcenter.trans hcv,hdrange⟩

end Poincare4D.CoreReembedding.StraightArcDoubleCharts
