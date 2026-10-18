import ActualBoundaryBands
import HalfDiskSourceGeometry

/-! The boundary band is available before clearing. It has no clean-interior
hypothesis. Its zero section supplies a genuine collar without stationary
intersections, and therefore a compact set capturing every original interior
hit. This theorem never invokes BoundaryData or a clean-disk conclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneyFillingPosition
open Set Filter Metric Topology Function
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_preclearing_boundary_capture
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : N → FourSpace) (hf : IsClosedMap f)
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    (hmclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t))
    (hsclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t))
    (hpm : 0 < volumeCovector (boundaryColumns δ χ (-1)) (fderiv ℝ S (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns δ χ 1) (fderiv ℝ S (1 : Plane) Complex.I))
    (htarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (hformula : ∀ u∈a.target,S u=f (a.symm u))
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1 : ℝ) 1⊆J)
    (hshared : ∀ t∈J,S (t : Plane)=δ (UpperArc.circle t))
    (hfull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,f x=δ (UpperArc.circle t) → x∈a.source ∧ a x=(t : Plane))
    (hdiam : ∀ t∈Ioo (-1 : ℝ) 1,δ (t : Plane)∉range f)
    (d : Plane → FourSpace) (Jd : Set Plane) (hJd : IsOpen Jd)
    (hΓJ : halfBoundary ⊆ Jd) (hagree : EqOn d δ Jd) :
    ∃ B K : Set Plane, IsOpen B ∧ halfBoundary ⊆ B ∧ B ⊆ Jd ∧
      IsCompact K ∧ K ⊆ openHalfDisk ∧
      (∀ z ∈ openHalfDisk ∩ B, d z ∉ range f) ∧
      (∀ z ∈ openHalfDisk, d z ∈ range f → z ∈ K) ∧
      ∀ g : Plane → FourSpace, EqOn g d B →
        ∀ z ∈ openHalfDisk, g z ∈ range f → z ∈ K := by
  obtain ⟨U,V,hU,hV,hMU,hSV,F,hzero,hpre,_⟩ :=
    exists_actual_boundary_band_map f hf a hδ hχ hS hmclean hsclean hpm hpp
      htarget hformula J hJ hIJ hshared hfull hdiam
  let B : Set Plane := (fun z : Plane => (z,(0 : Plane))) ⁻¹' (U ∪ V) ∩ Jd
  have hB : IsOpen B := ((hU.union hV).preimage
    (continuous_id.prodMk continuous_const)).inter hJd
  have hΓB : halfBoundary ⊆ B := by
    intro z hz
    refine ⟨?_,hΓJ hz⟩
    rcases hz.2.2 with hn | hi
    · obtain ⟨t,ht,he⟩ := circle_parameter_of_upper hn hz.2.1
      exact Or.inr (hSV ⟨t,ht,by simp only [he]⟩)
    · have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz.1
      have he : (z.re : Plane) = z :=
        Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hi.symm)
      exact Or.inl (hMU ⟨z.re,abs_le.mp hre,by change ((z.re : Plane),0) = (z,0); rw [he]⟩)
  have hclean (z : Plane) (hz : z ∈ openHalfDisk ∩ B) : d z ∉ range f := by
    intro hh
    let p : ↥(U ∪ V) := ⟨(z,0),hz.2.1⟩
    have he : F p = d z := (hzero z hz.2.1).trans (hagree hz.2.2).symm
    have hp := (hpre p).mp (he.symm ▸ hh)
    have hn : Complex.normSq z = 1 := hp.1
    nlinarith [Complex.sq_norm z,norm_nonneg z,hz.1.1]
  let K : Set Plane := closedHalfDisk \ B
  have hK : IsCompact K := isCompact_closedHalfDisk.diff hB
  have hKU : K ⊆ openHalfDisk := by
    intro z hz
    by_contra hu
    exact hz.2 (hΓB (closedHalfDisk_diff_openHalfDisk ▸ (show z ∈ closedHalfDisk \ openHalfDisk from ⟨hz.1,hu⟩)))
  have hcapture (g : Plane → FourSpace) (hg : EqOn g d B)
      (z : Plane) (hz : z ∈ openHalfDisk) (hh : g z ∈ range f) : z ∈ K := by
    refine ⟨openHalfDisk_subset_closedHalfDisk hz,?_⟩
    intro hb
    exact hclean z ⟨hz,hb⟩ ((hg hb) ▸ hh)
  exact ⟨B,K,hB,hΓB,fun _ hz => hz.2,hK,hKU,hclean,
    hcapture d (fun _ _ => rfl),hcapture⟩

end Poincare4D.WhitneyFillingPosition
