import B2SLocalStatements
import ComplementaryPlaneConsumer
import DifferentialGeometry.Topology.Manifold.InverseFunction

noncomputable section
set_option autoImplicit false

open Set Metric Function Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- The derivative of the thickened map is exactly the supplied real direct
sum, since the two linear coordinate summands determine the whole map. -/
private theorem hasFDerivAt_thickened
    (f : ℂ → E4) (A B : ℂ →L[ℝ] E4) (E : E4 ≃L[ℝ] E4)
    (hf : HasFDerivAt f A 0) (hleft : ∀ u, E (u, 0) = A u)
    (hright : ∀ w, E (0, w) = B w) :
    HasFDerivAt (fun p : E4 => f p.1 + B p.2) (E : E4 →L[ℝ] E4) 0 := by
  have hlin : (E : E4 →L[ℝ] E4) =
      A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) + B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ) := by
    apply ContinuousLinearMap.ext
    intro p
    change E p = A p.1 + B p.2
    calc
      E p = E ((p.1, 0) + (0, p.2)) := by congr 1; simp
      _ = _ := by rw [map_add, hleft, hright]
  rw [hlin]
  exact (hf.comp (0 : E4) hasFDerivAt_fst).add
    (B.hasFDerivAt.comp (0 : E4) hasFDerivAt_snd)

/-- A physical planar chart for the original disk near its center. Both
directions are smooth on their actual open domains. The forward chart reads
the same disk pointwise on an entire closed planar slice. -/
theorem exists_small_physical_planar_chart
    (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : RadialDisk D) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E4 L),
      0 < r ∧ r < 1 ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e.symm e.target ∧
      e.target ⊆ D.V \ D.A ∧
      ∀ z ∈ closedBall (0 : ℂ) r, (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z := by
  let c := chartAt E4 (R.G 0)
  have hc0 : R.G 0 ∈ c.source := mem_chart_source _ _
  have hSafe : IsOpen (D.V \ D.A) := D.open_V.sdiff D.closed
  have hCenter : R.G 0 ∈ D.V \ D.A :=
    R.image_in (mem_image_of_mem R.G (mem_closedBall_self (by norm_num)))
  let a := c.restrOpen (D.V \ D.A) hSafe
  have haSource : a.source ⊆ c.source := inter_subset_left
  have haTarget : a.target ⊆ c.target := inter_subset_left
  have ha0 : R.G 0 ∈ a.source := ⟨hc0, hCenter⟩
  have hc : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ c c.source := contMDiffOn_chart
  have hcInv : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  let aSmooth : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) L E4 ∞ :=
    { toPartialEquiv := a.toPartialEquiv
      open_source := a.open_source
      open_target := a.open_target
      contMDiffOn_toFun := hc.mono haSource
      contMDiffOn_invFun := hcInv.mono haTarget }

  let P : Set ℂ := R.G ⁻¹' a.source
  have hP : IsOpen P := R.smooth.continuous.isOpen_preimage _ a.open_source
  have hP0 : (0 : ℂ) ∈ P := ha0
  let f : ℂ → E4 := c ∘ R.G
  have hf : ContDiffOn ℝ ∞ f P :=
    (hc.comp R.smooth.contMDiffOn (fun _ hz => haSource hz)).contDiffOn
  have hf0 : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (hP.mem_nhds hP0)
  let A := fderiv ℝ f 0
  have hcDeriv : (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c (R.G 0)).IsInvertible := by
    have he : ⇑(extChartAt 𝓘(ℝ,E4) (R.G 0)) = c := rfl
    rw [← he]
    exact isInvertible_mfderiv_extChartAt
      (by simpa only [extChartAt_source] using hc0)
  have hcDiff := (hc.contMDiffAt (c.open_source.mem_nhds hc0)).mdifferentiableAt (by simp)
  have hGDiff := (R.smooth 0).mdifferentiableAt (by simp)
  have hA : Injective A := by
    have hi : Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f 0) := by
      change Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) (c ∘ R.G) 0)
      rw [mfderiv_comp 0 hcDiff hGDiff]
      exact hcDeriv.bijective.injective.comp
        (R.immersion 0 (mem_closedBall_self (by norm_num)))
    rw [mfderiv_eq_fderiv] at hi
    exact hi

  obtain ⟨B, E, hleft, hright, _, _⟩ :=
    ActualComplementaryPlane.exists_ambient_complementary_plane A hA
  let φ : E4 → E4 := fun p => f p.1 + B p.2
  let Q : Set E4 := Prod.fst ⁻¹' P
  have hQ : IsOpen Q := hP.preimage continuous_fst
  have hQ0 : (0 : E4) ∈ Q := hP0
  have hφ : ContDiffOn ℝ ∞ φ Q :=
    (hf.comp contDiff_fst.contDiffOn (fun _ hz => hz)).add
      (B.contDiff.comp contDiff_snd).contDiffOn
  have hφDeriv : HasFDerivAt φ (E : E4 →L[ℝ] E4) 0 :=
    hasFDerivAt_thickened f A B E (hf0.differentiableAt (by simp)).hasFDerivAt hleft hright
  have hφInvertible : (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) φ 0).IsInvertible := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ φ 0).IsInvertible
    rw [hφDeriv.fderiv]
    exact ⟨E, rfl⟩
  obtain ⟨Φ, hΦ0, hΦ⟩ :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hQ hQ0 hφ.contMDiffOn hφInvertible
  let eSmooth := Φ.trans aSmooth.symm
  let e : OpenPartialHomeomorph E4 L := eSmooth.toOpenPartialHomeomorph
  have hTarget : e.target ⊆ D.V \ D.A := fun _ hy => hy.1.2

  let W : Set ℂ := P ∩ (fun z : ℂ => (z, (0 : ℂ))) ⁻¹' Φ.source
  have hW : IsOpen W := hP.inter (Φ.open_source.preimage (continuous_id.prodMk continuous_const))
  have hW0 : (0 : ℂ) ∈ W := ⟨hP0, hΦ0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 hW0
  let r := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨r, e, hr0, hr1, eSmooth.contMDiffOn, eSmooth.symm.contMDiffOn, hTarget, ?_⟩
  intro z hz
  have hzW : z ∈ W := hball (closedBall_subset_ball hrε hz)
  have hzP : R.G z ∈ a.source := hzW.1
  have hzΦ : (z, (0 : ℂ)) ∈ Φ.source := hzW.2
  have heq : Φ (z, 0) = a (R.G z) := by
    rw [← hΦ hzΦ]
    change f z + B 0 = c (R.G z)
    rw [map_zero, add_zero]
    rfl
  refine ⟨⟨hzΦ, ?_⟩, ?_⟩
  · change Φ (z, 0) ∈ a.target
    rw [heq]
    exact a.map_source hzP
  · change a.symm (Φ (z, 0)) = R.G z
    rw [heq]
    exact a.left_inv hzP

end Poincare4D.B2S
