import ManifoldCompletionTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
abbrev EFour := EuclideanSpace ℝ (Fin 4)

def fourCoordinateEquiv : EFour ≃L[ℝ] Ambient :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Ambient,Module.finrank_prod])

def fourCoordinateChart : PartialDiffeomorph 𝓘(ℝ,EFour) ICoord EFour Ambient ∞ where
  toFun := fourCoordinateEquiv
  invFun := fourCoordinateEquiv.symm
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := fourCoordinateEquiv.symm_apply_apply _
  right_inv' _ _ := fourCoordinateEquiv.apply_symm_apply _
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := fourCoordinateEquiv.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := fourCoordinateEquiv.symm.contDiff.contMDiff.contMDiffOn

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual native interior chart followed by the real finrank-four CLE. -/
def nativeInteriorChart (x : X) : PartialDiffeomorph JFour ICoord X Ambient ∞ :=
  (DifferentialGeometry.Manifold.interiorChart JFour ∞ x).trans fourCoordinateChart

theorem mem_nativeInteriorChart_source (x : X) (hx : JFour.IsInteriorPoint x) :
    x∈(nativeInteriorChart x).source := by
  change x∈(DifferentialGeometry.Manifold.interiorChart JFour ∞ x).source ∩
    (DifferentialGeometry.Manifold.interiorChart JFour ∞ x) ⁻¹' univ
  exact ⟨(DifferentialGeometry.Manifold.mem_interiorChart_source_iff JFour ∞ x).mpr hx,mem_univ _⟩

theorem nativeInteriorChart_source_interior (x : X) {y : X}
    (hy : y∈(nativeInteriorChart x).source) : JFour.IsInteriorPoint y := by
  exact DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source JFour ∞
    (by simp) hy.1

theorem nativeChartTarget_holds : nativeChartTarget := by
  intro X _ _ _ _ x hx
  exact ⟨nativeInteriorChart x,mem_nativeInteriorChart_source x hx⟩

/-- Refine the old native SOURCE-cover construction to genuine Euclidean
partial diffeomorphisms, chosen from the original map's interior image. -/
theorem finite_euclidean_chart_cover (δ : ℂ→X) (hδ : Continuous δ)
    {Q U : Set ℂ} (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q⊆U)
    (hinterior : ∀ z∈Q, JFour.IsInteriorPoint (δ z)) :
    ∃ (r : Q→ℝ) (F : Finset Q), (∀ z, 0<r z) ∧
      Q⊆⋃ z∈F, ball (z:ℂ) (r z) ∧
      ∀ z : Q, IsCompact (closedBall (z:ℂ) (3*r z)) ∧
        closedBall (z:ℂ) (3*r z)⊆U ∧
        MapsTo δ (closedBall (z:ℂ) (3*r z)) (nativeInteriorChart (δ z)).source := by
  have hsmall : ∀ z : Q, ∃ r : ℝ, 0<r ∧
      closedBall (z:ℂ) (3*r)⊆U ∩ δ ⁻¹' (nativeInteriorChart (δ z)).source := by
    intro z
    have ho : IsOpen (U ∩ δ ⁻¹' (nativeInteriorChart (δ z)).source) :=
      hU.inter ((nativeInteriorChart (δ z)).open_source.preimage hδ)
    have hz : (z:ℂ)∈U ∩ δ ⁻¹' (nativeInteriorChart (δ z)).source :=
      ⟨hQU z.2,mem_nativeInteriorChart_source (δ z) (hinterior z z.2)⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    refine ⟨ε/4,by positivity,?_⟩
    intro y hy
    apply hball
    change dist y (z:ℂ)<ε
    have hy' : dist y (z:ℂ)≤3*(ε/4) := hy
    linarith
  choose r hr hsub using hsmall
  obtain ⟨F,hF⟩ := hQ.elim_finite_subcover (fun z : Q=>ball (z:ℂ) (r z))
    (fun _=>isOpen_ball) (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  exact ⟨r,F,hr,hF,fun z=>⟨isCompact_closedBall _ _,fun _ hy=>(hsub z hy).1,
    fun _ hy=>(hsub z hy).2⟩⟩

end Poincare4D.ManifoldRelativeCompletion
