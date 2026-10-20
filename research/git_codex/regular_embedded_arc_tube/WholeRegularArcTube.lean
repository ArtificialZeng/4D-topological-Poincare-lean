import ArcTangentComplement
import WholeManifoldArc
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology
open scoped Manifold ContDiff

namespace Poincare4D.RegularEmbeddedArcTube
open ManifoldArcRealization DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I4 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H)
  [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless] [SigmaCompactSpace M]

/-- A genuine complete smooth metric is produced internally, rather than
assuming the metric, completeness, normal frame or tubular neighborhood. -/
theorem exists_complete_arc_metric :
    ∃g:SmoothRiemannianMetric I4 M,RiemannianMetricComplete (I:=I4) g := by
  obtain ⟨g⟩ := Geometry.nonempty_smoothRiemannianMetric (I:=I4) (M:=M)
  obtain ⟨g',_W,hcomplete,_hW,_hKW,_heq,_hdom⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I:=I4) g
      (K:=(∅:Set M)) isCompact_empty
  exact ⟨g',hcomplete⟩

/-- An actual ambient partial diffeomorphism on one neighborhood of the WHOLE
compact regular embedded arc, preserving the prescribed center line. -/
theorem exists_whole_regular_arc_chart (γ : ℝ→M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I4 ∞ γ)
    (hreg : ∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)≠0)
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃C:PartialDiffeomorph ArcModel I4 ArcParameters M ∞,
      ∃r:ℝ,0<r ∧ (∀t:ℝ,C (t,0)=γ t) ∧
      ∀t∈Icc (0:ℝ) 1,∀v:Fin 3→ℝ,‖v‖≤r → (t,v)∈C.source := by
  obtain ⟨g,hcomplete⟩ := exists_complete_arc_metric (M:=M) I4
  letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  letI : IsManifold I4 1 M := IsManifold.of_le (by norm_num : (1:WithTop ℕ∞)≤∞)
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I4 M
  letI : T3Space M := inferInstance
  letI : RiemannianBundle (fun x:M=>TangentSpace I4 x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4))
      (fun x:M=>TangentSpace I4 x) := ⟨g.inner,g.contMDiff.continuous,fun _ _ _=>rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I4 M
  letI : CompleteSpace M := hcomplete.complete
  letI : IsRiemannianManifold I4 M := ⟨fun _ _=>rfl⟩
  have hEnorm : IsMetricNorm (I:=I4) (M:=M) g := by
    intro x v
    rw [←ofReal_norm,norm_eq_sqrt_real_inner]
    rfl
  exact exists_whole_manifold_arc_chart (by simp) g hEnorm γ hγ
    (arc_mfderiv_injective I4 γ hreg) hinj

/-- The uniform whole-arc normal source is shrunk INSIDE the prescribed open
ambient region containing the original arc; this containment is produced. -/
theorem exists_whole_regular_arc_chart_within (γ : ℝ→M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I4 ∞ γ)
    (hreg : ∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)≠0)
    (hinj : InjOn γ (Icc (0:ℝ) 1)) {D:Set M} (hD:IsOpen D)
    (hγD:∀t∈Icc (0:ℝ) 1,γ t∈D) :
    ∃C:PartialDiffeomorph ArcModel I4 ArcParameters M ∞,
      ∃r:ℝ,0<r ∧ (∀t:ℝ,C (t,0)=γ t) ∧
      ∀t∈Icc (0:ℝ) 1,∀v:Fin 3→ℝ,‖v‖≤r → (t,v)∈C.source ∧ C (t,v)∈D := by
  obtain ⟨C,r₀,hr₀,haxis,hbox₀⟩ := exists_whole_regular_arc_chart I4 γ hγ hreg hinj
  let axis : ℝ→ArcParameters := fun t=>(t,0)
  let K : Set ArcParameters := axis '' Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  let O : Set ArcParameters := C.source ∩ C ⁻¹' D
  have hO : IsOpen O := C.toOpenPartialHomeomorph.isOpen_inter_preimage hD
  have hKO : K⊆O := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hbox₀ t ht 0 (by simpa using hr₀.le),?_⟩
    change C (t,0)∈D
    rw [haxis t]
    exact hγD t ht
  obtain ⟨r,hr,hthick⟩ := hK.exists_cthickening_subset_open hO hKO
  refine ⟨C,r,hr,haxis,?_⟩
  intro t ht v hv
  apply hthick
  apply Metric.mem_cthickening_of_dist_le (t,v) (axis t) r K ⟨t,ht,rfl⟩
  simpa [axis,dist_eq_norm,Prod.norm_def] using hv

abbrev ClosedArcTubeDomain (r:ℝ) := Icc (0:ℝ) 1 × Metric.closedBall (0:Fin 3→ℝ) r

def arcTubeMap (C:PartialDiffeomorph ArcModel I4 ArcParameters M ∞) (r:ℝ)
    (q:ClosedArcTubeDomain r) : M := C (q.1.val,q.2.val)

theorem isClosedEmbedding_arcTubeMap
    (C:PartialDiffeomorph ArcModel I4 ArcParameters M ∞) (r:ℝ)
    (hbox:∀q:ClosedArcTubeDomain r,(q.1.val,q.2.val)∈C.source) :
    IsClosedEmbedding (arcTubeMap I4 C r) := by
  have hc : Continuous (arcTubeMap I4 C r) :=
    C.toOpenPartialHomeomorph.continuousOn.comp_continuous
      (by fun_prop) hbox
  apply hc.isClosedEmbedding
  intro p q hpq
  have he := C.toPartialEquiv.injOn (hbox p) (hbox q) hpq
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (Subtype.ext (congrArg Prod.snd he))

/-- A uniform positive three-transverse CLOSED tube in SAME M and inside D.
The ambient partial diffeomorphism, its genuine normal coordinates and the
complete smooth metric are all constructed from the actual original arc. -/
theorem exists_closed_tube_around_regular_arc (γ:ℝ→M)
    (hγ:ContMDiff 𝓘(ℝ,ℝ) I4 ∞ γ)
    (hreg:∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)≠0)
    (hinj:InjOn γ (Icc (0:ℝ) 1)) {D:Set M} (hD:IsOpen D)
    (hγD:∀t∈Icc (0:ℝ) 1,γ t∈D) :
    ∃C:PartialDiffeomorph ArcModel I4 ArcParameters M ∞,
      ∃r:ℝ,0<r ∧ (∀t:ℝ,C (t,0)=γ t) ∧
      (∀q:ClosedArcTubeDomain r,(q.1.val,q.2.val)∈C.source) ∧
      IsClosedEmbedding (arcTubeMap I4 C r) ∧
      ∀q:ClosedArcTubeDomain r,arcTubeMap I4 C r q∈D := by
  obtain ⟨C,r,hr,haxis,hbox⟩ :=
    exists_whole_regular_arc_chart_within I4 γ hγ hreg hinj hD hγD
  have hs (q:ClosedArcTubeDomain r) : (q.1.val,q.2.val)∈C.source :=
    (hbox q.1.val q.1.property q.2.val (by
      have h : dist q.2.val 0 ≤ r := q.2.property
      simpa only [dist_zero_right] using h)).1
  exact ⟨C,r,hr,haxis,hs,isClosedEmbedding_arcTubeMap I4 C r hs,
    fun q=>(hbox q.1.val q.1.property q.2.val (by
      have h : dist q.2.val 0 ≤ r := q.2.property
      simpa only [dist_zero_right] using h)).2⟩

end Poincare4D.RegularEmbeddedArcTube
