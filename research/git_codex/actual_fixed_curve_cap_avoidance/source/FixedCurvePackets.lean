import FixedCurvePatch
import DifferentialGeometry.Topology.Compactness.FiniteRefinement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedCurveCapAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open ActualProtectedCurveAvoidance
variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def fixedCoincidences (d:ℂ→X) (c:ℝ→X) (K:Set ℝ) (S:Set ℂ):Set CurvePair :=
  (K ×ˢ S) ∩ {q | c q.1=d q.2}

omit [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] in
theorem fixedCoincidences_compact (d:ℂ→X) (hd:Continuous d) (c:ℝ→X) (hc:Continuous c)
    (K:Set ℝ) (hK:IsCompact K) (S:Set ℂ) (hS:IsCompact S):
    IsCompact (fixedCoincidences d c K S):=
  (hK.prod hS).inter_right (isClosed_eq (hc.comp continuous_fst) (hd.comp continuous_snd))

/-- The original actual coincidence determines an interior chart and a movable
cap bump. Only the cap projection enters the source buffer; c stays fixed in X. -/
structure FixedCurveCoverData (d:ℂ→X) (c:ℝ→X) (U:Set ℂ) (q:CurvePair) where
  chart:PartialDiffeomorph JFour ICoord X Ambient ∞
  bump:ℂ→ℝ
  buffer:Set CurvePair
  core:Set CurvePair
  sourceBuffer:Set ℂ
  smooth:ContDiff ℝ ∞ bump
  compact_support:HasCompactSupport bump
  bounds:∀z,bump z∈Icc (0:ℝ) 1
  support_permitted:tsupport bump⊆U
  compact_source:IsCompact sourceBuffer
  support_buffer:tsupport bump⊆sourceBuffer
  source_safe:MapsTo d sourceBuffer chart.source
  open_buffer:IsOpen buffer
  compact_core:IsCompact core
  center_core:q∈interior core
  core_buffer:core⊆buffer
  curve_safe:MapsTo (fun p:CurvePair=>c p.1) buffer chart.source
  disk_buffer:MapsTo Prod.snd buffer sourceBuffer
  plateau:∀p∈buffer,bump p.2=1

theorem exists_fixed_curve_cover_data
    (d:ℂ→X) (hd:ContMDiff IPlane JFour ∞ d) (c:ℝ→X) (hc:Continuous c)
    (U:Set ℂ) (hU:IsOpen U) (q:CurvePair) (hmove:q.2∈U)
    (heq:c q.1=d q.2) (hint:JFour.IsInteriorPoint (d q.2)):
    Nonempty (FixedCurveCoverData d c U q) := by
  let e:=nativeInteriorChart (d q.2)
  have hdy:d q.2∈e.source:=mem_nativeInteriorChart_source _ hint
  have hct:c q.1∈e.source:=heq ▸ hdy
  let A:Set ℂ:=U∩d ⁻¹' e.source
  have hAo:IsOpen A:=hU.inter (e.open_source.preimage hd.continuous)
  obtain ⟨φ,_,hφ⟩:=(SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) q.2).mem_iff.mp
    (hAo.mem_nhds ⟨hmove,hdy⟩)
  have hev:∀ᶠ z in 𝓝 q.2,φ z=1 ∧ d z∈e.source:=by
    filter_upwards [φ.eventuallyEq_one,hd.continuous.continuousAt.eventually
      (e.open_source.mem_nhds hdy)] with z h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨B,hB,hBo,hyB⟩:=_root_.eventually_nhds_iff.mp hev
  let W:Set CurvePair:=(c ⁻¹' e.source) ×ˢ B
  have hWo:IsOpen W:=(e.open_source.preimage hc).prod hBo
  have hqW:q∈W:=⟨hct,hyB⟩
  obtain ⟨V,hVo,hqV,hVW,hVc⟩:=exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) hWo (singleton_subset_iff.mpr hqW)
  let C:Set ℂ:=tsupport φ ∪ Prod.snd '' closure V
  have hC:IsCompact C:=φ.hasCompactSupport.isCompact.union (hVc.image continuous_snd)
  have hCsafe:MapsTo d C e.source:=by
    intro z hz
    rcases hz with hz|⟨p,hp,rfl⟩
    · exact (hφ hz).2
    · exact (hB p.2 (hVW hp).2).2
  obtain ⟨V',hV'o,hqV',hV'V,hV'c⟩:=exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) hVo (singleton_subset_iff.mpr (hqV (mem_singleton q)))
  refine ⟨{
    chart:=e,bump:=φ,buffer:=V,core:=closure V',sourceBuffer:=C,
    smooth:=φ.contMDiff.contDiff,compact_support:=φ.hasCompactSupport,
    bounds:=fun _=>⟨φ.nonneg,φ.le_one⟩,
    support_permitted:=fun _ hz=>(hφ hz).1,
    compact_source:=hC,support_buffer:=fun _ hz=>Or.inl hz,
    source_safe:=hCsafe,open_buffer:=hVo,compact_core:=hV'c,
    center_core:=mem_interior.mpr ⟨V',subset_closure,hV'o,hqV' (mem_singleton q)⟩,
    core_buffer:=hV'V,
    curve_safe:=fun p hp=>(hVW (subset_closure hp)).1,
    disk_buffer:=fun p hp=>Or.inr ⟨p,subset_closure hp,rfl⟩,
    plateau:=fun p hp=>(hB p.2 (hVW (subset_closure hp)).2).1 }⟩

structure IndexedFixedCurvePacket {m:ℕ} (d:ℂ→X) (c:Fin m→ℝ→X) (U:Set ℂ) where
  curveIndex:Fin m
  center:CurvePair
  data:FixedCurveCoverData d (c curveIndex) U center

/-- All ORIGINAL coincidences, for arbitrary compact curve parameter sets.
Fixed-side avoidance makes precisely these cap points movable in U. -/
theorem exists_finite_fixed_curve_cover {m:ℕ}
    (d:ℂ→X) (hd:ContMDiff IPlane JFour ∞ d)
    (S U:Set ℂ) (hS:IsCompact S) (hU:IsOpen U)
    (hint:∀z∈S,JFour.IsInteriorPoint (d z))
    (c:Fin m→ℝ→X) (hc:∀i,ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (c i))
    (K:Fin m→Set ℝ) (hK:∀i,IsCompact (K i))
    (hfixed:∀i,∀z∈S\U,∀t∈K i,d z≠c i t):
    ∃(n:ℕ)(D:Fin n→IndexedFixedCurvePacket d c U),
      (∀j,(D j).center∈fixedCoincidences d (c (D j).curveIndex) (K (D j).curveIndex) S) ∧
      ∀i,fixedCoincidences d (c i) (K i) S⊆
        ⋃j,{q | (D j).curveIndex=i ∧ q∈interior (D j).data.core} := by
  classical
  let Z (i:Fin m):=fixedCoincidences d (c i) (K i) S
  have hlocal (i:Fin m) (q:Z i):Nonempty (FixedCurveCoverData d (c i) U q):=by
    have hmove:q.1.2∈U:=by
      by_contra hn
      exact hfixed i q.1.2 ⟨q.2.1.2,hn⟩ q.1.1 q.2.1.1 q.2.2.symm
    exact exists_fixed_curve_cover_data d hd (c i) (hc i).continuous U hU q hmove q.2.2 (hint _ q.2.1.2)
  let oldData (i:Fin m) (q:Z i):=Classical.choice (hlocal i q)
  have hsub (i:Fin m):∃t:Finset (Z i),Z i⊆⋃q∈t,interior (oldData i q).core:=by
    apply (fixedCoincidences_compact d hd.continuous (c i) (hc i).continuous (K i) (hK i) S hS).elim_finite_subcover
      (fun q:Z i=>interior (oldData i q).core) (fun _=>isOpen_interior)
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,(oldData i ⟨q,hq⟩).center_core⟩
  choose t ht using hsub
  let T:=Σi:Fin m,{q:Z i // q∈t i}
  let E:T≃Fin (Fintype.card T):=Fintype.equivFin T
  let D:Fin (Fintype.card T)→IndexedFixedCurvePacket d c U:=fun j=>
    { curveIndex:=(E.symm j).1,center:=(E.symm j).2.val.val,
      data:=oldData (E.symm j).1 (E.symm j).2.val }
  refine ⟨Fintype.card T,D,?_,?_⟩
  · intro j
    exact (E.symm j).2.val.property
  · intro i q hq
    obtain ⟨r,hr,hqcore⟩:=mem_iUnion₂.mp (ht i hq)
    refine mem_iUnion.mpr ⟨E ⟨i,⟨r,hr⟩⟩,?_⟩
    change (E.symm (E ⟨i,⟨r,hr⟩⟩)).1=i ∧
      q∈interior (oldData (E.symm (E ⟨i,⟨r,hr⟩⟩)).1 (E.symm (E ⟨i,⟨r,hr⟩⟩)).2.val).core
    rw[E.symm_apply_apply]
    exact ⟨rfl,hqcore⟩
end Poincare4D.ActualFixedCurveCapAvoidance
