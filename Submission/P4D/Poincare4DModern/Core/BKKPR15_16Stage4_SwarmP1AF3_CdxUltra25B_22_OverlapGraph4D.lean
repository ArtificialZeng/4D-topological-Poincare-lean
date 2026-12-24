import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The fixed allowed-core overlap graph is locally finite. Its connected
components yield a canonical cluster reduction of the inner B-candidate
problem. Local finiteness does not imply that each connected component
is finite; finite components need an additional geometric bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "b" => extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq)
local notation "A" => cdxUltra25B_fixedAllowedCore (hG_eq := sep.hG_eq)

/-- The actual fixed attaching core lies in its own Stage-1 body. -/
theorem cdxUltra25B_attachCore_mem_stage1 (x : I) (z : BoundaryS1) :
    cdxUltra25_attachCore (b x) z ∈ (S1.T x.1).stage.toThickened.thickening := by
  rcases x with ⟨k,⟨j|j,h⟩⟩
  · exact (S1.T k).stage.toThickened.basisA_subset j ⟨_,rfl⟩
  · exact (S1.T k).stage.toThickened.basisB_subset j ⟨_,rfl⟩

/-- The entire possible-core regions, independent of any particular
choice of actual fillings, form a locally finite family. -/
theorem cdxUltra25B_fixedAllowed_locallyFinite : LocallyFinite A := by
  classical
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U (k : Qv.Q.S.κ) : Set M := ⋃ x : {a : I // a.1 = k}, A x.1
  have hU_lf : LocallyFinite U := by
    apply locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r
      (extra05E_stage1_thickening_lf S1)
    intro R
    obtain ⟨C,_,hC⟩ := exists_bound_controlRadius_on_Iic (extra05_r1WhitRadius η_fill) R
    refine ⟨R+C,?_⟩
    intro k p hp hRp
    obtain ⟨x,hx⟩ := mem_iUnion.mp hp
    let q := cdxUltra25_attachCore (b x.1) basePointS1
    have hBand := hx.1.1 basePointS1
    have hd : |(r p).1 - (r q).1| ≤ C := by
      simpa only [Subtype.dist_eq,Real.dist_eq] using hBand.2.le.trans (hC _ hRp)
    refine ⟨q,?_,by linarith [(abs_le.mp hd).1]⟩
    exact x.2 ▸ cdxUltra25B_attachCore_mem_stage1 sep x.1 basePointS1
  have hFin (k : Qv.Q.S.κ) : {x : I | x.1 = k}.Finite := by
    let f : {j : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
        S1.isParTorus k ((Sum.elim id id j).cast (sep.hG_eq k))} → I := fun p => ⟨k,p⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨k',p⟩ hk'
    change k' = k at hk'; subst k'
    exact ⟨p,rfl⟩
  intro p
  obtain ⟨V,hV,hVF⟩ := hU_lf p
  refine ⟨V,hV,(hVF.biUnion fun k _ => hFin k).subset ?_⟩
  rintro x ⟨q,hqx,hqV⟩
  exact mem_biUnion ⟨q,mem_iUnion.mpr ⟨⟨x,rfl⟩,hqx⟩,hqV⟩ rfl

/-- Each allowed region lies in a compact control slab. -/
theorem cdxUltra25B_fixedAllowed_compact_container (x : I) :
    ∃ C : Set M, IsCompact C ∧ A x ⊆ C := by
  let q := cdxUltra25_attachCore (b x) basePointS1
  let R := (r q).1 + extra05_r1WhitRadius η_fill (r q)
  refine ⟨{p : M | (r p).1 ≤ R},
    isCompact_preimage_halfLine_Iic P.continuous_r P.proper_r R,?_⟩
  intro p hp
  have hd : |(r q).1 - (r p).1| < extra05_r1WhitRadius η_fill (r q) := by
    simpa only [Subtype.dist_eq,Real.dist_eq] using (hp.1.1 basePointS1).1
  change (r p).1 ≤ (r q).1 + extra05_r1WhitRadius η_fill (r q)
  linarith [abs_lt.mp hd]

/-- Only finitely many branches have fixed allowed-core regions
overlapping that of any fixed branch. -/
theorem cdxUltra25B_fixedAllowed_finite_neighbors (x : I) :
    {y : I | (A x ∩ A y).Nonempty}.Finite := by
  obtain ⟨C,hC,hSub⟩ := cdxUltra25B_fixedAllowed_compact_container sep x
  refine ((cdxUltra25B_fixedAllowed_locallyFinite sep).finite_nonempty_inter_compact hC).subset ?_
  rintro y ⟨p,hpx,hpy⟩
  exact ⟨p,hpy,hSub hpx⟩

/-- Edges depend only on the fixed Stage-1 data, the control budget
and the fixed obstacles, not on the initial cap carriers. -/
def CdxUltra25BBOverlap (x y : I) : Prop :=
  x.2.1.isRight = true ∧ y.2.1.isRight = true ∧ (A x ∩ A y).Nonempty

/-- The quotient by overlap identifies exactly the connected components
of the B-side allowed-region interaction relation. -/
abbrev CdxUltra25BBComponent := Quot (CdxUltra25BBOverlap sep)

def cdxUltra25B_component (x : I) : CdxUltra25BBComponent sep :=
  Quot.mk _ x

theorem cdxUltra25B_component_split (x y : I)
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = true)
    (hne : cdxUltra25B_component sep x ≠ cdxUltra25B_component sep y) :
    Disjoint (A x) (A y) := by
  apply Set.disjoint_left.mpr
  intro p hpx hpy
  exact hne (Quot.sound (show CdxUltra25BBOverlap sep x y from ⟨hx,hy,p,hpx,hpy⟩))

/-- Exact canonical cluster reduction, with no need to guess a partition.
Every local candidate is relative to the same fixed separated witness,
and patches with every other component automatically. -/
theorem cdxUltra25B_overlap_components_iff :
    CdxUltra25BInnerCandidateGeom sep ↔
      ∀ j : CdxUltra25BBComponent sep,
        CdxUltra25BClusterCandidate sep (CdxUltra25BBComponent sep)
          (cdxUltra25B_component sep) j :=
  cdxUltra25B_cluster_candidates_iff sep (cdxUltra25B_component sep)
    (cdxUltra25B_component_split sep)

end Pointwise

/-- Reformulate the existential repair factory by independent connected
components of the fixed allowed-region overlap graph. -/
def CdxUltra25BOverlapComponentFactory : Prop :=
  CdxUltra25BPostSeparationChoice
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
      ∀ j : CdxUltra25BBComponent sep,
        CdxUltra25BClusterCandidate sep (CdxUltra25BBComponent sep)
          (cdxUltra25B_component sep) j)

theorem cdxUltra25B_innerCandidateFactory_iff_overlap_componentFactory :
    CdxUltra25BInnerCandidateFactory ↔ CdxUltra25BOverlapComponentFactory := by
  constructor
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 hSep
    obtain ⟨sep,hRep⟩ := h η_fill Qv hLift hFull oc S1 hSep
    exact ⟨sep,(cdxUltra25B_overlap_components_iff sep).mp hRep⟩
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 hSep
    obtain ⟨sep,hRep⟩ := h η_fill Qv hLift hFull oc S1 hSep
    exact ⟨sep,(cdxUltra25B_overlap_components_iff sep).mpr hRep⟩

theorem cdxUltra25B_hP1A_of_overlap_componentFactory_directChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hFactory : CdxUltra25BOverlapComponentFactory)
    (hChild : CdxUltra25BSelectedDirectChildLeaf) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_of_inner_candidate_directChildren h24
    (cdxUltra25B_innerCandidateFactory_iff_overlap_componentFactory.mpr hFactory) hChild

#print axioms cdxUltra25B_attachCore_mem_stage1
#print axioms cdxUltra25B_fixedAllowed_locallyFinite
#print axioms cdxUltra25B_fixedAllowed_compact_container
#print axioms cdxUltra25B_fixedAllowed_finite_neighbors
#print axioms CdxUltra25BBOverlap
#print axioms cdxUltra25B_component
#print axioms cdxUltra25B_component_split
#print axioms cdxUltra25B_overlap_components_iff
#print axioms CdxUltra25BOverlapComponentFactory
#print axioms cdxUltra25B_innerCandidateFactory_iff_overlap_componentFactory
#print axioms cdxUltra25B_hP1A_of_overlap_componentFactory_directChildren

end Poincare4DModern.Core
