import OriginalCutJointPorts
import OriginalCutDescent
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCutPresentation
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- Actual constructed checkpoints1-2 and canonical continuous SURJECTION.
This is explicitly not relabeled as the still-open full homeomorphism target. -/
theorem actual_original_cut_checkpoint (G : CompatiblePlumbingData d S P) (rmax : ℝ) (hrmax : 0<rmax) :
    ∃ (a r : ℝ) (ha : CutRadius G a),0<r ∧ r<min rmax G.rho ∧ Confined G a r ∧
      IsClosedEmbedding (localPort G (r:=r) ha) ∧ IsClosedEmbedding (outsidePort G (r:=r) ha) ∧
      Pairwise (fun l k : Label P=>Disjoint
        (range (fun x=>localPort G ha (⟨l,x⟩ : Trace P a r)))
        (range (fun x=>localPort G ha (⟨k,x⟩ : Trace P a r)))) ∧
      Pairwise (fun l k : Label P=>Disjoint
        (range (fun x=>outsidePort G ha (⟨l,x⟩ : Trace P a r)))
        (range (fun x=>outsidePort G ha (⟨k,x⟩ : Trace P a r)))) ∧
      Continuous (cutToGlobal G r ha) ∧ Surjective (cutToGlobal G r ha) ∧
      (∀ p : Outside G a r,cutToGlobal G r ha (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p)=
        Quotient.mk _ (outsideParameter G p)) ∧
      (∀ (i : P.representatives) (p : LocalDomain G i a r),
        cutToGlobal G r ha (adjunctionCell _ _ ⟨i,Quotient.mk _ p⟩)=Quotient.mk _ p.val) ∧
      (∀ (p : CompactParameters S r) (hp : p.val.1∈frontier S),
        cutToGlobal G r ha (adjunctionLower (i:=localPort G ha) (outsidePort G ha)
          (originalBoundaryOutside G ha p hp))=Quotient.mk _ p) := by
  obtain ⟨a,r,ha,hr,hrr,hc⟩ := actual_finite_confinement G rmax hrmax
  exact ⟨a,r,ha,hr,hrr,hc,isClosedEmbedding_local_port G ha hc,isClosedEmbedding_outside_port G ha,
    local_ports_disjoint G ha hc,outside_ports_disjoint G ha,continuous_cut_to_global G r ha,
    cut_to_global_surjective G r ha,cut_to_global_outside G r ha,cut_to_global_local G r ha,cut_to_global_boundary G r ha⟩

/-- Literal ORIGINAL d/S/P inputs construct actual G once and then all actual
confinement and port geometry; no desired cut success input is added. -/
theorem expanded_original_raw_cut_checkpoint :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (rmax : ℝ) (hrmax : 0<rmax),
    ∃ (G : CompatiblePlumbingData d S P) (a r : ℝ) (ha : CutRadius G a),
      0<r ∧ r<min rmax G.rho ∧ Confined G a r ∧
      IsClosedEmbedding (localPort G (r:=r) ha) ∧ IsClosedEmbedding (outsidePort G (r:=r) ha) ∧
      Continuous (cutToGlobal G r ha) ∧ Surjective (cutToGlobal G r ha) := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters rmax hrmax
  obtain ⟨G⟩ := ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters
  obtain ⟨a,r,ha,hr,hrr,hc,hL,hO,_,_,hcont,hsurj,_⟩ := actual_original_cut_checkpoint G rmax hrmax
  exact ⟨G,a,r,ha,hr,hrr,hc,hL,hO,hcont,hsurj⟩

end Poincare4D.ActualPlumbingCutPresentation
