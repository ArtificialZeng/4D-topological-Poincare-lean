import OriginalFamilyCrossStep

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyCrossPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace




open ActualOriginalFamilyBoundaryAvoidance

/-- Finite recursion on the ORIGINAL dependent protected-disk family. Only the
new index changes; all old processed pairs and every fixed original boundary remain. -/
theorem originalFamilyCrossPreparationTarget_holds : originalFamilyCrossPreparationTarget := by
  classical
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A C F N B hdisj
  obtain ⟨V₀,B₀,hbase,hbaseAvoid,_hbaseBoundary,_hbaseExit⟩ :=
    ActualOriginalFamilyBoundaryAvoidance.originalFamilyBoundaryAvoidanceTarget_holds
      X ι r s O T Q S₂ a b A C F N B hdisj
  have hfinite (t : Finset ι) :
      ∃ (V : ι → Set ℂ) (Bcur : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)),
        (∀ i, IsOpen (V i) ∧ (planeCoordinates⁻¹'frontier lens)⊆V i ∧
          V i⊆planeCoordinates⁻¹'interior (B i).K ∧
          V i⊆planeCoordinates⁻¹'interior (Bcur i).K ∧ EqOn (Bcur i).beta (B i).beta (V i) ∧
          RelativeReplacement (B i).beta (Bcur i).beta
            ((planeCoordinates⁻¹'interior lens)\closure (V i))) ∧
        (∀ i j, i≠j → Disjoint ((Bcur i).beta '' (planeCoordinates⁻¹'lens))
          (range (circleMap (A j).arcs.pair))) ∧
        ∀ i∈t, ∀ j∈t, i≠j →
          {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
            (Bcur i).beta p.1=(Bcur j).beta p.2}.Finite := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨V₀,B₀,hbase,hbaseAvoid,by simp⟩
    | @insert k t hkt ih =>
      obtain ⟨V,Bcur,hcore,havoid,hpairs⟩ := ih
      obtain ⟨W,Bk,hlink,hnewAvoid,hnewPairs⟩ :=
        prepare_one_original_family_disk A C F N Bcur havoid k
      let Vnext : ι → Set ℂ := Function.update V k (V k∩W)
      let Bnext : ∀ i, ProtectedGenericDisk (C i) (F i) (N i) := Function.update Bcur k Bk
      have hcombined : IsOpen (V k∩W) ∧ (planeCoordinates⁻¹'frontier lens)⊆V k∩W ∧
          V k∩W⊆planeCoordinates⁻¹'interior (B k).K ∧
          V k∩W⊆planeCoordinates⁻¹'interior Bk.K ∧ EqOn Bk.beta (B k).beta (V k∩W) ∧
          RelativeReplacement (B k).beta Bk.beta
            ((planeCoordinates⁻¹'interior lens)\closure (V k∩W)) := by
        obtain ⟨hVo,hVf,hVold,_hVcur,hVeq,hVrep⟩ := hcore k
        obtain ⟨hWo,hWf,_hWcur,hWnew,hWeq,hWrep⟩ := hlink
        exact ⟨hVo.inter hWo,fun z hz=>⟨hVf hz,hWf hz⟩,
          fun _ hz=>hVold hz.1,fun _ hz=>hWnew hz.2,
          fun _ hz=>(hWeq hz.2).trans (hVeq hz.1),
          relativeReplacement_inter_protection (B k).smooth.continuous hVrep hWrep⟩
      refine ⟨Vnext,Bnext,?_,?_,?_⟩
      · intro i
        by_cases hik : i=k
        · subst i
          simpa only [Vnext,Bnext,Function.update_self] using hcombined
        · simpa only [Vnext,Bnext,Function.update_of_ne hik] using hcore i
      · intro i j hij
        by_cases hik : i=k
        · subst i
          simpa only [Bnext,Function.update_self] using hnewAvoid j hij
        · simpa only [Bnext,Function.update_of_ne hik] using havoid i j hij
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hik | hit
        · subst i
          have hjk : j≠k := hij.symm
          simpa only [Bnext,Function.update_self,Function.update_of_ne hjk] using hnewPairs j hij
        · rcases Finset.mem_insert.mp hj with hjk | hjt
          · subst j
            simpa only [Bnext,Function.update_self,Function.update_of_ne hij] using
              finite_parameter_pairs_swap Bk.beta (Bcur i).beta (planeCoordinates⁻¹'lens)
                (hnewPairs i hij.symm)
          · have hik : i≠k := fun h => hkt (h ▸ hit)
            have hjk : j≠k := fun h => hkt (h ▸ hjt)
            simpa only [Bnext,Function.update_of_ne hik,Function.update_of_ne hjk] using
              hpairs i hit j hjt hij
  obtain ⟨V,Bfinal,hcore,havoid,hpairs⟩ := hfinite Finset.univ
  have hp : ∀ i j, i≠j →
      {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
        (Bfinal i).beta p.1=(Bfinal j).beta p.2}.Finite :=
    fun i j hij => hpairs i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  refine ⟨V,Bfinal,hcore,havoid,hp,?_,?_,?_⟩
  · intro i j hij
    exact finite_source_hits_of_parameter_pairs (Bfinal i).beta (Bfinal j).beta
      (planeCoordinates⁻¹'lens) (hp i j hij)
  · intro i j hij
    rw [protected_disk_frontier_image (Bfinal j)]
    exact havoid i j hij
  · intro i z hz j hji hbad
    have hzi : (Bfinal i).beta z∈range (circleMap (A i).arcs.pair) := by
      rw [←protected_disk_frontier_image (Bfinal i)]
      exact ⟨z,hz,rfl⟩
    exact (disjoint_left.mp (havoid j i hji)) hbad hzi

end Poincare4D.ActualOriginalFamilyCrossPreparation
