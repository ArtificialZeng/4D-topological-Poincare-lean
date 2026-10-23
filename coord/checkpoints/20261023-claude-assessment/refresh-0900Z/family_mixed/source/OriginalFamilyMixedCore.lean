import OriginalFamilyMixedStep

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyMixedPosition
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualNativeDualClearingNext

open ActualOriginalFamilyCrossPreparation ActualOriginalFamilyBoundaryAvoidance

/-- Every induction step preserves all pair finiteness, including unprocessed
disks, and preserves all previously processed surface/two-disk exclusions. -/
theorem originalFamilyMixedPositionTarget_holds : originalFamilyMixedPositionTarget := by
  classical
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A gammaL gammaR E W F N B hW f g hf hg harcs hdisj
  obtain ⟨V₀,B₀,hbase,hbaseAvoid,hbasePairs,_hbaseHits,_hbaseBoundary,_hbaseExit⟩ :=
    originalFamilyCrossPreparationTarget_holds X ι r s O T Q S₂ a b A
      (fun i => (W i).collar) F N B hdisj
  let GoodSheet (β : ℂ → X) : Prop :=
    (originalInteriorSheetPairs β (normalSlice O T a)).Finite ∧
      ∀ q∈originalInteriorSheetPairs β (normalSlice O T a),
        ∀ h : normalSlice O T a q.2=β q.1,
        IsCompl (mfderiv IPlane JFour β q.1).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) JFour (normalSlice O T a) q.2)).range)
  have hfinite (t : Finset ι) :
      ∃ (V : ι → Set ℂ) (Bcur : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i)),
        (∀ i, IsOpen (V i) ∧ (planeCoordinates⁻¹'frontier lens)⊆V i ∧
          V i⊆planeCoordinates⁻¹'interior (B i).K ∧
          V i⊆planeCoordinates⁻¹'interior (Bcur i).K ∧ EqOn (Bcur i).beta (B i).beta (V i) ∧
          RelativeReplacement (B i).beta (Bcur i).beta
            ((planeCoordinates⁻¹'interior lens)\closure (V i))) ∧
        (∀ i j, i≠j → Disjoint ((Bcur i).beta '' (planeCoordinates⁻¹'lens))
          (range (circleMap (A j).arcs.pair))) ∧
        (∀ i j, i≠j →
          {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
            (Bcur i).beta p.1=(Bcur j).beta p.2}.Finite) ∧
        (∀ i∈t, GoodSheet (Bcur i).beta) ∧
        ∀ i∈t, ∀ j∈t, i≠j → ∀ z∈planeCoordinates⁻¹'lens,
          (Bcur i).beta z∈range (normalSlice O T a) →
          (Bcur i).beta z∉(Bcur j).beta '' (planeCoordinates⁻¹'lens) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨V₀,B₀,hbase,hbaseAvoid,hbasePairs,by simp,by simp⟩
    | @insert k t hkt ih =>
      obtain ⟨V,Bcur,hcore,havoid,hpairs,hpos,hfamily⟩ := ih
      obtain ⟨Vk,Bk,hlink,hnewAvoid,hnewPairs,hnewPos,hnewNo⟩ :=
        prepare_one_original_family_mixed_disk A gammaL gammaR E W F N Bcur hW f g hf hg harcs
          havoid t k hkt (fun j hj => (hpos j hj).1)
      let Vnext : ι → Set ℂ := Function.update V k (V k∩Vk)
      let Bnext : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i) := Function.update Bcur k Bk
      have hcombined : IsOpen (V k∩Vk) ∧ (planeCoordinates⁻¹'frontier lens)⊆V k∩Vk ∧
          V k∩Vk⊆planeCoordinates⁻¹'interior (B k).K ∧
          V k∩Vk⊆planeCoordinates⁻¹'interior Bk.K ∧ EqOn Bk.beta (B k).beta (V k∩Vk) ∧
          RelativeReplacement (B k).beta Bk.beta
            ((planeCoordinates⁻¹'interior lens)\closure (V k∩Vk)) := by
        obtain ⟨hVo,hVf,hVold,_hVcur,hVeq,hVrep⟩ := hcore k
        obtain ⟨hWo,hWf,_hWcur,hWnew,hWeq,hWrep⟩ := hlink
        exact ⟨hVo.inter hWo,fun z hz=>⟨hVf hz,hWf hz⟩,
          fun _ hz=>hVold hz.1,fun _ hz=>hWnew hz.2,
          fun _ hz=>(hWeq hz.2).trans (hVeq hz.1),
          relativeReplacement_inter_protection (B k).smooth.continuous hVrep hWrep⟩
      refine ⟨Vnext,Bnext,?_,?_,?_,?_,?_⟩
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
      · intro i j hij
        by_cases hik : i=k
        · subst i
          have hjk : j≠k := hij.symm
          simpa only [Bnext,Function.update_self,Function.update_of_ne hjk] using hnewPairs j hij
        · by_cases hjk : j=k
          · subst j
            simpa only [Bnext,Function.update_self,Function.update_of_ne hik] using
              finite_parameter_pairs_swap Bk.beta (Bcur i).beta (planeCoordinates⁻¹'lens)
                (hnewPairs i hij.symm)
          · simpa only [Bnext,Function.update_of_ne hik,Function.update_of_ne hjk] using hpairs i j hij
      · intro i hi
        rcases Finset.mem_insert.mp hi with hik | hit
        · subst i
          simpa only [GoodSheet,Bnext,Function.update_self] using hnewPos
        · have hik : i≠k := fun h => hkt (h ▸ hit)
          simpa only [Bnext,Function.update_of_ne hik] using hpos i hit
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hik | hit
        · subst i
          have hjk : j≠k := hij.symm
          have hjt : j∈t := (Finset.mem_insert.mp hj).resolve_left hjk
          simpa only [Bnext,Function.update_self,Function.update_of_ne hjk] using hnewNo j hjt
        · have hik : i≠k := fun h => hkt (h ▸ hit)
          rcases Finset.mem_insert.mp hj with hjk | hjt
          · subst j
            intro z hz hsurf hbad
            simp only [Bnext,Function.update_self,Function.update_of_ne hik] at hsurf hbad
            obtain ⟨y,hy,hey⟩ := hbad
            have hey' : Bk.beta y=(Bcur i).beta z := hey
            have hys : Bk.beta y∈range (normalSlice O T a) := by
              rw [hey']
              exact hsurf
            exact hnewNo i hit y hy hys ⟨z,hz,hey'.symm⟩
          · have hjk : j≠k := fun h => hkt (h ▸ hjt)
            simpa only [Bnext,Function.update_of_ne hik,Function.update_of_ne hjk] using
              hfamily i hit j hjt hij
  obtain ⟨V,Bfinal,hcore,havoid,hpairs,hpos,hfamily⟩ := hfinite Finset.univ
  refine ⟨V,Bfinal,hcore,havoid,hpairs,?_,?_,?_,?_,?_⟩
  · intro i j hij
    exact finite_source_hits_of_parameter_pairs (Bfinal i).beta (Bfinal j).beta
      (planeCoordinates⁻¹'lens) (hpairs i j hij)
  · intro i j hij
    rw [protected_disk_frontier_image (Bfinal j)]
    exact havoid i j hij
  · intro i z hz j hji hbad
    have hzi : (Bfinal i).beta z∈range (circleMap (A i).arcs.pair) := by
      rw [←protected_disk_frontier_image (Bfinal i)]
      exact ⟨z,hz,rfl⟩
    exact disjoint_left.mp (havoid j i hji) hbad hzi
  · intro i
    exact hpos i (Finset.mem_univ i)
  · intro i z hz hsurf j hji
    exact hfamily i (Finset.mem_univ i) j (Finset.mem_univ j) hji.symm z hz hsurf

end Poincare4D.ActualOriginalFamilyMixedPosition
