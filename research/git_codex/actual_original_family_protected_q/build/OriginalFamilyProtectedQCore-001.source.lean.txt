import OriginalFamilyProtectedQTarget
import OriginalDoubleSheetCore
import OriginalProtectedFibersStep

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyProtectedQ
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualNativeDualClearingNext

open ActualOriginalFamilyCrossPreparation ActualOriginalFamilyBoundaryAvoidance

open ActualOriginalFamilyMixedPosition ActualOriginalFamilySheetFibers

/-- Each genuine mixed-self-triple removal preserves every other-disk fiber
pointwise. All original family outputs and previously established unique fibers
therefore survive the finite induction on the SAME final family. -/
theorem originalFamilyProtectedQLeavesTarget_holds : originalFamilyProtectedQLeavesTarget := by
  classical
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A gammaL gammaR E W F N B hW f g hf hg hfg harcs hdisj
  obtain ⟨V₀,B₀,hbase,hbaseAvoid,hbasePairs,_hbaseHits,_hbaseBoundary,_hbaseExit,hbasePos,hbaseNo,hbaseMoving,hbaseCommon⟩ :=
    originalFamilyDoubleSheetTarget_holds X ι r s O T Q S₂ a b A
      gammaL gammaR E W F N B hW f g hf hg hfg harcs hdisj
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
        (∀ i, GoodSheet (Bcur i).beta) ∧
        (∀ i z, z∈planeCoordinates⁻¹'lens →
          (Bcur i).beta z∈range (normalSlice O T a) → ∀ j, j≠i →
          (Bcur i).beta z∉(Bcur j).beta '' (planeCoordinates⁻¹'lens)) ∧
        (∀ i, (originalInteriorSheetPairs (Bcur i).beta (normalSlice Q S₂ b)).Finite) ∧
        (∀ i z, planeCoordinates z∈interior lens → (Bcur i).beta z∈range (normalSlice O T a) →
          (Bcur i).beta z∉range (normalSlice Q S₂ b)) ∧
        ∀ i∈t, ∀ q∈originalInteriorSheetPairs (Bcur i).beta (normalSlice O T a),
          ∀ z∈planeCoordinates⁻¹'lens, (Bcur i).beta z=(Bcur i).beta q.1 → z=q.1 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨V₀,B₀,hbase,hbaseAvoid,hbasePairs,hbasePos,hbaseNo,hbaseMoving,hbaseCommon,by simp⟩
    | @insert k t hkt ih =>
      obtain ⟨V,Bcur,hcore,havoid,hpairs,hpos,hfamily,hmoving,hcommon,hunique⟩ := ih
      obtain ⟨Vk,Bk,hlink,hnewPos,hcross,hcrossMoving⟩ :=
        restore_one_original_family_protected_fibers A gammaL gammaR E W F N Bcur hW f g hf hg harcs
          k (hpos k).2 (hfamily k) (hcommon k)
      have hnewAvoid (j : ι) (hkj : k≠j) :
          Disjoint (Bk.beta '' (planeCoordinates⁻¹'lens)) (range (circleMap (A j).arcs.pair)) := by
        apply disjoint_left.mpr
        rintro y ⟨z,hz,rfl⟩ hy
        have hy' : Bk.beta z∈(Bcur j).beta '' (planeCoordinates⁻¹'frontier lens) :=
          (protected_disk_frontier_image (Bcur j)).symm ▸ hy
        obtain ⟨w,hw,heq⟩ := hy'
        have hwD : w∈planeCoordinates⁻¹'lens := by
          change planeCoordinates w∈lens
          exact isClosed_lens.closure_eq ▸ hw.1
        have hold := (hcross j hkj.symm z w hwD).mp heq.symm
        have hs : (Bcur k).beta z=Bk.beta z := hold.trans heq
        exact disjoint_left.mp (havoid k j hkj) ⟨z,hz,hs⟩ hy
      have hnewPairs (j : ι) (hkj : k≠j) :
          {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
            Bk.beta p.1=(Bcur j).beta p.2}.Finite := by
        apply (hpairs k j hkj).subset
        intro p hp
        exact ⟨hp.1,hp.2.1,(hcross j hkj.symm p.1 p.2 hp.2.1).mp hp.2.2⟩
      have hnewMoving : (originalInteriorSheetPairs Bk.beta (normalSlice Q S₂ b)).Finite := by
        apply (hmoving k).subset
        intro q hq
        exact ⟨hq.1,(hcrossMoving q.1 (normalSlice Q S₂ b q.2) (mem_range_self q.2)).mp hq.2⟩
      have hnewCommon : ∀ z, planeCoordinates z∈interior lens →
          Bk.beta z∈range (normalSlice O T a) → Bk.beta z∉range (normalSlice Q S₂ b) := by
        intro z hz hs hhit
        obtain ⟨u,hu⟩ := hhit
        have hold := (hcrossMoving z (normalSlice Q S₂ b u) (mem_range_self u)).mp hu.symm
        have heq : (Bcur k).beta z=Bk.beta z := hold.trans hu
        exact hcommon k z hz (by rw [heq]; exact hs) ⟨u,hold.symm⟩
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
      refine ⟨Vnext,Bnext,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
      · intro i
        by_cases hik : i=k
        · subst i
          simpa only [GoodSheet,Bnext,Function.update_self] using
            (show GoodSheet Bk.beta from ⟨hnewPos.1,hnewPos.2.1⟩)
        · simpa only [Bnext,Function.update_of_ne hik] using hpos i
      · intro i z hz hsurf j hji hbad
        by_cases hik : i=k
        · subst i
          simp only [Bnext,Function.update_self,Function.update_of_ne hji] at hsurf hbad
          obtain ⟨w,hw,heq⟩ := hbad
          have heq' : Bk.beta z=(Bcur j).beta w := heq.symm
          have hold := (hcross j hji z w hw).mp heq'
          have hs : (Bcur k).beta z=Bk.beta z := hold.trans heq'.symm
          exact hfamily k z hz (by rw [hs]; exact hsurf) j hji ⟨w,hw,hold.symm⟩
        · by_cases hjk : j=k
          · subst j
            simp only [Bnext,Function.update_self,Function.update_of_ne hik] at hsurf hbad
            obtain ⟨w,hw,heq⟩ := hbad
            have heq' : Bk.beta w=(Bcur i).beta z := heq
            have hold := (hcross i hik w z hz).mp heq'
            exact hfamily i z hz hsurf k hji ⟨w,hw,hold⟩
          · simp only [Bnext,Function.update_of_ne hik,Function.update_of_ne hjk] at hsurf hbad
            exact hfamily i z hz hsurf j hji hbad
      · intro i
        by_cases hik : i=k
        · subst i
          simpa only [Bnext,Function.update_self] using hnewMoving
        · simpa only [Bnext,Function.update_of_ne hik] using hmoving i
      · intro i
        by_cases hik : i=k
        · subst i
          simpa only [Bnext,Function.update_self] using hnewCommon
        · simpa only [Bnext,Function.update_of_ne hik] using hcommon i
      · intro i hi
        rcases Finset.mem_insert.mp hi with hik | hit
        · subst i
          simpa only [Bnext,Function.update_self] using hnewPos.2.2
        · have hik : i≠k := fun h => hkt (h ▸ hit)
          simpa only [Bnext,Function.update_of_ne hik] using hunique i hit
  obtain ⟨V,Bfinal,hcore,havoid,hpairs,hpos,hfamily,hmoving,hcommon,hunique⟩ := hfinite Finset.univ
  refine ⟨V,Bfinal,hcore,havoid,hpairs,?_,?_,?_,hpos,hfamily,?_,?_,hcommon⟩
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
    exact hunique i (Finset.mem_univ i)
  · intro i
    apply ((hmoving i).image Prod.fst).subset
    rintro z ⟨hz,⟨u,hu⟩⟩
    exact ⟨(z,u),⟨hz,hu.symm⟩,rfl⟩

end Poincare4D.ActualOriginalFamilyProtectedQ
