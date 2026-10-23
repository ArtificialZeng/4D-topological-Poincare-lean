import OriginalDoubleSheetTarget
import OriginalDoubleSheetStep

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
theorem originalFamilyDoubleSheetTarget_holds : originalFamilyDoubleSheetTarget := by
  classical
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A gammaL gammaR E W F N B hW f g hf hg hfg harcs hdisj
  obtain ⟨V₀,B₀,hbase,hbaseAvoid,hbasePairs,_hbaseHits,_hbaseBoundary,_hbaseExit,hbasePos,hbaseNo,_hbaseUnique⟩ :=
    originalFamilySheetFibersTarget_holds X ι r s O T Q S₂ a b A
      gammaL gammaR E W F N B hW f g hf hg harcs hdisj
  have hrf : range (normalSlice O T a) = range f := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨cellBoundary3Sphere u,?_⟩
      rw [hf,Homeomorph.symm_apply_apply]
    · rintro ⟨u,rfl⟩
      exact ⟨cellBoundary3Sphere.symm u,(hf u).symm⟩
  have hrg : range (normalSlice Q S₂ b) = range g := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨cellBoundary3Sphere u,?_⟩
      rw [hg,Homeomorph.symm_apply_apply]
    · rintro ⟨u,rfl⟩
      exact ⟨cellBoundary3Sphere.symm u,(hg u).symm⟩
  have hfgNative : (range (normalSlice O T a) ∩ range (normalSlice Q S₂ b)).Finite := by
    rw [hrf,hrg]
    exact hfg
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
        ∀ i∈t, (originalInteriorSheetPairs (Bcur i).beta (normalSlice Q S₂ b)).Finite ∧
          ∀ z, planeCoordinates z∈interior lens → (Bcur i).beta z∈range (normalSlice O T a) →
            (Bcur i).beta z∉range (normalSlice Q S₂ b) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨V₀,B₀,hbase,hbaseAvoid,hbasePairs,hbasePos,hbaseNo,by simp⟩
    | @insert k t hkt ih =>
      obtain ⟨V,Bcur,hcore,havoid,hpairs,hpos,hfamily,hmoving⟩ := ih
      obtain ⟨Vk,Bk,hlink,hnewAvoid,hnewPairs,hnewPos,hnewNo,hnewMoving,hnewCommon⟩ :=
        prepare_one_original_family_double_sheet A gammaL gammaR E W F N Bcur hW f g hf hg harcs
          havoid hfgNative (Finset.univ.erase k) k (by simp)
          (fun j _ => (hpos j).1)
      have hnewNoAll (j : ι) (hjk : j≠k) :=
        hnewNo j (Finset.mem_erase.mpr ⟨hjk,Finset.mem_univ j⟩)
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
      refine ⟨Vnext,Bnext,?_,?_,?_,?_,?_,?_⟩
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
            hnewPos
        · simpa only [Bnext,Function.update_of_ne hik] using hpos i
      · intro i z hz hsurf j hji hbad
        by_cases hik : i=k
        · subst i
          simp only [Bnext,Function.update_self,Function.update_of_ne hji] at hsurf hbad
          exact hnewNoAll j hji z hz hsurf hbad
        · by_cases hjk : j=k
          · subst j
            simp only [Bnext,Function.update_self,Function.update_of_ne hik] at hsurf hbad
            obtain ⟨w,hw,heq⟩ := hbad
            have heq' : Bk.beta w=(Bcur i).beta z := heq
            have hws : Bk.beta w∈range (normalSlice O T a) := by
              rw [heq']; exact hsurf
            exact hnewNoAll i hik w hw hws ⟨z,hz,heq.symm⟩
          · simp only [Bnext,Function.update_of_ne hik,Function.update_of_ne hjk] at hsurf hbad
            exact hfamily i z hz hsurf j hji hbad
      · intro i hi
        rcases Finset.mem_insert.mp hi with hik | hit
        · subst i
          simpa only [Bnext,Function.update_self] using (show (originalInteriorSheetPairs Bk.beta (normalSlice Q S₂ b)).Finite ∧ _ from
            ⟨hnewMoving,hnewCommon⟩)
        · have hik : i≠k := fun h => hkt (h ▸ hit)
          simpa only [Bnext,Function.update_of_ne hik] using hmoving i hit
  obtain ⟨V,Bfinal,hcore,havoid,hpairs,hpos,hfamily,hmoving⟩ := hfinite Finset.univ
  refine ⟨V,Bfinal,hcore,havoid,hpairs,?_,?_,?_,hpos,hfamily,?_,?_⟩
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
    exact (hmoving i (Finset.mem_univ i)).1
  · intro i
    exact (hmoving i (Finset.mem_univ i)).2

end Poincare4D.ActualOriginalFamilyProtectedQ
