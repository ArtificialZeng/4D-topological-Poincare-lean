import OriginalProtectedSource
import FixedBoundaryCapData
import MixedGermTransport

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualControlledBoundarySelfCleaning ActualOriginalMixedTransversality
open ActualOriginalFixedSphereMixedTriples ActualFixedSheetTransverseStep

/-- Actual original cap cleanup with explicit final map. SAME original d0/g,
real protected-source injection and exact original mixed ledger/germs; the
marked collar is narrowed, not silently assumed unchanged on a larger band. -/
theorem cleanup_fixed_base
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g d0 d : ℂ → ieSet T (T.children 1 w).1) (a : ℝ) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ContMDiff IPlane JFour ∞ g → FixedCapBase T hT w g d0 d a →
    ∃ β : ℂ → ieSet T (T.children 1 w).1,
      FixedCapBase T hT w g d0 β (a/2) ∧ BoundarySelfClean β := by
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let pt := betaPt (T.sign 1 v j)
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro hg hBase
  rcases hBase with ⟨ha,haR,ha1,hd0,hr0,hd,hr,hi,ht,hn,hself,hinv,hdouble,
    hrel,hmark,hcollar,hunit,havoid,hband,hboundary,hhits,hpairs,hplane,_hcompl,
    hsphere,hNoLeft,hDoubleAvoid,hNoRight⟩
  let S := closedBall (0:ℂ) 1
  let K : Set ℂ := OriginalExpandedDisk T w
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let A : Set (ieSet T v) := (g '' K)ᶜ
  let U := cleanSource d g K a
  have hK : IsCompact K := isCompact_closedBall _ _
  have hA : IsOpen A := (hK.image hg.continuous).isClosed.isOpen_compl
  have hU : IsOpen U := cleanSource_open d g hd.continuous hg.continuous K hK a
  have hdUA : MapsTo d U A := cleanSource_mapsTo d g K a
  have hProtected : InjOn d (S\U) := protected_source_injective d g K a hcollar hNoLeft
  have hSphereProtected : sphere (0:ℂ) 1⊆S\U := cleanSource_circle_protected d g K a ha
  let Bs : Unit → Set ℂ := fun _ => ∅
  let Os : Unit → Set (ieSet T v) := fun _ => univ
  obtain ⟨β,hControl,hClean,hFixedCircle,hMoved,hInc,hGerm,_hEndImages⟩ :=
    controlledBoundary_with_consequences (ieSet T v) d hd S U (isCompact_closedBall _ _) hU
      hr (fun z _ => hi z) ht hn hProtected hSphereProtected A hA hdUA
      Unit Bs Os (fun _ => isCompact_empty) (fun _ => isOpen_univ)
      (fun _ _ hz => False.elim hz)
  have hShape := hControl
  rcases hShape with ⟨hβ,hβrank,_hβintS,hβtrans,hβno,hrelβ,hβpairs,hβinv,hβimages,_hSupport⟩
  have hβint (z : ℂ) : JFour.IsInteriorPoint (β z) := lIsInteriorPoint (ieFamily T v) (β z)
  have hIncK (x y : ℂ) (hy : y∈K) : β x=g y ↔ d x=g y :=
    hInc x (g y) (fun hmem => hmem ⟨y,hy,rfl⟩)
  have hGermK (x y : ℂ) (hy : y∈K) (heq : β x=g y) : β =ᶠ[𝓝 x] d :=
    hGerm x (g y) (fun hmem => hmem ⟨y,hy,rfl⟩) heq
  have hRelNew : RelativeReplacement d0 β (ball (0:ℂ) (1-(a/2)/2)) := by
    apply relativeReplacement_mono (relativeReplacement_trans hd0.continuous hrel hrelβ)
    apply union_subset
    · exact ball_subset_ball (by linarith)
    · intro z hz
      have hb : ‖z‖<1-a/4 := mem_ball_zero_iff.mp hz.1
      apply mem_ball_zero_iff.mpr
      linarith
  have hMarkNew (z : ℂ) (hz : |‖z‖-1|<(a/2)/2) :
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(pt:ℂ)) ∧
      β z=(ieMarkedChart T v hT j).toPartialEquiv (z,(pt:ℂ)) := by
    have hold := hmark z (hz.trans (by linarith))
    have hfix := controlled_fixed_value hControl z (cleanSource_annulus_not_mem d g K a z hz)
    exact ⟨hold.1,hfix.trans hold.2⟩
  have hCollNew : InjOn β (compactSourceCollar ((a/2)/4)) := by
    intro x hx y hy hxy
    have hxSmall : |‖x‖-1|<(a/2)/2 := by
      change |‖x‖-1|≤(a/2)/4 at hx
      linarith
    have hySmall : |‖y‖-1|<(a/2)/2 := by
      change |‖y‖-1|≤(a/2)/4 at hy
      linarith
    have hxOld : x∈compactSourceCollar (a/4) := by
      change |‖x‖-1|≤a/4
      change |‖x‖-1|≤(a/2)/4 at hx
      linarith
    have hyOld : y∈compactSourceCollar (a/4) := by
      change |‖y‖-1|≤a/4
      change |‖y‖-1|≤(a/2)/4 at hy
      linarith
    have hfx := controlled_fixed_value hControl x (cleanSource_annulus_not_mem d g K a x hxSmall)
    have hfy := controlled_fixed_value hControl y (cleanSource_annulus_not_mem d g K a y hySmall)
    exact hcollar hxOld hyOld (hfx.symm.trans (hxy.trans hfy))
  have hUnitNew (z : Circle) : fVal T v (β (z:ℂ))=
      TorusNeighborhood.innerTorPoint T v j (z,pt) := by
    have hz : (z:ℂ)∈sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)
    rw [hFixedCircle (z:ℂ) hz]
    exact hunit z
  have hAvoidNew (z : ℂ) (hz : |‖z‖-1|<(a/2)/2) :
      ∀ y : OriginalExpandedDisk T w, β z≠g (y:ℂ) := by
    intro y
    exact (hIncK z y y.property).not.mpr (havoid z (hz.trans (by linarith)) y)
  have hBandNew (z : ℂ) (hzlo : 1-a/2≤‖z‖) (hzhi : ‖z‖≤1) :
      ∀ y : OriginalExpandedDisk T w, β z≠g (y:ℂ) := by
    intro y
    exact (hIncK z y y.property).not.mpr (hband z (by linarith) hzhi y)
  have hBoundaryNew : Disjoint (β '' S) (g '' sphere (0:ℂ) R) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hgy⟩
    have hyK : y∈K := sphere_subset_closedBall hy
    have hold := (hIncK x y hyK).mp hgy.symm
    exact Set.disjoint_left.mp hboundary ⟨x,hx,rfl⟩ ⟨y,hy,hold.symm⟩
  have hRange (x : ℂ) : β x∈g '' K ↔ d x∈g '' K := by
    constructor
    · rintro ⟨y,hy,hgy⟩
      exact ⟨y,hy,((hIncK x y hy).mp hgy.symm).symm⟩
    · rintro ⟨y,hy,hgy⟩
      exact ⟨y,hy,((hIncK x y hy).mpr hgy.symm).symm⟩
  have hHitsNew : {z : ℂ | z∈S ∧ β z∈g '' K}.Finite := by
    simpa only [hRange] using hhits
  have hPairsEq : {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ β p.1=g p.2}=
      {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ d p.1=g p.2} := by
    ext p
    constructor
    · rintro ⟨hx,hy,heq⟩
      exact ⟨hx,hy,(hIncK p.1 p.2 hy).mp heq⟩
    · rintro ⟨hx,hy,heq⟩
      exact ⟨hx,hy,(hIncK p.1 p.2 hy).mpr heq⟩
  have hPairsNew : {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ β p.1=g p.2}.Finite := by
    rw [hPairsEq]
    exact hpairs
  have hPlaneNew : PlaneMixedSurjectiveOn β g (S ×ˢ K) :=
    plane_mixed_of_germs (S ×ˢ K) hplane (fun p hp heq => hGermK p.1 p.2 hp.2 heq)
  let q : CellBoundary 3 → ℂ := fun p => R • CompressionSphere.sxy p
  have hR : 0<R := mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 w))
  obtain ⟨hq,hqRange⟩ := exactRadiusSphereTarget_holds R hR
  have hqK (p : CellBoundary 3) : q p∈K := by
    change q p∈closedBall (0:ℂ) R
    rw [←hqRange]
    exact mem_range_self p
  have hCover : K⊆range q := by
    change closedBall (0:ℂ) R⊆range (fun p : CellBoundary 3 => R • CompressionSphere.sxy p)
    rw [hqRange]
  have hSphereNew : NativeMixedSurjectiveOn β (g ∘ q) (S ×ˢ univ) :=
    sphere_mixed_of_germs (g ∘ q) (S ×ˢ univ) hsphere
      (fun p _ heq => hGermK p.1 (q p.2) (hqK p.2) heq)
  have hComplNew := (originalMixedTransportTarget_holds (ieSet T v) β g q hβ hg hq
    S K hCover hSphereNew).2
  have hNoLeftNew : ∀ x∈S, ∀ x'∈S, ∀ y∈K,
      x≠x' → β x=β x' → β x=g y → False := by
    intro x hx x' hx' y hy hne heq hgy
    have hxOld := (hIncK x y hy).mp hgy
    have hxOld' := (hIncK x' y hy).mp (heq.symm.trans hgy)
    exact hNoLeft x hx x' hx' y hy hne (hxOld.trans hxOld'.symm) hxOld
  have hDoubleSub : doublePointImages g K⊆g '' K := by
    rintro z ⟨y,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p.1,hp.1,rfl⟩
  have hDoubleNew : Disjoint (β '' S) (doublePointImages g K) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ hz
    obtain ⟨y,hy,hgy⟩ := hDoubleSub hz
    have hold := (hIncK x y hy).mp hgy.symm
    have hβd : β x=d x := hgy.symm.trans hold.symm
    exact Set.disjoint_left.mp hDoubleAvoid ⟨x,hx,rfl⟩ (hβd ▸ hz)
  have hNoRightNew : ∀ x∈S, ∀ y∈K, ∀ y'∈K,
      y≠y' → g y=g y' → β x=g y → False := by
    intro x hx y hy y' hy' hne heq hgy
    exact hNoRight x hx y hy y' hy' hne heq ((hIncK x y hy).mp hgy)
  refine ⟨β,?_,hClean⟩
  dsimp only [FixedCapBase]
  exact ⟨half_pos ha,(by linarith),(by linarith),hd0,hr0,hβ,hβrank,hβint,
    hβtrans,hβno,hβpairs,hβinv,hβimages,hRelNew,hMarkNew,hCollNew,hUnitNew,
    hAvoidNew,hBandNew,hBoundaryNew,hHitsNew,hPairsNew,hPlaneNew,hComplNew,
    hSphereNew,hNoLeftNew,hDoubleNew,hNoRightNew⟩

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.cleanup_fixed_base
