import OriginalRelativeLensDetourTarget
import OriginalQtProtectedAmbientDetourCore
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalRelativeLensDetour
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualOriginalQtProtectedAmbientDetour (originalQtProtectedAmbientDetourTarget_holds)

/-- The accepted original detour pastes over the whole original lens, with
actual compact interior source support and all protected source fibres retained. -/
theorem originalRelativeLensDetourTarget_holds : originalRelativeLensDetourTarget := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
  let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
  dsimp only
  intro F g hWitness S s₀ β γ Q A hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
      P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
      hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal⟩ :=
    originalQtProtectedAmbientDetourTarget_holds T hT w F g hWitness S s₀ β γ Q A
      hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
    P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,?_⟩
  let Csrc := complexLens ∩ β ⁻¹' (A '' P)
  let B (t : ℝ) (z : ℂ) := if z ∈ interior complexLens then H t (β z) else β z
  have hLensC : IsCompact complexLens := ActualOriginalDiskIsolation.compact_complexLens
  have hC : IsCompact Csrc := hLensC.inter_right (hPhysicalC.isClosed.preimage hβ)
  have hCInt : Csrc ⊆ interior complexLens := by
    intro z hz
    by_contra hi
    have hf : z ∈ frontier complexLens := ⟨subset_closure hz.1,hi⟩
    exact disjoint_left.mp hPhysicalD hz.2 (Or.inl (Or.inl (Or.inr ⟨z,hf,rfl⟩)))
  have hOff (t : ℝ) (z : ℂ) (hz : z ∉ Csrc) : B t z = β z := by
    by_cases hi : z ∈ interior complexLens
    · have hn : β z ∉ A '' P := fun hp => hz ⟨interior_subset hi,hp⟩
      simpa only [B,ite_eq_left hi] using (hOutside t (β z) hn).1
    · simp only [B,ite_eq_right hi]
  have hOn (t : ℝ) (z : ℂ) (hz : z ∈ complexLens) : B t z = H t (β z) := by
    by_cases hi : z ∈ interior complexLens
    · simp only [B,ite_eq_left hi]
    · have hn : β z ∉ A '' P := fun hp => hi (hCInt ⟨hz,hp⟩)
      simp only [B,ite_eq_right hi,(hOutside t (β z) hn).1]
  have hContinuous : Continuous (fun q : ℝ × ℂ => B q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.2 ∈ interior complexLens
    · apply (hH.continuous.comp (continuous_fst.prodMk (hβ.comp continuous_snd))).continuousAt.congr
      filter_upwards [(isOpen_interior.preimage continuous_snd).mem_nhds hp] with q hq
      exact (show B q.1 q.2 = H q.1 (β q.2) from by simp only [B,ite_eq_left (show q.2 ∈ interior complexLens from hq)]).symm
    · have hpC : p.2 ∈ Csrcᶜ := fun h => hp (hCInt h)
      apply (hβ.comp continuous_snd).continuousAt.congr
      filter_upwards [(hC.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hpC] with q hq
      exact (hOff q.1 q.2 hq).symm
  have hSmooth (hβS : ContMDiff IPlane JFour ∞ β) :
      ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B q.1 q.2) := by
    have hNew : ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞
        (fun q : ℝ × ℂ => H q.1 (β q.2)) :=
      hH.comp (contMDiff_fst.prodMk (hβS.comp contMDiff_snd))
    have hOld : ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞
        (fun q : ℝ × ℂ => β q.2) := hβS.comp contMDiff_snd
    intro p
    by_cases hp : p.2 ∈ interior complexLens
    · apply hNew.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_interior.preimage continuous_snd).mem_nhds hp] with q hq
      simp only [B,ite_eq_left (show q.2 ∈ interior complexLens from hq)]
    · have hpC : p.2 ∈ Csrcᶜ := fun h => hp (hCInt h)
      apply hOld.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(hC.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hpC] with q hq
      exact hOff q.1 q.2 hq
  have hZero : B 0 = β := by
    funext z
    simp [B,hH0]
  have hProtectedSub : g '' K ∪ Q ∪ range S ⊆
      g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S := by
    intro y hy
    simp only [mem_union] at hy ⊢
    tauto
  have hProtected (t : ℝ) (y : ieSet T v) (hy : y ∈ g '' K ∪ Q ∪ range S) : H t y = y :=
    (hOutside t y (fun hp => disjoint_left.mp hPhysicalD hp (hProtectedSub hy))).1
  have hIff (t : ℝ) (z : ℂ) (y : ieSet T v) (hy : y ∈ g '' K ∪ Q ∪ range S) :
      B t z = y ↔ β z = y := by
    by_cases hi : z ∈ interior complexLens
    · simp only [B,ite_eq_left hi]
      constructor
      · intro he
        exact (H t).injective (he.trans (hProtected t y hy).symm)
      · intro he
        rw [he,hProtected t y hy]
    · simp only [B,ite_eq_right hi]
  have hSourceGerm (t : ℝ) (z : ℂ) (hz : β z ∈ g '' K ∪ Q ∪ range S) :
      (B t) =ᶠ[𝓝 z] β := by
    have hn : z ∉ Csrc := fun hp => disjoint_left.mp hPhysicalD hp.2 (hProtectedSub hz)
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hn] with y hy
    exact hOff t y hy
  have hEnds (t : ℝ) (s : ℝ) (hs : s ∈ Icc 0 a ∪ Icc b 1) : B t (γ s) = β (γ s) := by
    by_cases hi : γ s ∈ interior complexLens
    · simpa only [B,ite_eq_left hi] using (hEndFixed t s hs).1
    · simp only [B,ite_eq_right hi]
  have hArc (t : ℝ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : B t (γ s) = H t (β (γ s)) := by
    by_cases hs0 : s = 0
    · subst s
      exact (hEnds t 0 (Or.inl ⟨le_rfl,ha.le⟩)).trans
        ((hEndFixed t 0 (Or.inl ⟨le_rfl,ha.le⟩)).1.symm)
    by_cases hs1 : s = 1
    · subst s
      exact (hEnds t 1 (Or.inr ⟨hb.le,le_rfl⟩)).trans
        ((hEndFixed t 1 (Or.inr ⟨hb.le,le_rfl⟩)).1.symm)
    have hsi : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),lt_of_le_of_ne hs.2 hs1⟩
    simp only [B,ite_eq_left (hInterior s hsi)]
  refine ⟨Csrc,B,rfl,hC,hCInt,hContinuous,hSmooth,hZero,hOn,hOff,?_,hIff,hSourceGerm,hEnds,hArc,?_⟩
  · intro t z hz
    exact hOff t z (fun hc => hz hc.1)
  · intro s hs
    rw [hArc 1 s hs]
    exact hFinal s hs

end Poincare4D.ActualOriginalRelativeLensDetour

#print axioms Poincare4D.ActualOriginalRelativeLensDetour.originalRelativeLensDetourTarget_holds
