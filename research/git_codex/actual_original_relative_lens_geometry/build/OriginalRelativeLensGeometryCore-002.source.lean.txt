import OriginalRelativeLensGeometryTarget
import OriginalQtSafeMatchedWindowCore
import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalRelativeLensGeometry
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (selfPairs)

/-- The fixed-support detour transports the smooth immersed lens and its actual source ledgers. -/
theorem originalRelativeLensGeometryTarget_holds : originalRelativeLensGeometryTarget := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  dsimp only
  intro F g hWitness S s₀ β d O γ Q A hO hOC hOI hEq hβS hRank
    hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
      P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
      hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
      hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
      AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis⟩ :=
    ActualOriginalQtSafeMatchedWindow.originalQtSafeMatchedWindowTarget_holds
      T hT w F g hWitness S s₀ β γ Q A hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
    P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
    hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
    AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,?_⟩
  have hB₁S : ContMDiff IPlane JFour ∞ (B 1) :=
    (hBS hβS).comp (contMDiff_const.prodMk contMDiff_id)
  have hOffGerm (z : ℂ) (hz : z ∉ Csrc) : (B 1) =ᶠ[𝓝 z] β := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds (show z ∈ Csrcᶜ from hz)] with x hx
    exact hBOff 1 x hx
  have hB₁Rank : ∀ z ∈ complexLens, Injective (mfderiv IPlane JFour (B 1) z) := by
    intro z hz
    by_cases hzInt : z ∈ interior complexLens
    · have hOnGerm : (B 1) =ᶠ[𝓝 z] (H 1) ∘ β := by
        filter_upwards [isOpen_interior.mem_nhds hzInt] with x hx
        exact hBOn 1 x (interior_subset hx)
      have hSrc : β z ∈ (H 1).toPartialDiffeomorph.source := by
        exact mem_univ _
      have hInv : Injective (mfderiv JFour JFour (H 1) (β z)) :=
        (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
          (H 1).toPartialDiffeomorph (by simp) hSrc).bijective.injective
      rw [hOnGerm.mfderiv_eq (I := IPlane) (I' := JFour),
        mfderiv_comp z ((H 1).contMDiff.mdifferentiableAt (by simp))
          (hβS.mdifferentiableAt (by simp))]
      exact (tangentSpaceCast JFour _ _).injective.comp (hInv.comp (hRank z hz))
    · rw [(hOffGerm z (fun h => hzInt (hCInt h))).mfderiv_eq (I := IPlane) (I' := JFour)]
      exact (tangentSpaceCast JFour _ _).injective.comp (hRank z hz)
  have hSameValue (x y : ℂ) (hx : x ∈ complexLens) (hy : y ∈ complexLens) :
      B 1 x = B 1 y ↔ β x = β y := by
    rw [hBOn 1 x hx, hBOn 1 y hy]
    exact (H 1).injective.eq_iff
  refine ⟨hB₁S,hB₁Rank,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨U,hU,hCU,hUI,hUC⟩ :=
      exists_open_between_and_isCompact_closure hC isOpen_interior hCInt
    have hOU : IsCompact (closure (O ∪ U)) := by
      rw [closure_union]
      exact hOC.union hUC
    refine ⟨U,hU,hCU,hUC,hUI,hO.union hU,hOU,?_,?_⟩
    · rw [closure_union]
      exact union_subset hOI hUI
    · intro z hz
      have hzO : z ∉ closure O := fun hzO => hz (by rw [closure_union]; exact Or.inl hzO)
      have hzC : z ∉ Csrc := fun hzC =>
        hz (by rw [closure_union]; exact Or.inr (subset_closure (hCU hzC)))
      exact (hBOff 1 z hzC).trans (hEq hzO)
  · intro z hz
    exact hOffGerm z (fun h => hz.2 (hCInt h))
  · ext p
    constructor
    · rintro ⟨hx,hy,hne,heq⟩
      exact ⟨hx,hy,hne,(hSameValue p.1 p.2 hx hy).mp heq⟩
    · rintro ⟨hx,hy,hne,heq⟩
      exact ⟨hx,hy,hne,(hSameValue p.1 p.2 hx hy).mpr heq⟩
  · ext p
    constructor
    · rintro ⟨hx,hy,heq⟩
      exact ⟨hx,hy,(hBFibre 1 p.1 (g p.2) (Or.inl (Or.inl ⟨p.2,hy,rfl⟩))).mp heq⟩
    · rintro ⟨hx,hy,heq⟩
      exact ⟨hx,hy,(hBFibre 1 p.1 (g p.2) (Or.inl (Or.inl ⟨p.2,hy,rfl⟩))).mpr heq⟩
  · intro y hy
    ext z
    rcases hy with hy | hy
    · exact hBFibre 1 z y (Or.inl (Or.inr hy))
    · exact hBFibre 1 z y (Or.inr hy)
  · intro z hz
    exact hBGerm 1 z (Or.inl (Or.inl hz))

end Poincare4D.ActualOriginalRelativeLensGeometry

#print axioms Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds
