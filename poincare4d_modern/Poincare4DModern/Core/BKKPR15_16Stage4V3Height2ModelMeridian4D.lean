import Poincare4DModern.Core.BKKPR15_16Stage4V3GenusOneInward4D

/-! Full local V3 dual of the actual explicit genus-one height-two
model after attaching its upper stages and caps in the nonpositive
quadrants. All of the higher/body/cap clearing clauses follow from
actual geometric support, rather than being assumptions of a meridian
closure or of an arbitrary grope. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- The geometric meridian of the actual normalized model root remains
a dual of the height-two grope when the specified upper pieces lie in
the opposite torus quadrants. Its exact collar and root patch are also
preserved. The concrete model's upper attachments, not an arbitrary
grope existence hypothesis, supply these region constraints. -/
theorem exists_genusOne_height2_meridian_v3
    (G : SmoothModelHeight2Grope4D genusOneBaseBoundaryA3)
    (hg : G.stage1.toThickened.genus=1) (ψ : SmoothEucDiffeo 2)
    (houter : ∀ x : Euc2, 1≤‖x‖ → ψ.toEquiv x=x)
    (hhole : ∀ x : Euc2, ‖x‖≤1/16 → ψ.toEquiv x=x)
    (hbase : G.stage1.baseMap = fun z => genusOneBaseMapA3 (euc2ProdToEuc4
      (ψ.toEquiv (euc4FstCLM z),euc4SndCLM z)))
    (htorus : ∀ j, G.stage1.torusMap j=id)
    (hA : ∀ j z, z ∈ (G.stage2A j).toThickened.thickening → z 0 ≤ 0 ∨ z 2 ≤ 0)
    (hB : ∀ j z, z ∈ (G.stage2B j).toThickened.thickening → z 0 ≤ 0 ∨ z 2 ≤ 0)
    (hCaps : ∀ z ∈ G.toEmbeddedCappedGrope4D.capsCarrier, z 0 ≤ 0 ∨ z 2 ≤ 0) :
    ∃ (D : CInfFramedSphere Euc4 ∅) (c : Euc2) (ρ : ℝ) (patch : C(ClosedD2,SphereS2)),
      0<ρ ∧ ‖c‖+ρ<1 ∧
      (∀ j : Fin G.stage1.toThickened.genus, punctureRadius G.stage1.toThickened.genus + ρ <
        ‖c-punctureCenter G.stage1.toThickened.genus j‖) ∧
      IsEmbedding patch ∧ patch ⟨0,mem_closedBall_self zero_le_one⟩=v3MeridianPole ∧
      (∀ w v, Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w,v)) ∘ sphereLocalFramedMap4D D w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      (∀ u v : ClosedD2, D.framing (patch u,v) =
        G.stage1.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1))) ∧
      G.stage1.baseMap (euc2ProdToEuc4 (c,0)) = D.core v3MeridianPole ∧
      range D.core ∩ G.stage1.toThickened.coreSurface = {D.core v3MeridianPole} ∧
      (∀ w : SphereS2, D.core w ∈ G.stage1.toThickened.coreSurface → w=v3MeridianPole) ∧
      IsManifoldTransverseAt 4
        (fun z : Euc2 => G.stage1.baseMap (euc2ProdToEuc4 (z,0)))
        (sphereLocalCoreMap4D D v3MeridianPole) c (sphereLocalCoord4D v3MeridianPole) ∧
      (∀ orient : SmoothOrientation4D Euc4,
        |manifoldTransverseSign4D orient
          (fun z : Euc2 => G.stage1.baseMap (euc2ProdToEuc4 (z,0)))
          (sphereLocalCoreMap4D D v3MeridianPole) c (sphereLocalCoord4D v3MeridianPole)|=1) ∧
      Disjoint (D.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range patch})
        G.toEmbeddedCappedGrope4D.bodyCarrier ∧
      (∀ j, Disjoint (range D.framing) (G.stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range D.framing) (G.stage2B j).toThickened.thickening) ∧
      Disjoint (range D.framing) G.toEmbeddedCappedGrope4D.capsCarrier ∧
      Disjoint (range D.framing) (range nvV3OuterCollar.collarMap) := by
  obtain ⟨D,c,ρ,patch,hρ,hRoom,hPunct,hPatchEmb,hPole,hDreg,hMer,hRootClear,hCollar,hPos⟩ :=
    exists_genusOne_root_meridian_v3 G.stage1 hg ψ houter hhole hbase htorus
  have hAclear (j : Fin G.stage1.toThickened.genus) :
      Disjoint (range D.framing) (G.stage2A j).toThickened.thickening := by
    refine disjoint_left.mpr fun z hz hd => ?_
    rcases hA j z hd with h | h
    · linarith [(hPos z hz).1]
    · linarith [(hPos z hz).2]
  have hBclear (j : Fin G.stage1.toThickened.genus) :
      Disjoint (range D.framing) (G.stage2B j).toThickened.thickening := by
    refine disjoint_left.mpr fun z hz hd => ?_
    rcases hB j z hd with h | h
    · linarith [(hPos z hz).1]
    · linarith [(hPos z hz).2]
  have hCapsClear : Disjoint (range D.framing) G.toEmbeddedCappedGrope4D.capsCarrier := by
    refine disjoint_left.mpr fun z hz hd => ?_
    rcases hCaps z hd with h | h
    · linarith [(hPos z hz).1]
    · linarith [(hPos z hz).2]
  have hClose : Disjoint (D.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range patch})
      G.toEmbeddedCappedGrope4D.bodyCarrier := by
    have hSub : D.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range patch} ⊆ range D.framing :=
      image_subset_range _ _
    exact Disjoint.union_right
      (Disjoint.union_right hRootClear
        (disjoint_iUnion_right.mpr fun j => (hAclear j).mono_left hSub))
      (disjoint_iUnion_right.mpr fun j => (hBclear j).mono_left hSub)
  obtain ⟨heq,huniq,hpre,_,_⟩ := v3_product_meridian_unique_and_higher
    G D patch v3MeridianPole hPole c hρ hRoom hPunct hMer hClose
  have htr := v3_product_meridian_transverse_of_regular
    G.stage1 D patch v3MeridianPole hPole c hρ hRoom hPunct hMer
    (hDreg v3MeridianPole ⟨0,mem_closedBall_self zero_le_one⟩)
  have hLocal : sphereLocalCoreMap4D D v3MeridianPole (sphereLocalCoord4D v3MeridianPole) =
      D.core v3MeridianPole := by
    unfold sphereLocalCoreMap4D
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact D.extMap_eq v3MeridianPole ⟨0,mem_closedBall_self zero_le_one⟩
  have hSign (orient : SmoothOrientation4D Euc4) :
      |manifoldTransverseSign4D orient
        (fun z : Euc2 => G.stage1.baseMap (euc2ProdToEuc4 (z,0)))
        (sphereLocalCoreMap4D D v3MeridianPole) c (sphereLocalCoord4D v3MeridianPole)|=1 :=
    v3_abs_sign_of_transverse orient (heq.trans hLocal.symm) htr
  exact ⟨D,c,ρ,patch,hρ,hRoom,hPunct,hPatchEmb,hPole,hDreg,hMer,heq,huniq,hpre,
    htr,hSign,hClose,hAclear,hBclear,hCapsClear,hCollar⟩

#print axioms exists_genusOne_height2_meridian_v3
end Poincare4DModern.Core
