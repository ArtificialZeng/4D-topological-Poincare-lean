import Poincare4DModern.Core.BKKPR15_16Stage4V3Height2ModelMeridian4D
import Poincare4DModern.Core.BKKPR15_16_A3_Height2Model4D

/-! Decision 8 local model: the actual nonempty genus-one height-two
model of A3, its actual normalized root and regular outer collar,
and an explicit regular framed sphere satisfying every local V3
geometric-dual clause. The full OG witness is still separate. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem v3_height2_model_meridian_nonvacuous :
    let G := euclideanHeight2ModelGrope_A3_height2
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
  dsimp only
  let G := euclideanHeight2ModelGrope_A3_height2
  have hGenus : G.stage1.toThickened.genus=1 := by
    change euclideanHeight2ModelGrope_A3_height2.stage1.toThickened.genus=1
    rw [euclideanHeight2ModelGrope_A3_height2_stage1,genusOneModelStage_A3_genus]
  let ψ := SmoothEucDiffeo.refl 2
  have hBase : G.stage1.baseMap = fun z => genusOneBaseMapA3
      (euc2ProdToEuc4 (ψ.toEquiv (euc4FstCLM z),euc4SndCLM z)) := by
    change euclideanHeight2ModelGrope_A3_height2.stage1.baseMap = _
    rw [euclideanHeight2ModelGrope_A3_height2_stage1,genusOneModelStage_A3_baseMap]
    funext z
    change genusOneBaseMapA3 z = genusOneBaseMapA3 (euc2ProdToEuc4 (euc4ToEuc2Prod z))
    rw [euc2ProdToEuc4_euc4ToEuc2Prod]
  have hTorus : ∀ j, G.stage1.torusMap j=id := by
    change ∀ j, euclideanHeight2ModelGrope_A3_height2.stage1.torusMap j=id
    rw [euclideanHeight2ModelGrope_A3_height2_stage1]
    exact genusOneModelStage_A3_torusMap
  obtain ⟨hA,hB,hCaps⟩ := euclideanHeight2ModelGrope_A3_posPos_disjoint_higher
  have hNeg (S : Set Euc4) (hS : Disjoint euclideanPosPosQuadA3 S) :
      ∀ z ∈ S, z 0≤0 ∨ z 2≤0 := by
    intro z hz
    by_contra! hn
    exact disjoint_left.mp hS (show z ∈ euclideanPosPosQuadA3 from hn) hz
  exact exists_genusOne_height2_meridian_v3 G hGenus ψ (fun _ _ => rfl) (fun _ _ => rfl) hBase hTorus
    (fun j => hNeg _ (hA j)) (fun j => hNeg _ (hB j)) (hNeg _ hCaps)

/-- Exact inward collar for the same actual height-two model, with the
smooth identity disk normalization (the constructor chose literal
canonical holes rather than an opaque homeomorphism). -/
theorem v3_height2_model_collar_nonvacuous :
    let G := euclideanHeight2ModelGrope_A3_height2
    (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc2)‖ ≤ 1/2 →
      nvV3OuterCollar.collarMap p =
        G.stage1.baseMap (euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,p.1.2.1))) ∧
    (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc2)‖ ≤ 1/2 →
      ∀ j : Fin G.stage1.toThickened.genus,
        punctureRadius G.stage1.toThickened.genus <
          ‖(2:ℝ) • p.1.1.1-punctureCenter G.stage1.toThickened.genus j‖) ∧
    nvV3OuterCollar.collarMap '' outerCollarInnerOpen ⊆ G.stage1.toThickened.intSet := by
  dsimp only
  rw [euclideanHeight2ModelGrope_A3_height2_stage1]
  have hPunct (p : outerCollarAnnulus) (j : Fin genusOneModelStage_A3.toThickened.genus) :
      punctureRadius genusOneModelStage_A3.toThickened.genus <
        ‖(2:ℝ) • p.1.1.1-punctureCenter genusOneModelStage_A3.toThickened.genus j‖ := by
    rw [nvV3_punctureRadius_one genusOneModelStage_A3_genus,
      nvV3_punctureCenter_one genusOneModelStage_A3_genus j,sub_zero,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have hn : (1/4:ℝ)≤‖(p.1.1:Euc2)‖ := p.2
    linarith
  refine ⟨fun p _ => by rw [genusOneModelStage_A3_baseMap,nvV3OuterCollar_exact],
    fun p _ j => hPunct p j,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hn : ‖(2:ℝ) • p.1.1.1‖<1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith [hp.2.1]
  let q : StandardHandle := (⟨(2:ℝ) • p.1.1.1,mem_closedBall_zero_iff.mpr hn.le⟩,p.1.2)
  have hq : q ∈ handleInterior ∩ {p : StandardHandle | ∀ j : Fin genusOneModelStage_A3.toThickened.genus,
      punctureRadius genusOneModelStage_A3.toThickened.genus <
        ‖(p.1:Euc2)-punctureCenter genusOneModelStage_A3.toThickened.genus j‖} :=
    ⟨⟨mem_ball_zero_iff.mpr hn,mem_ball_zero_iff.mpr hp.2.2⟩,hPunct p⟩
  rw [nvV3OuterCollar_exact]
  exact genusOneModelStage_A3.puncturedBaseInterior_subset_intSet
    ⟨handleToEuc4 q,⟨q,hq,rfl⟩,rfl⟩

#print axioms v3_height2_model_meridian_nonvacuous
#print axioms v3_height2_model_collar_nonvacuous
end Poincare4DModern.Core
