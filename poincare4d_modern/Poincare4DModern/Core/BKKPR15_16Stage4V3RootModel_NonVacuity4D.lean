import Poincare4DModern.Core.BKKPR15_16Stage4V3GenusOneMeridian4D
import Poincare4DModern.Core.BKKPR15_16Stage4V3NormalizationWitness4D

/-! Unconditional concrete witness of the root stage and its exact V3
product meridian, in the actual A3 genus-one torus chart. The root uses
the real multipunctured-base constructor and the very same chosen disk
normalization, not merely an assumed chart of an arbitrary grope.
This is a local root witness, not a claim of the full OG witness. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter EuclideanGeometry
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

set_option maxHeartbeats 800000 in
theorem exists_genusOne_root_normalized_v3 :
    ∃ (S : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3) (ψ : SmoothEucDiffeo 2),
      S.toThickened.genus = 1 ∧
      (∀ x : Euc2, 1≤‖x‖ → ψ.toEquiv x=x) ∧
      (∀ x : Euc2, ‖x‖≤1/16 → ψ.toEquiv x=x) ∧
      S.baseMap = (fun z => genusOneBaseMapA3 (euc2ProdToEuc4
        (ψ.toEquiv (euc4FstCLM z), euc4SndCLM z))) ∧
      (∀ j, S.torusMap j=id) := by
  let u : Fin 1 → Euc2 := fun _ => 0
  let δ : Fin 1 → ℝ := fun _ => 1 / 16
  have hP (p : StandardHandle) :
      (∀ j : Fin 1, δ j ≤ ‖(p.1 : Euc2) - u j‖) ↔ 1 / 16 ≤ ‖(p.1 : Euc2)‖ := by simp [u, δ]
  have hStrict (p : StandardHandle) :
      (∀ j : Fin 1, δ j < ‖(p.1 : Euc2) - u j‖) ↔ 1 / 16 < ‖(p.1 : Euc2)‖ := by simp [u, δ]
  have hdom : handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ modelBaseDomA3 := by
    rintro _ ⟨p, hp, rfl⟩; exact genusOneBaseDomA3_of_ge p ((hP p).mp hp)
  have hInter :
      (genusOneBaseMapA3 '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖})) ∩
        (id '' modelPuncturedTorus4D) =
      genusOneBaseMapA3 '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1 / 16}) := by
    rw [Set.image_id]; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ht⟩
      exact ⟨_, ⟨p, (genusOneBaseA3_in_torus_iff p ((hP p).mp hp)).mp ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      change ‖(p.1 : Euc2)‖ = 1 / 16 at hp
      exact ⟨⟨_, ⟨p, (hP p).mpr hp.ge, rfl⟩, rfl⟩, (genusOneBaseA3_in_torus_iff p hp.ge).mpr hp⟩
  let S := SmoothModelSurfaceStage4D.ofMultiPuncturedBase (g := 1) (b := genusOneBaseBoundaryA3)
    (by omega) u δ (fun _ => by norm_num [δ]) (fun _ => by norm_num [u, δ])
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    genusOneBaseMapA3 modelBaseDomA3 isOpen_modelBaseDomA3 genusOneBaseA3_smooth.contMDiffOn
    (fun z hz => by simpa [chartAt_self_eq] using genusOneBaseA3_bijective_fderiv z hz)
    hdom (genusOneBaseA3_injOn.mono hdom) (disjoint_empty _) (fun _ => rfl)
    (fun _ => id) (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ => contMDiff_id.contMDiffOn)
    (fun _ z _ => by simpa [chartAt_self_eq, fderiv_id] using Function.bijective_id)
    (fun _ => Set.subset_univ _) (fun _ _ _ _ _ h => h)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => disjoint_empty _)
    (fun _ => genusOneSeamHomeomorphA3)
    (fun _ p => by
      have hnorm := mem_sphere_zero_iff_norm.mp p.2
      have hInv : inversion (0 : Euc2) (1 / 8) ((1 / 16 : ℝ) • (p.1.1 : Euc2)) =
          (1 / 4 : ℝ) • (p.1.1 : Euc2) := by
        rw [inversion, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hnorm]
        simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul]; norm_num
      have hS (a : BoundaryS1) : genusOneSeamHomeomorphA3 a = genusOneSeamA3 a := rfl
      rw [hS]
      change genusOneBaseMapA3 (euc2ProdToEuc4 (0 + (1 / 16 : ℝ) • p.1.1.1, p.1.2.1)) =
        torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1
      rw [zero_add]
      let z := euc2ProdToEuc4 ((1 / 16 : ℝ) • p.1.1.1, p.1.2.1)
      change torusChordMap (euc2ProdToEuc4
        (inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
      dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hInv]
      simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul])
    (fun _ => by simpa only [u, δ, sub_zero] using hInter)
    (fun _ p hp hv => by
      have hSet : {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖} =
          {p : StandardHandle | 1 / 16 < ‖(p.1 : Euc2)‖} := Set.ext hStrict
      rw [hSet]
      simpa only [u, δ, sub_zero, Set.image_id] using
        genusOne_seam_open_A3 p (by simpa only [u, δ, sub_zero] using hp) hv)
  have hNorm := SmoothModelSurfaceStage4D.ofMultiPuncturedBase_exists_normalization_v3 (g := 1) (b := genusOneBaseBoundaryA3)
    (by omega) u δ (fun _ => by norm_num [δ]) (fun _ => by norm_num [u, δ])
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    genusOneBaseMapA3 modelBaseDomA3 isOpen_modelBaseDomA3 genusOneBaseA3_smooth.contMDiffOn
    (fun z hz => by simpa [chartAt_self_eq] using genusOneBaseA3_bijective_fderiv z hz)
    hdom (genusOneBaseA3_injOn.mono hdom) (disjoint_empty _) (fun _ => rfl)
    (fun _ => id) (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ => contMDiff_id.contMDiffOn)
    (fun _ z _ => by simpa [chartAt_self_eq, fderiv_id] using Function.bijective_id)
    (fun _ => Set.subset_univ _) (fun _ _ _ _ _ h => h)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => disjoint_empty _)
    (fun _ => genusOneSeamHomeomorphA3)
    (fun _ p => by
      have hnorm := mem_sphere_zero_iff_norm.mp p.2
      have hInv : inversion (0 : Euc2) (1 / 8) ((1 / 16 : ℝ) • (p.1.1 : Euc2)) =
          (1 / 4 : ℝ) • (p.1.1 : Euc2) := by
        rw [inversion, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hnorm]
        simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul]; norm_num
      have hS (a : BoundaryS1) : genusOneSeamHomeomorphA3 a = genusOneSeamA3 a := rfl
      rw [hS]
      change genusOneBaseMapA3 (euc2ProdToEuc4 (0 + (1 / 16 : ℝ) • p.1.1.1, p.1.2.1)) =
        torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1
      rw [zero_add]
      let z := euc2ProdToEuc4 ((1 / 16 : ℝ) • p.1.1.1, p.1.2.1)
      change torusChordMap (euc2ProdToEuc4
        (inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
      dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hInv]
      simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul])
    (fun _ => by simpa only [u, δ, sub_zero] using hInter)
    (fun _ p hp hv => by
      have hSet : {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖} =
          {p : StandardHandle | 1 / 16 < ‖(p.1 : Euc2)‖} := Set.ext hStrict
      rw [hSet]
      simpa only [u, δ, sub_zero, Set.image_id] using
        genusOne_seam_open_A3 p (by simpa only [u, δ, sub_zero] using hp) hv)
  obtain ⟨ψ,houter,hψmap,hψbase⟩ := hNorm
  obtain ⟨hg,_,_,_⟩ := S.property
  have hhole (x : Euc2) (hx : ‖x‖≤1/16) : ψ.toEquiv x=x := by
    let w : Euc2 := (16:ℝ) • x
    have hw : ‖w‖≤1 := by
      change ‖(16:ℝ) • x‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      linarith
    have hpc : punctureCenter 1 (0:Fin 1)=0 := by
      ext i; fin_cases i
      · change -(1/8:ℝ)+(2*((0:Fin 1).1:ℝ)+1)/(8*(1:ℕ))=0
        norm_num
      · rfl
    have hpr : punctureRadius 1=(1/16:ℝ) := by norm_num [punctureRadius]
    have hm := hψmap (0:Fin 1) w hw
    rw [hpc,hpr] at hm
    change ψ.toEquiv (0 + (1/16:ℝ) • w) = 0 + (1/16:ℝ) • w at hm
    rw [zero_add] at hm
    have hEq : (1/16:ℝ) • w=x := by
      dsimp only [w]
      rw [smul_smul,show (1/16:ℝ)*16=1 by norm_num,one_smul]
    rwa [hEq] at hm
  exact ⟨S.val,ψ,hg,houter,hhole,hψbase,fun _ => rfl⟩

/-- The explicit nonempty genus-one root with a smooth full-frame dual,
exact normalized product patch, entire protected-collar clearance, and
positive-positive meridian support. -/
theorem v3_genusOne_root_meridian_nonvacuous :
    ∃ (S : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3)
      (D : CInfFramedSphere Euc4 ∅) (c : Euc2) (ρ : ℝ) (patch : C(ClosedD2,SphereS2)),
      S.toThickened.genus=1 ∧ 0<ρ ∧ ‖c‖+ρ<1 ∧
      (∀ j : Fin S.toThickened.genus, punctureRadius S.toThickened.genus + ρ <
        ‖c-punctureCenter S.toThickened.genus j‖) ∧
      IsEmbedding patch ∧ patch ⟨0,mem_closedBall_self zero_le_one⟩=v3MeridianPole ∧
      (∀ w v, Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w,v)) ∘ sphereLocalFramedMap4D D w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      (∀ u v : ClosedD2, D.framing (patch u,v) =
        S.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1))) ∧
      Disjoint (D.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range patch}) S.toThickened.thickening ∧
      Disjoint (range D.framing) (range nvV3OuterCollar.collarMap) ∧
      (∀ z ∈ range D.framing, (0:ℝ)<z 0 ∧ (0:ℝ)<z 2) := by
  obtain ⟨S,ψ,hg,houter,hhole,hbase,htor⟩ := exists_genusOne_root_normalized_v3
  obtain ⟨D,c,ρ,patch,hdata⟩ := exists_genusOne_root_meridian_v3 S hg ψ houter hhole hbase htor
  exact ⟨S,D,c,ρ,patch,hg,hdata⟩

#print axioms exists_genusOne_root_normalized_v3
#print axioms v3_genusOne_root_meridian_nonvacuous
end Poincare4DModern.Core
