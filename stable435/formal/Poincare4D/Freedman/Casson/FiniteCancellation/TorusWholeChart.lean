import Poincare4D.Freedman.Casson.FiniteCancellation.CorrectedTorusCoordinates
import Poincare4D.Freedman.Casson.FiniteCancellation.NormalWholeChart

/-! Put the WHOLE original corrected torus in the SAME ambient cell.
The transverse radius is chosen uniformly after the cell has been fixed.
Every closed normal-disk parameter is retained in the final formula. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonTorusCell
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CassonNormalProduct CassonNormalCell CassonDiskExtension
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorFiniteSpanningDisk
open GeneratorCompressionSphere GeneratorOutsideSurface Round7PageChartFromCoordinates Round7FiniteOuterDiskRead

/-- Inverse radial coordinates, used only in the actual whole chart image. -/
def normalBoxInverse (τ : ℝ) (x : E3) : E3 :=
  CocoreBall.linearCoordinates
    ((OpenPartialHomeomorph.univBall (0:ℝ) τ).symm (CocoreBall.linearCoordinates.symm x).1,
      (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm
        (CocoreBall.linearCoordinates.symm x).2)

theorem normalBoxInverse_map (τ : ℝ) (x : E3) :
    normalBoxInverse τ (normalBoxMap τ x)=x := by
  unfold normalBoxInverse normalBoxMap
  rw [Homeomorph.symm_apply_apply]
  rw [(OpenPartialHomeomorph.univBall (0:ℝ) τ).left_inv (by simp),
    (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).left_inv (by simp)]
  exact CocoreBall.linearCoordinates.apply_symm_apply x

def torusRawCoordinates (z : OuterCircle) (c : Plane) : E3 :=
  CocoreBall.linearCoordinates (c.im, ((1-c.re/4)/3:ℝ) • (z:Plane))

def torusCellCoordinates (τ R : ℝ) (z : OuterCircle) (c : Plane) : E3 :=
  R⁻¹ • normalBoxInverse τ (torusRawCoordinates z c)

private theorem continuous_torusRawCoordinates :
    Continuous (fun p : OuterCircle × Plane=>torusRawCoordinates p.1 p.2) := by
  apply CocoreBall.linearCoordinates.continuous.comp
  apply Continuous.prodMk
  · exact Complex.continuous_im.comp continuous_snd
  · change Continuous (fun p : OuterCircle × Plane=>((1-p.2.re/4)/3:ℝ) • (p.1:Plane))
    fun_prop

/-- Compactness of the entire longitude circle gives ONE open transverse
neighborhood contained in the already chosen cell, with an exact inverse
formula. No containment for the full torus is assumed. -/
theorem exists_torus_cell_neighborhood (τ R : ℝ) (hR : 0<R)
    (hbound : ∀d : HandleDisk, ‖R⁻¹ • oldDiskCoordinates d‖<1) :
    ∃V : Set Plane, IsOpen V ∧ (0:Plane)∈V ∧
      ∀z : OuterCircle, ∀c∈V,
        ‖torusCellCoordinates τ R z c‖<1 ∧
        normalBoxMap τ (R • torusCellCoordinates τ R z c)=torusRawCoordinates z c := by
  let F : E3→E3:=normalBoxMap τ ∘ (Homeomorph.smulOfNeZero R hR.ne')
  have hF : IsOpenEmbedding F := (isOpenEmbedding_normalBoxMap τ).comp
    (Homeomorph.smulOfNeZero R hR.ne').isOpenEmbedding
  let O : Set E3:=F '' ball (0:E3) 1
  have hO : IsOpen O:=hF.isOpenMap _ isOpen_ball
  let U : Set (OuterCircle×Plane):=(fun p=>torusRawCoordinates p.1 p.2) ⁻¹' O
  have hU : IsOpen U:=hO.preimage continuous_torusRawCoordinates
  have hzero : (univ:Set OuterCircle) ×ˢ ({0}:Set Plane) ⊆ U := by
    rintro ⟨z,c⟩ ⟨_,hc⟩
    have hc0 : c=0:=mem_singleton_iff.mp hc
    subst c
    let d : HandleDisk:=⟨(1/3:ℝ) • (z:Plane),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/3),
        mem_sphere_zero_iff_norm.mp z.property]
      norm_num⟩
    refine ⟨R⁻¹ • oldDiskCoordinates d,mem_ball_zero_iff.mpr (hbound d),?_⟩
    change normalBoxMap τ (R • (R⁻¹ • oldDiskCoordinates d))=torusRawCoordinates z 0
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul,normalBoxMap_old]
    simp only [torusRawCoordinates,Complex.zero_im,Complex.zero_re,zero_div,sub_zero]
    rfl
  obtain ⟨u,V,_hu,hV,huniv,h0,hprod⟩:=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hzero
  refine ⟨V,hV,h0 (mem_singleton 0),?_⟩
  intro z c hc
  have hp : (z,c)∈U:=hprod ⟨huniv (mem_univ z),hc⟩
  obtain ⟨x,hx,he⟩:=hp
  have hcoord : torusCellCoordinates τ R z c=x := by
    change R⁻¹ • normalBoxInverse τ (torusRawCoordinates z c)=x
    change normalBoxMap τ (R • x)=torusRawCoordinates z c at he
    rw [←he,normalBoxInverse_map,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  refine ⟨?_,?_⟩
  · rw [hcoord]
    exact mem_ball_zero_iff.mp hx
  · rw [hcoord]
    exact he

/-- The full original corrected marking, including its entire closed
normal disk, is transported by an ACTUAL same-sphere homeomorphism to
explicit longitude-independent normal coordinates in the lower hemisphere. -/
theorem exists_actual_whole_torus_in_cell (sign : Fin 1→Bool) :
    ∃τ R : ℝ, 0<τ ∧ 0<R ∧
      ∃C : C(closedBall (0:Plane) normalRadius,Plane),
        Function.Injective C ∧ C ⟨0,by norm_num [normalRadius]⟩=0 ∧
        ∃hbound : ∀p : FiniteKinkPorts.OuterTorus 1,
          ‖torusCellCoordinates τ R (FiniteSingleCancellation.outerCoordinates p).1 (C p.2)‖<1,
        ∃G : S3≃ₜS3, ∀p : FiniteKinkPorts.OuterTorus 1,
          G (finiteOuter sign (FiniteSingleCancellation.outerCoordinates
            (FiniteCorrectedOuterMark.markingTwist sign p)))=
            lowerHemisphere 2
              ⟨torusCellCoordinates τ R (FiniteSingleCancellation.outerCoordinates p).1 (C p.2),
                mem_closedBall_zero_iff.mpr (hbound p).le⟩ := by
  obtain ⟨N,hN,hzero,hmark⟩:=exists_corrected_torus_normal_coordinates sign
  obtain ⟨τ,hτ,hsub,R,hR,hb,H,hcell,_hdisk⟩:=
    exists_straightening_of_normal_neighborhood (radius_pos sign) N hN
      (finiteSpanningDisk sign) hzero
  obtain ⟨V,hV,h0,hVcell⟩:=exists_torus_cell_neighborhood τ R hR hb
  obtain ⟨k,_hk,_hk1,C,hCi,hC0,hCV,L,A,hL,hA⟩:=hmark V hV h0
  have hbtorus (p : FiniteKinkPorts.OuterTorus 1) :
      ‖torusCellCoordinates τ R (FiniteSingleCancellation.outerCoordinates p).1 (C p.2)‖<1:=
    (hVcell _ _ (hCV p.2)).1
  refine ⟨τ,R,hτ,hR,C,hCi,hC0,hbtorus,A.trans H,?_⟩
  intro p
  change H (A (finiteOuter sign (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist sign p))))=_
  rw [hA]
  let x : Disk 3:=⟨torusCellCoordinates τ R (FiniteSingleCancellation.outerCoordinates p).1 (C p.2),
    mem_closedBall_zero_iff.mpr (hbtorus p).le⟩
  have he : L p=normalBoxEmbedding hτ hsub (R • (x:E3)) := by
    apply Subtype.ext
    rw [hL]
    exact (hVcell _ _ (hCV p.2)).2.symm
  rw [he]
  exact hcell x

end Poincare4D.CassonTorusCell
