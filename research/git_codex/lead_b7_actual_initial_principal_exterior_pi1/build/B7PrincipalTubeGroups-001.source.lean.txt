import B7PrincipalTubes
import B7SharedConjugacy
import B7PortPathTransport

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof (radii coverInput annularAnchor)
open B7RoofCover (seam seam_delta_pos)
open B7AnnularAccess (anchorFace)
open B7Shared (loopClass pull phaseTurn)
open DifferentialGeometry.Topology (loopCircle)

section Product
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def firstMap : C(X × Y,X) := ⟨Prod.fst,continuous_fst⟩

def fiberIn (x : X) : C(Y,X × Y) :=
  ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

def sectionAt (y : Y) : C(X,X × Y) :=
  ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩

theorem firstMap_surjective_pi1 (x : X) (y : Y) :
    Function.Surjective (FundamentalGroup.map (firstMap (Y := Y)) (x,y)) := by
  intro h
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath h)
  have e : loopClass p = h := congrArg FundamentalGroup.fromPath hp
  rw [← e]
  refine ⟨loopClass (p.map (sectionAt y).continuous),?_⟩
  change loopClass ((p.map (sectionAt y).continuous).map continuous_fst) = loopClass p
  congr 1

theorem firstMap_injective_pi1 [SimplyConnectedSpace Y] (x : X) (y : Y) :
    Function.Injective (FundamentalGroup.map (firstMap (Y := Y)) (x,y)) := by
  intro u v huv
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u)
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath v)
  have eq₀ : loopClass p = u := congrArg FundamentalGroup.fromPath hp
  have eq₁ : loopClass q = v := congrArg FundamentalGroup.fromPath hq
  rw [← eq₀, ← eq₁] at huv ⊢
  change loopClass (p.map continuous_fst) = loopClass (q.map continuous_fst) at huv
  have h : (p.map continuous_fst).Homotopic (q.map continuous_fst) :=
    Quotient.exact (congrArg FundamentalGroup.toPath huv)
  have j : (p.map continuous_snd).Homotopic (q.map continuous_snd) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have e₁ : (p.map continuous_fst).prod (p.map continuous_snd) = p := Path.ext (funext fun _ => rfl)
  have e₂ : (q.map continuous_fst).prod (q.map continuous_snd) = q := Path.ext (funext fun _ => rfl)
  rw [← e₁, ← e₂]
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  exact congrArg FundamentalGroup.fromPath (Quotient.sound ⟨Path.Homotopic.prodHomotopy h j⟩)
end Product

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (a : PortIndex Q 0)
local notation "δ" => (seam Q a).val.delta
local notation "r₀" => ((3 / 4 : ℝ) * δ)

include pin in
theorem annulusRadius_bounds :
    δ / 2 < r₀ ∧ r₀ < δ := by
  have h := seam_delta_pos (coverInput G pin) a
  constructor <;> linarith

def annularNormal : PortAnnulus a :=
  ⟨((r₀ : ℝ) : ℂ), by
    obtain ⟨h,j⟩ := annulusRadius_bounds G pin a
    have hd := seam_delta_pos (coverInput G pin) a
    change δ / 2 < ‖((r₀ : ℝ) : ℂ)‖ ∧ ‖((r₀ : ℝ) : ℂ)‖ < δ
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ⟨h,j⟩⟩

def normalCircleMap : C(Circle, ↥(PortAnnulus a)) := by
  let f : Circle → ℂ := fun w => (r₀ : ℝ) • w.val
  have hc : Continuous f := (continuous_const : Continuous (fun _ : Circle => (r₀ : ℝ))).smul
    (continuous_subtype_val : Continuous (Subtype.val : Circle → ℂ))
  have hmem (w : Circle) : f w ∈ PortAnnulus a := by
    obtain ⟨h,j⟩ := annulusRadius_bounds G pin a
    have hd := seam_delta_pos (coverInput G pin) a
    change δ / 2 < ‖(r₀ : ℝ) • w.val‖ ∧ ‖(r₀ : ℝ) • w.val‖ < δ
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp w.property, mul_one]
    exact ⟨h,j⟩
  exact ⟨fun w => ⟨f w,hmem w⟩,hc.subtype_mk hmem⟩

theorem normalCircleMap_one : normalCircleMap G pin a 1 = annularNormal G pin a := by
  apply Subtype.ext
  change r₀ • (1 : ℂ) = ((r₀ : ℝ) : ℂ)
  simp

private def polarNormal (hd : 0 < δ) : C(↥(Ioo (δ / 2) δ) × Circle, ↥(PortAnnulus a)) := by
  let f : ↥(Ioo (δ / 2) δ) × Circle → ℂ := fun u => u.1.val • u.2.val
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)
  have hm (u : ↥(Ioo (δ / 2) δ) × Circle) : f u ∈ PortAnnulus a := by
    have hr : 0 < u.1.val := lt_trans (by positivity) u.1.property.1
    change δ / 2 < ‖u.1.val • u.2.val‖ ∧ ‖u.1.val • u.2.val‖ < δ
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2.property, mul_one]
    exact u.1.property
  exact ⟨fun u => ⟨f u,hm u⟩,hf.subtype_mk hm⟩

include pin in
theorem annulus_pathConnected : PathConnectedSpace ↥(PortAnnulus a) := by
  letI : PathConnectedSpace ↥(Ioo (δ / 2) δ) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo _ _).isPathConnected ⟨r₀,annulusRadius_bounds G pin a⟩)
  apply Function.Surjective.pathConnectedSpace (f := polarNormal a (seam_delta_pos (coverInput G pin) a))
  · intro z
    have hδ := seam_delta_pos (coverInput G pin) a
    have hz : 0 < ‖z.val‖ := lt_trans (by positivity) z.property.1
    let w : Circle := ⟨‖z.val‖⁻¹ • z.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_cancel₀ hz.ne'])⟩
    refine ⟨(⟨‖z.val‖,z.property⟩,w),Subtype.ext ?_⟩
    change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = z.val
    rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]
  · exact (polarNormal a (seam_delta_pos (coverInput G pin) a)).continuous

include pin in
theorem disk_simplyConnected : SimplyConnectedSpace ↥(PortDisk a) := by
  letI := (convex_ball (0 : ℂ) δ).contractibleSpace
    (nonempty_ball.mpr (seam_delta_pos (coverInput G pin) a))
  infer_instance

include h41 in
theorem tube_pathConnected : PathConnectedSpace ↥(portTube G pin a) := by
  letI := disk_simplyConnected G pin a
  exact (tubeChart h41 G pin a).pathConnectedSpace

include h41 in
theorem exteriorTube_pathConnected : PathConnectedSpace ↥(exteriorTube G pin a) := by
  letI := annulus_pathConnected G pin a
  exact (exteriorTubeChart h41 G pin a).pathConnectedSpace

def intoTube : C(↥(exteriorTube G pin a),↥(portTube G pin a)) :=
  ContinuousMap.inclusion inter_subset_right

def tubePhase : C(↥(portTube G pin a),loopCircle) :=
  ⟨fun x => ((tubeChart h41 G pin a).symm x).1,
    continuous_fst.comp (tubeChart h41 G pin a).symm.continuous⟩

def exteriorPhase : C(↥(exteriorTube G pin a),loopCircle) :=
  ⟨fun x => ((exteriorTubeChart h41 G pin a).symm x).1,
    continuous_fst.comp (exteriorTubeChart h41 G pin a).symm.continuous⟩

theorem tube_phase_agrees : (tubePhase h41 G pin a).comp (intoTube G pin a) =
    exteriorPhase h41 G pin a := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨⟨θ,z⟩,rfl⟩ := (exteriorTubeChart h41 G pin a).surjective x
  have h : intoTube G pin a (exteriorTubeChart h41 G pin a (θ,z)) =
      tubeChart h41 G pin a (θ,⟨z.val,mem_ball_zero_iff.mpr z.property.2⟩) := rfl
  change ((tubeChart h41 G pin a).symm (intoTube G pin a _)).1 =
    ((exteriorTubeChart h41 G pin a).symm (exteriorTubeChart h41 G pin a (θ,z))).1
  rw [h,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

private theorem phase_injective_on_tube (b : ↥(portTube G pin a)) :
    Function.Injective (FundamentalGroup.map (tubePhase h41 G pin a) b) := by
  letI := disk_simplyConnected G pin a
  let f := (tubeChart h41 G pin a).symm.toHomotopyEquiv.toFun
  have h : tubePhase h41 G pin a = firstMap.comp f := rfl
  rw [h,B7Exterior.pi1_map_comp]
  exact (firstMap_injective_pi1 (f b).1 (f b).2).comp
    (B7Exterior.equiv_pi1 (tubeChart h41 G pin a).symm.toHomotopyEquiv b).injective

private theorem phase_surjective_on_annulus (b : ↥(exteriorTube G pin a)) :
    Function.Surjective (FundamentalGroup.map (exteriorPhase h41 G pin a) b) := by
  let f := (exteriorTubeChart h41 G pin a).symm.toHomotopyEquiv.toFun
  have h : exteriorPhase h41 G pin a = firstMap.comp f := rfl
  rw [h,B7Exterior.pi1_map_comp]
  exact (firstMap_surjective_pi1 (f b).1 (f b).2).comp
    (B7Exterior.equiv_pi1 (exteriorTubeChart h41 G pin a).symm.toHomotopyEquiv b).surjective

private theorem tube_phase_pi1 (b : ↥(exteriorTube G pin a)) :
    FundamentalGroup.map (exteriorPhase h41 G pin a) b =
      (FundamentalGroup.mapOfEq (tubePhase h41 G pin a)
        (DFunLike.congr_fun (tube_phase_agrees h41 G pin a) b)).comp
        (FundamentalGroup.map (intoTube G pin a) b) := by
  rw [← B7RestrictedPort.mapOfEq_same (intoTube G pin a) b rfl,
    ← B7RoofCover.fundamentalGroup_mapOfEq_comp]
  generalize tube_phase_agrees h41 G pin a = e
  cases e
  exact (B7RestrictedPort.mapOfEq_same _ _ _).symm

private theorem tube_phase_mapOfEq_inj {b : ↥(portTube G pin a)} {y : loopCircle}
    (he : tubePhase h41 G pin a b = y) :
    Function.Injective (FundamentalGroup.mapOfEq (tubePhase h41 G pin a) he) := by
  subst y
  rw [B7RestrictedPort.mapOfEq_same]
  exact phase_injective_on_tube h41 G pin a b

include h41 in
theorem tube_pi1_surjective (b : ↥(exteriorTube G pin a)) :
    Function.Surjective (FundamentalGroup.map (intoTube G pin a) b) := by
  let e := DFunLike.congr_fun (tube_phase_agrees h41 G pin a) b
  intro y
  obtain ⟨z,hz⟩ := phase_surjective_on_annulus h41 G pin a b
    (FundamentalGroup.mapOfEq (tubePhase h41 G pin a) e y)
  refine ⟨z, tube_phase_mapOfEq_inj h41 G pin a e ?_⟩
  exact (DFunLike.congr_fun (tube_phase_pi1 h41 G pin a b) z).symm.trans hz

theorem tube_pi1_kernel (b : ↥(exteriorTube G pin a))
    (z : FundamentalGroup ↥(exteriorTube G pin a) b) :
    FundamentalGroup.map (intoTube G pin a) b z = 1 ↔
      FundamentalGroup.map (exteriorPhase h41 G pin a) b z = 1 := by
  let e := DFunLike.congr_fun (tube_phase_agrees h41 G pin a) b
  rw [tube_phase_pi1 h41 G pin a b,MonoidHom.comp_apply]
  constructor
  · intro h
    rw [h,map_one]
  · intro h
    apply tube_phase_mapOfEq_inj h41 G pin a e
    rwa [map_one]

def tubeAnchor : ↥(exteriorTube G pin a) :=
  exteriorTubeChart h41 G pin a (0,annularNormal G pin a)

theorem tubeAnchor_original :
    (tubeAnchor h41 G pin a).val = (annularAnchor h41 G pin a).val :=
  exteriorTubeChart_coords h41 G pin a 0 _

def normalMeridian : Path (tubeAnchor h41 G pin a) (tubeAnchor h41 G pin a) :=
  (((phaseTurn (1 : Circle)).map (normalCircleMap G pin a).continuous).cast
    (normalCircleMap_one G pin a).symm (normalCircleMap_one G pin a).symm
    |>.map (fiberIn (0 : loopCircle)).continuous).map (exteriorTubeChart h41 G pin a).continuous

theorem normalMeridian_killed_in_tube :
    FundamentalGroup.map (intoTube G pin a) (tubeAnchor h41 G pin a)
      (loopClass (normalMeridian h41 G pin a)) = 1 := by
  apply (tube_pi1_kernel h41 G pin a _ _).mpr
  change loopClass ((normalMeridian h41 G pin a).map (exteriorPhase h41 G pin a).continuous) = 1
  have he : (normalMeridian h41 G pin a).map (exteriorPhase h41 G pin a).continuous =
      Path.refl (exteriorPhase h41 G pin a (tubeAnchor h41 G pin a)) := by
    apply Path.ext
    funext t
    change ((exteriorTubeChart h41 G pin a).symm (exteriorTubeChart h41 G pin a (0,_))).1 =
      ((exteriorTubeChart h41 G pin a).symm (exteriorTubeChart h41 G pin a (0,_))).1
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rw [he]
  rfl

end Poincare4D.B7InitialPrincipal
