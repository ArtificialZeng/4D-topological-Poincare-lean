import B7AnnularRoofComparison
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.AddCircle.Real

/-! Path connectedness of the actual annulus and the three restricted cover pieces. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology Function
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof
open B7AnnularAccess (positiveExterior_pathConnected_of_port)
open B7RoofCover (seam seam_delta_pos patchStageCoordinates patchStageCoordinates_eq)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin

/-- The phase, unit normal direction, and actual surviving radial interval parametrize
the whole literal annulus. -/
theorem annulus_pathConnected (a : PortIndex Q 0) : IsPathConnected (annulus h41 G pin a) := by
  let δ := (seam Q a).val.delta
  have hδ : 0 < δ := seam_delta_pos (coverInput G pin) a
  let A := ↥(Ioc ((1 / 2 : ℝ) * δ) δ)
  let X := loopCircle × (sphere (0 : ℂ) 1 × A)
  let z (p : X) : ℂ := p.2.2.val • p.2.1.val
  have hn (p : X) : ‖z p‖ = p.2.2.val := by
    have hp : 0 ≤ p.2.2.val := (by positivity : 0 ≤ (1 / 2 : ℝ) * δ).trans p.2.2.property.1.le
    simp only [z, norm_smul, Real.norm_of_nonneg hp, mem_sphere_zero_iff_norm.mp p.2.1.property, mul_one]
  let w (p : X) : B7Parent.NormalDisk ((D).R a) := ⟨z p,mem_closedBall_zero_iff.mpr
    ((hn p).le.trans (p.2.2.property.2.trans ((D).delta_lt a).le))⟩
  let f (p : X) : Stage Q 3 := (patchStageCoordinates D a (p.1,w p)).val
  have hz : Continuous z := (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hf : Continuous f := continuous_subtype_val.comp ((patchStageCoordinates D a).continuous.comp
    (continuous_fst.prodMk (hz.subtype_mk _)))
  have hs : Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  have he : range f = annulus h41 G pin a := by
    rw [annulus_coords]
    ext x
    constructor
    · rintro ⟨⟨θ,v,r⟩,rfl⟩
      obtain ⟨t,rfl⟩ := hs θ
      let p : X := ((t : loopCircle),v,r)
      refine ⟨(t,z p),⟨by rw [hn]; exact r.property.1,by rw [hn]; exact r.property.2⟩,?_⟩
      exact (patchStageCoordinates_eq D a t (w p)).symm
    · rintro ⟨⟨t,w⟩,⟨hlo,hhi⟩,rfl⟩
      have hw : 0 < ‖w‖ := lt_of_le_of_lt (by positivity : 0 ≤ (1 / 2 : ℝ) * δ) hlo
      let r : A := ⟨‖w‖,hlo,hhi⟩
      let v : sphere (0 : ℂ) 1 := ⟨‖w‖⁻¹ • w,mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),inv_mul_cancel₀ hw.ne'])⟩
      let p : X := ((t : loopCircle),v,r)
      have hnorm : z p = w := by
        change ‖w‖ • (‖w‖⁻¹ • w) = w
        rw [smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
      refine ⟨p,?_⟩
      change (patchStageCoordinates D a ((t : loopCircle),_)).val = _
      rw [patchStageCoordinates_eq]
      exact congrArg (fun u => B7Parent.zeroRead ((coverInput G pin).collar a) (t,u)) hnorm
  rw [← he]
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  let : PathConnectedSpace ↥(sphere (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hd _ zero_le_one)
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioc _ _).isPathConnected ⟨δ,by dsimp [δ] at hδ ⊢; linarith,le_rfl⟩)
  let : PathConnectedSpace X := by
    change PathConnectedSpace (loopCircle × (sphere (0 : ℂ) 1 × A))
    infer_instance
  exact isPathConnected_range hf

/-- The principal open is path connected as soon as the step has a port. -/
theorem principal_pathConnected (a : PortIndex Q 0) :
    IsPathConnected (principalOpen h41 G pin) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (positiveExterior_pathConnected_of_port h41 G pin a)
  exact (principalRetraction h41 G pin).isPathConnected_of_pathConnected

theorem child_pathConnected (a : PortIndex Q 0) : IsPathConnected (childOpen h41 G pin a) := by
  have h := B7Exterior.theorem42_child_localNegligible h41 G pin a
  let : PathConnectedSpace (B7WholeExterior.childExterior h41 G pin a) := h.choose_spec.1
  exact (childRetraction h41 G pin a).isPathConnected_of_pathConnected

theorem overlap_pathConnected (a : PortIndex Q 0) :
    IsPathConnected (principalOpen h41 G pin ∩ childOpen h41 G pin a) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (annulus_pathConnected h41 G pin a)
  exact (overlapRetraction h41 G pin a).isPathConnected_of_pathConnected

end Poincare4D.B7RestrictedPort
