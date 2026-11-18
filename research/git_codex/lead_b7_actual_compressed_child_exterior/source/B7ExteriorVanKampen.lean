import B7ExteriorClamp
import B7ExteriorShellEquiv
import B7ExteriorShellConnected
import OpenCoverPi1Replacement
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

/-! Based Van Kampen on the two actual relatively open exterior pieces. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage rootMark physicalBoundary)
open Row4Design SmoothStageLead SeamCompression B7BBranch

namespace RetractionTrack
variable {X : Type} [TopologicalSpace X] {A E : Set X} (H : RetractionTrack A E)

def retraction : C(A,E) :=
  ⟨fun x => ⟨(H.track (1,x)).val,H.finish x⟩,
    (continuous_subtype_val.comp (H.track.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

def equiv : E ≃ₕ A := by
  let i := ContinuousMap.inclusion H.included
  let r := H.retraction
  refine ⟨i,r,?_,?_⟩
  · have he : r.comp i = ContinuousMap.id E := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun y : A => y.val) (H.fixed (i x) x.property 1)
    rw [he]
  · let Y : (ContinuousMap.id A).Homotopy (i.comp r) := {
      toContinuousMap := H.track
      map_zero_left := H.start
      map_one_left := fun _ => rfl }
    exact ⟨Y.symm⟩

include H in
theorem isPathConnected_of_pathConnected [PathConnectedSpace E] : IsPathConnected A := by
  let i := ContinuousMap.inclusion H.included
  let r := H.retraction
  let : PathConnectedSpace A := by
    let e : E := Classical.choice inferInstance
    refine ⟨⟨i e⟩, ?_⟩
    intro x y
    let p (z : A) : Path z (i (r z)) := {
      toContinuousMap := H.track.comp ⟨fun t => (t,z),continuous_id.prodMk continuous_const⟩
      source' := H.start z
      target' := rfl }
    exact ⟨((p x).trans ((PathConnectedSpace.somePath (r x) (r y)).map i.continuous)).trans (p y).symm⟩
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end RetractionTrack

/-- The canonical identification of a set with the same subset in a larger ambient set. -/
def relativeHomeo {X : Type} [TopologicalSpace X] {A E : Set X} (h : E ⊆ A) :
    E ≃ₜ (Subtype.val ⁻¹' E : Set A) where
  toFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem equiv_pi1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e x (e x) rfl
  have he : FundamentalGroup.mapOfEq e.toFun (show e x = e x from rfl) = FundamentalGroup.map e.toFun x := by
    apply MonoidHom.ext
    intro p
    exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map e.toFun x (e x) rfl p)
  rwa [he] at h

/-- Functoriality at the literal image basepoint. -/
theorem pi1_map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext p
  exact Path.Homotopic.Quotient.map_comp

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)}
variable {h lam : ℝ}
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
variable (D : Set ↥(Stage (B7A.tree Q (seamPort s)) m)) (hmeet : D ∩ physicalBoundary (B7A.tree Q (seamPort s)) m = range (rootMark (B7A.tree Q (seamPort s)) m))

include hmeet in
/-- The actual inclusion of the compressed old exterior into the enlarged exterior. -/
theorem imageExterior_pi1 [PathConnectedSpace (imageExterior C hh hhε hp hl hs D)] :
    PathConnectedSpace (exterior C hh hhε hp hl hs D) ∧
    ∀ x : imageExterior C hh hhε hp hl hs D, Function.Bijective
      (FundamentalGroup.map (ContinuousMap.inclusion (imageExterior_subset C hh hhε hp hl hs D)) x) := by
  let E := imageExterior C hh hhε hp hl hs D
  let A := exterior C hh hhε hp hl hs D
  let L := cutExterior C hh hhε hp hl hs D
  let S := shell C h lam
  let P := positiveShell C h lam
  have hL : L ⊆ A := fun _ hval => hval.1
  have hS : S ⊆ A := shell_subset_exterior C hh hhε hp hl hs D
  have hPL : P = L ∩ S := (cutExterior_inter_shell C hh hhε hp hl hs D).symm
  have hP : P ⊆ A := hPL ▸ inter_subset_right.trans hS
  have hpathL : IsPathConnected L := (cutRetraction C hh hhε hp hl hs D hmeet).isPathConnected_of_pathConnected
  have hpathS : IsPathConnected S := shell_pathConnected C hh hhε hp hl
  have hpathP : IsPathConnected P := positiveShell_pathConnected C hh hhε hp hl
  have hUnion : L ∪ S = A := by
    apply Subset.antisymm (union_subset hL hS)
    intro x hx
    change x ∈ exterior C hh hhε hp hl hs D at hx
    rw [exterior_eq_union C hh hhε hp hl hs D] at hx
    exact hx.elim (fun hx => Or.inl (imageExterior_subset_cut C hh hhε hp hl hs D hmeet hx)) Or.inr
  have hA : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp
    (hUnion ▸ hpathL.union hpathS (hPL ▸ hpathP.nonempty))
  let U0 : Set A := Subtype.val ⁻¹' L
  let U1 : Set A := Subtype.val ⁻¹' S
  have hU : IsOpen U0 ∧ IsOpen U1 ∧ U0 ∪ U1 = univ := exterior_open_cover C hh hhε hp hl hs D hmeet
  have hUP : (Subtype.val ⁻¹' P : Set A) = U0 ∩ U1 := hPL ▸ rfl
  let : PathConnectedSpace U0 := isPathConnected_iff_pathConnectedSpace.mp (hpathL.preimage_coe hL)
  let : PathConnectedSpace U1 := isPathConnected_iff_pathConnectedSpace.mp (hpathS.preimage_coe hS)
  let : PathConnectedSpace (↑(U0 ∩ U1)) := isPathConnected_iff_pathConnectedSpace.mp (hUP ▸ hpathP.preimage_coe hP)
  obtain ⟨p,hp'⟩ := hpathP.nonempty
  let y : ↑(U0 ∩ U1) := ⟨⟨p,hP hp'⟩,hUP ▸ hp'⟩
  let eP := (relativeHomeo hP).trans (Homeomorph.setCongr hUP)
  let eS := relativeHomeo hS
  let e := (eP.symm.toHomotopyEquiv.trans (shellHomotopyEquiv C hh hhε hp hl)).trans eS.toHomotopyEquiv
  have he : e.toFun = interToRight U0 U1 := rfl
  have hinter : Function.Bijective (FundamentalGroup.map (interToRight U0 U1) y) := he ▸ equiv_pi1 e y
  let eL := (cutRetraction C hh hhε hp hl hs D hmeet).equiv.trans (relativeHomeo hL).toHomotopyEquiv
  refine ⟨hA,fun x => ?_⟩
  have hcomp : (subsetToAmbient U0).comp eL.toFun =
      ContinuousMap.inclusion (imageExterior_subset C hh hhε hp hl hs D) := rfl
  rw [← hcomp, pi1_map_comp]
  exact (OpenCoverPi1Replacement.openCover_left_bijective U0 U1 hU.1 hU.2.1 hU.2.2 y hinter (eL x)).comp
    (equiv_pi1 eL x)

end Poincare4D.B7Exterior
