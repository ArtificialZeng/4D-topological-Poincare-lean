import VanKampenKernel
import NormalCrossingMeridians
import GeometricDualMeridian
import ConnectedComplementFromCharts

/-! The embedded-disk base case of complement π1-negligibility. The input
is an ACTUAL global tubular neighborhood and geometric dual sphere, not a
π1 isomorphism or a nullhomotopy field. This is not the general immersed
surface theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.ComplementMeridians
open Set Metric Topology ContinuousMap
open CoreReembedding
open NormalCrossingMeridians
open DifferentialGeometry.Topology
namespace TubularDisk
abbrev Base := closedBall (0 : ℂ) 1
def baseCenter : Base := ⟨0,by simp⟩

variable {M : Type*} [TopologicalSpace M]
variable (S V : Set M) (E : V ≃ₜ Base × ball (0 : ℂ) 1)
variable (hzero : ∀ p : V, (p : M) ∈ S ↔ (E p).2.val = 0)
include E hzero

/-- The full overlap coordinate equivalence is derived from the literal
zero-section equation for the surface in its actual tube. -/
def overlapCoordinates : (↑(Sᶜ ∩ V)) ≃ₜ Base × PuncturedDisk 1 where
  toFun p := ((E ⟨p.val,p.property.2⟩).1,
    ⟨(E ⟨p.val,p.property.2⟩).2,fun he => p.property.1 ((hzero _).mpr he)⟩)
  invFun p := ⟨(E.symm (p.1,p.2.val)).val,by
    constructor
    · intro hS
      have hh := (hzero (E.symm (p.1,p.2.val))).mp hS
      simpa using p.2.property (by simpa using hh)
    · exact (E.symm (p.1,p.2.val)).property⟩
  left_inv p := by
    apply Subtype.ext
    change (E.symm (E ⟨p.val,p.property.2⟩)).val = p.val
    exact congrArg Subtype.val (E.symm_apply_apply ⟨p.val,p.property.2⟩)
  right_inv p := by
    apply Prod.ext
    · change (E (E.symm (p.1,p.2.val))).1 = p.1
      exact congrArg Prod.fst (E.apply_symm_apply (p.1,p.2.val))
    · apply Subtype.ext
      change (E (E.symm (p.1,p.2.val))).2 = p.2.val
      exact congrArg Prod.snd (E.apply_symm_apply (p.1,p.2.val))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A literal normal circle transported through the SAME whole tube. -/
def overlapMeridian (a : Radius 1) : C(loopCircle, (↑(Sᶜ ∩ V))) :=
  ((overlapCoordinates S V E hzero).symm : C(_, _)).comp
    ((ContinuousMap.const _ baseCenter).prodMk (meridian a))

/-- Density is a CONSEQUENCE of the actual zero-section equation. -/
theorem dense_complement (hSV : S ⊆ V) : Dense (Sᶜ : Set M) := by
  have hn : Dense {p : ball (0 : ℂ) 1 | (p : ℂ) ≠ 0} := by
    exact (dense_compl_singleton (0 : ℂ)).preimage isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap
  have hp : Dense {p : Base × ball (0 : ℂ) 1 | (p.2 : ℂ) ≠ 0} := by
    convert dense_univ.prod hn using 1
    ext p
    simp
  have hd : Dense {p : V | (p : M) ∈ Sᶜ} := by
    convert hp.preimage E.isOpenMap using 1
    ext p
    simp only [mem_ofPred_eq,mem_preimage,mem_compl_iff,not_iff_not]
    exact hzero p
  intro x
  by_cases hx : x ∈ S
  · have hc : (⟨x,hSV hx⟩ : V) ∈ closure {p : V | (p : M) ∈ Sᶜ} := hd _
    have hv := mem_closure_image (continuous_subtype_val : Continuous (Subtype.val : V → M)).continuousAt hc
    exact closure_mono (by rintro _ ⟨p,hp,rfl⟩; exact hp) hv
  · exact subset_closure hx

theorem pathConnected_overlap : IsPathConnected (Sᶜ ∩ V) := by
  let := (convex_closedBall (0 : ℂ) 1).contractibleSpace (by exact ⟨0,by simp⟩)
  let := (convex_Ioo (0 : ℝ) 1).contractibleSpace (by exact ⟨(1/2 : ℝ),by norm_num⟩)
  let : PathConnectedSpace (PuncturedDisk 1) := (coordinates 1).symm.pathConnectedSpace
  let : PathConnectedSpace (↑(Sᶜ ∩ V)) := (overlapCoordinates S V E hzero).symm.pathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem pathConnected_complement [ConnectedSpace M] [LocallyPathConnectedSpace M]
    (hS : IsClosed S) (hV : IsOpen V) (hSV : S ⊆ V) : IsPathConnected (Sᶜ : Set M) := by
  apply ConnectedComplementFromCharts.pathConnected_dense_open hS.isOpen_compl
    (dense_complement S V E hzero hSV)
  intro x
  by_cases hx : x ∈ S
  · exact ⟨V,hV,hSV hx,pathConnected_overlap S V E hzero⟩
  · obtain ⟨W,⟨hW,hxW,hPC⟩,hWU⟩ :=
      (isOpen_isPathConnected_basis x).mem_iff.mp (hS.isOpen_compl.mem_nhds hx)
    refine ⟨W,hW,hxW,?_⟩
    change W ⊆ Sᶜ at hWU
    rw [inter_eq_right.mpr hWU]
    exact hPC

/-- A normal disk on the global geometric dual, with its exact original
parameters, kills the entire overlap group. -/
theorem overlap_killed_by_dual (a : Radius 1)
    (f : C(GeometricDualMeridian.Sphere,M))
    (σ : C(GeometricDualMeridian.Disk a.val,GeometricDualMeridian.Sphere))
    (hσ : Function.Injective σ)
    (hdual : ∀ x, f x ∈ S ↔ x = σ (GeometricDualMeridian.diskCenter a.property.1))
    (hpatch : ∀ w : GeometricDualMeridian.Disk a.val,
      f (σ w) = ((E.symm (baseCenter,⟨w.val,by
        exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.property).trans_lt a.property.2)⟩)) : M))
    (g : FundamentalGroup (↑(Sᶜ ∩ V)) (overlapMeridian S V E hzero a 0)) :
    FundamentalGroup.mapOfEq
      (DifferentialGeometry.Topology.VanKampen.interToLeft Sᶜ V) rfl g = 1 := by
  let e := overlapCoordinates S V E hzero
  let q := (ContinuousMap.const loopCircle baseCenter).prodMk (meridian a)
  let c := overlapMeridian S V E hzero a
  let := (convex_closedBall (0 : ℂ) 1).contractibleSpace (by exact ⟨0,by simp⟩)
  have heb : Function.Bijective (FundamentalGroup.map
      (e.symm : C(Base × PuncturedDisk 1, (↑(Sᶜ ∩ V)))) (baseCenter,meridian a 0)) := by
    have hb := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
      e.symm.toHomotopyEquiv (baseCenter,meridian a 0) (c 0) rfl
    have heq : FundamentalGroup.mapOfEq (e.symm : C(Base × PuncturedDisk 1,(↑(Sᶜ ∩ V))))
        (rfl : e.symm (baseCenter,meridian a 0) = e.symm (baseCenter,meridian a 0)) =
        FundamentalGroup.map (e.symm : C(Base × PuncturedDisk 1,(↑(Sᶜ ∩ V))))
          (baseCenter,meridian a 0) := by
      ext u
      rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    change Function.Bijective (FundamentalGroup.mapOfEq
      (e.symm : C(Base × PuncturedDisk 1,(↑(Sᶜ ∩ V)))) rfl) at hb
    rw [heq] at hb
    exact hb
  obtain ⟨g₀,rfl⟩ := heb.surjective g
  obtain ⟨n,rfl⟩ := product_right_generated baseCenter a g₀
  rw [map_zpow,map_zpow]
  have hc : FundamentalGroup.map (e.symm : C(Base × PuncturedDisk 1,(↑(Sᶜ ∩ V)))) (baseCenter,meridian a 0)
      (FundamentalGroup.map q 0 circleGenerator) = FundamentalGroup.map c 0 circleGenerator := by
    rfl
  rw [hc]
  suffices hk : FundamentalGroup.mapOfEq
      (DifferentialGeometry.Topology.VanKampen.interToLeft Sᶜ V) rfl
      (FundamentalGroup.map c 0 circleGenerator) = 1 by
    rw [hk]
    exact one_zpow n
  let γ := GeometricDualMeridian.normalMeridian a.property.1 S f σ hσ hdual
  have he : (DifferentialGeometry.Topology.VanKampen.interToLeft Sᶜ V).comp c = γ := by
    ext θ
    exact (hpatch (GeometricDualMeridian.boundaryPoint a.property.1 θ)).symm
  have hk := fundamentalGroup_map_eq_one_of_nullhomotopic γ
    (GeometricDualMeridian.normalMeridian_free_nullhomotopic a.property.1 S f σ hσ hdual)
    0 circleGenerator
  rw [← he] at hk
  convert hk using 1
  · rfl
  · apply CategoryTheory.End.ext
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl

/-- ACTUAL embedded proper disk base case: a geometric dual plus the
whole tubular coordinates forces complement inclusion to induce an
isomorphism. No surjectivity, kernel description, or nullhomotopy is
assumed. The general immersed normal-crossing case remains separate. -/
theorem inclusion_bijective [ConnectedSpace M] [LocallyPathConnectedSpace M]
    (hS : IsClosed S) (hV : IsOpen V) (hSV : S ⊆ V) (a : Radius 1)
    (f : C(GeometricDualMeridian.Sphere,M))
    (σ : C(GeometricDualMeridian.Disk a.val,GeometricDualMeridian.Sphere))
    (hσ : Function.Injective σ)
    (hdual : ∀ x, f x ∈ S ↔ x = σ (GeometricDualMeridian.diskCenter a.property.1))
    (hpatch : ∀ w : GeometricDualMeridian.Disk a.val,
      f (σ w) = ((E.symm (baseCenter,⟨w.val,by
        exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.property).trans_lt a.property.2)⟩)) : M)) :
    Function.Bijective (DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbient Sᶜ
      ((overlapMeridian S V E hzero a 0 : ↑(Sᶜ ∩ V)) : M)
      (overlapMeridian S V E hzero a 0).property.1) := by
  let := (convex_closedBall (0 : ℂ) 1).contractibleSpace (by exact ⟨0,by simp⟩)
  let := (convex_ball (0 : ℂ) 1).contractibleSpace (by exact ⟨0,by simp⟩)
  let : ContractibleSpace V := E.contractibleSpace
  let : PathConnectedSpace (Sᶜ : Set M) :=
    isPathConnected_iff_pathConnectedSpace.mp (pathConnected_complement S V E hzero hS hV hSV)
  let : PathConnectedSpace (↑(Sᶜ ∩ V)) :=
    isPathConnected_iff_pathConnectedSpace.mp (pathConnected_overlap S V E hzero)
  let c := overlapMeridian S V E hzero a
  have hcover : Sᶜ ∪ V = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ S
    · exact Or.inr (hSV hx)
    · exact Or.inl hx
  apply pushout_bijective_of_subsingleton_right _ _ _ _
    (DifferentialGeometry.Topology.VanKampen.fundamentalGroup_isPushout Sᶜ V
      hS.isOpen_compl hV hcover (c 0) (c 0).property)
  intro g
  exact overlap_killed_by_dual S V E hzero a f σ hσ hdual hpatch g

end TubularDisk
end Poincare4D.ComplementMeridians
