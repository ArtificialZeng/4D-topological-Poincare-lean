import B7OffSeamTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set Topology Function
open scoped ContinuousMap
namespace Poincare4D.B7RetainedScale
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open PlacementContractR3 (Stage GeometricTower connecting rootMark)
open PlacementContract (BlockSpine negativeFace positiveFace ActualCore)
open CassonDesignRealization.ArbitraryTree (RootHandle nodeBlock isClosedEmbedding_nodeBlock)
open SmoothStageLead SeamCompression B7Thinning B7Theorem42Actual
open DifferentialGeometry.Topology
open MappingCylinderHomotopy (freeEnd freeEnd_apply)

variable {Q : LevelTree}
variable (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1)

/-- The old root motion and cylinder with an explicit scale on the actual
retained set. The output carries all the original root-thinning laws. -/
def rootThinningWithScale (G : GeometricTower Q 3) {B : StageBase Q 3}
    (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val)
    (d : RootScale Q (retained Q lam hp hl)) : RootThinning lam hp hl G := by
  let S := rootSpine G
  let f := S.collapse
  let H := rootMotion C lam hp hl
  let σ := (Homeomorph.prodComm (RootPositive Q) unitInterval).trans
    (H.move.trans (Homeomorph.prodComm unitInterval (RootPositive Q)))
  have hσ₀ (a : RootPositive Q) : σ (a,0) = (a,0) := by
    change ((H.move (0,a)).2, (H.move (0,a)).1) = _
    rw [H.zero]
  have hσ (a : RootPositive Q) (t : unitInterval) (h : H.move (t,a) = (t,a)) :
      σ (a,t) = (a,t) := by
    change ((H.move (t,a)).2, (H.move (t,a)).1) = _
    rw [h]
  let U := angularCylinder f σ hσ₀
  let V := verticalCylinder f d.scale d.pos d.le_one
  let map : C(RootBlock Q,RootBlock Q) :=
    ⟨fun a => S.cylinder (V (U (S.cylinder.symm a))),
      S.cylinder.continuous.comp (V.continuous.comp (U.continuous.comp S.cylinder.symm.continuous))⟩
  have hmap (x : MappingCylinder f) : map (S.cylinder x) = S.cylinder (V (U x)) := by
    change S.cylinder (V (U (S.cylinder.symm (S.cylinder x)))) = _
    rw [Homeomorph.symm_apply_apply]
  have hcore (c : ActualCore (RootSign Q)) : map c.val = c.val := by
    have hc := S.core_eq c
    rw [← hc, hmap]
    rfl
  have hline (a : RootPositive Q) (t : unitInterval)
      (hH : H.move (t,a) = (t,a)) (hd : d.scale a = 1) :
      map (S.cylinder (mappingCylinderProduct f (a,t))) =
        S.cylinder (mappingCylinderProduct f (a,t)) := by
    rw [hmap]
    change S.cylinder (V (mappingCylinderProduct f (σ (a,t)))) = _
    rw [hσ a t hH]
    exact congrArg S.cylinder (verticalCylinder_fixed f d.scale d.pos d.le_one (a,t) hd)
  refine ⟨map, ?_, ?_, ?_, ?_, hcore, ?_⟩
  · let : CompactSpace (MappingCylinder f) := S.cylinder.symm.compactSpace
    let : T2Space (MappingCylinder f) := S.cylinder.symm.t2Space
    exact S.cylinder.isEmbedding.comp ((isEmbedding_verticalCylinder f d.scale d.pos d.le_one).comp
      (U.isEmbedding.comp S.cylinder.symm.isEmbedding))
  · intro a
    rw [← d.eq_one a, ← freeEnd_mem_vertical_range f d.scale d.pos d.le_one a]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨U (S.cylinder.symm x), S.cylinder.injective ?_⟩
      exact hx.trans (S.boundary_eq a).symm
    · rintro ⟨x,hx⟩
      refine ⟨S.cylinder (U.symm x), ?_⟩
      rw [hmap, Homeomorph.apply_symm_apply]
      exact (congrArg S.cylinder hx).trans (S.boundary_eq a)
  · intro k p
    let a := rootAttach Q k p
    let b := rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p)
    have hs : σ (a,1) = (b,1) := by
      change ((H.move (1,a)).2,(H.move (1,a)).1) = _
      rw [H.mark k p]
    have hb : d.scale b = 1 := (d.eq_one b).2 (Or.inl (mem_iUnion.mpr ⟨k,p,rfl⟩))
    change map a.val = b.val
    rw [← S.boundary_eq a, hmap]
    change S.cylinder (V (mappingCylinderProduct f (σ (a,1)))) = b.val
    rw [hs, verticalCylinder_fixed f d.scale d.pos d.le_one (b,1) hb]
    exact S.boundary_eq b
  · intro x hx
    rw [← S.negative_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rcases hz with hz | hz
    · obtain ⟨⟨a,t⟩,ha,rfl⟩ := hz
      exact hline a t (H.negative t a ha.1) ((d.eq_one a).2 (Or.inr ha.1))
    · obtain ⟨c,_,rfl⟩ := hz
      exact (congrArg map (S.core_eq c)).trans (hcore c) |>.trans (S.core_eq c).symm
  · intro k z t
    let p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k)) :=
      (z,GlobalPlumbingCore.normalZero)
    let a := rootAttach Q k p
    have he : G.spines.edge 0 (rootPort Q k) z = a :=
      Subtype.ext (G.spines.edge_eq 0 (rootPort Q k) z)
    have hz : (p.2 : ℂ) = 0 := rfl
    have hc : compressMark (lam (rootPort Q k)) (hp _) (hl _) p = p :=
      Prod.ext rfl (Subtype.ext (by change lam (rootPort Q k) • (p.2 : ℂ) = p.2.val; rw [hz, smul_zero]))
    have hr : d.scale a = 1 := (d.eq_one a).2 (Or.inl (mem_iUnion.mpr ⟨k,p,congrArg (rootAttach Q k) hc⟩))
    change map (S.cylinder (mappingCylinderProduct f (G.spines.edge 0 (rootPort Q k) z,t))) =
       S.cylinder (mappingCylinderProduct f (G.spines.edge 0 (rootPort Q k) z,t))
    rw [he]
    exact hline a t (H.normal_zero t k p hz) hr


/-- Substitution of the original metric scale recovers the original producer. -/
theorem rootThinningWithScale_metric (G : GeometricTower Q 3) {B : StageBase Q 3}
    (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val) :
    rootThinningWithScale lam hp hl G C
      (rootScale Q (retained Q lam hp hl) (isCompact_retained Q lam hp hl)) =
        rootThinning lam hp hl G C := by
  rfl

/-- The exact native product-coordinate formula, before the actual cylinder
is read back into the stage. -/
theorem rootThinningWithScale_cylinder (G : GeometricTower Q 3) {B : StageBase Q 3}
    (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val)
    (d : RootScale Q (retained Q lam hp hl)) (p : RootPositive Q) (t : unitInterval) :
    let S := rootSpine G
    let b := ((rootMotion C lam hp hl).move (t,p)).2
    (rootThinningWithScale lam hp hl G C d).map
      (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
        S.cylinder (mappingCylinderProduct S.collapse (b,scaledTime d.scale d.pos d.le_one (b,t))) := by
  dsimp only
  let S := rootSpine G
  let H := rootMotion C lam hp hl
  let U := (Homeomorph.prodComm (RootPositive Q) unitInterval).trans
    (H.move.trans (Homeomorph.prodComm unitInterval (RootPositive Q)))
  have hz (z : RootPositive Q) : U (z,0) = (z,0) := by
    change ((H.move (0,z)).2,(H.move (0,z)).1) = _
    rw [H.zero]
  change S.cylinder (verticalCylinder S.collapse d.scale d.pos d.le_one
    (angularCylinder S.collapse U hz (S.cylinder.symm
      (S.cylinder (mappingCylinderProduct S.collapse (p,t)))))) = _
  rw [Homeomorph.symm_apply_apply,angularCylinder_product,verticalCylinder_product]
  change S.cylinder (mappingCylinderProduct S.collapse
    ((H.move (t,p)).2, scaledTime d.scale d.pos d.le_one
      ((H.move (t,p)).2,(H.move (t,p)).1))) = _
  rw [H.time]

end Poincare4D.B7RetainedScale
