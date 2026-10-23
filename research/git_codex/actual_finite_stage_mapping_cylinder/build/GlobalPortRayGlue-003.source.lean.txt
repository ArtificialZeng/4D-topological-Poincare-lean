import GlobalPortRayAnnulus

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualStageSpineRelativeCollapse
open ActualMultiportAnnularNext ActualMultiportAnnularProof ActualOriginalPortRay
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

def rayPiece : Option (Fin n) → Set (Cut sign × unitInterval)
  | none => {p | p.1.val ∈ exterior sign W R hscope}
  | some k => {p | p.1.val ∈ annulus sign W R hscope k}

include hr hRW in
theorem rayPiece_closed (i : Option (Fin n)) : IsClosed (rayPiece sign W R hscope i) := by
  cases i with
  | none =>
    exact (isClosed_exterior sign W R hscope).preimage
      (continuous_subtype_val.comp continuous_fst)
  | some k =>
    exact (isCompact_annulus sign W R hscope hr hRW k).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst)

include hr hRW in
theorem rayPiece_cover : (⋃ i, rayPiece sign W R hscope i) = univ := by
  apply eq_univ_of_forall
  intro p
  have hp : p.1.val ∈ cut sign := p.1.property
  rw [cut_eq sign W R hscope hr hRW] at hp
  rcases hp with he | ha
  · exact mem_iUnion.mpr ⟨none,he⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨some k,hk⟩

def rayPieceMap (i : Option (Fin n)) : C(rayPiece sign W R hscope i,Block sign) := by
  cases i with
  | none => exact ⟨fun p => blockRay sign (p.val.1.val,p.val.2),
      (blockRay sign).continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val))⟩
  | some k => exact ⟨fun p => annularRay sign W R hscope hr hRW k (⟨p.val.1.val,p.property⟩,p.val.2),
      (annularRay sign W R hscope hr hRW k).continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))⟩

theorem rayPiece_agree (i j : Option (Fin n)) (p : Cut sign × unitInterval)
    (hi : p ∈ rayPiece sign W R hscope i) (hj : p ∈ rayPiece sign W R hscope j) :
    rayPieceMap sign W R hscope hr hRW i ⟨p,hi⟩ = rayPieceMap sign W R hscope hr hRW j ⟨p,hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => exact (annularRay_exterior sign W R hscope hr hRW k ⟨p.1.val,hj⟩ hi p.2).symm
  | some k =>
    cases j with
    | none => exact annularRay_exterior sign W R hscope hr hRW k ⟨p.1.val,hi⟩ hj p.2
    | some l =>
      by_cases he : k=l
      · subst l; rfl
      · exact False.elim (disjoint_left.mp (annulus_disjoint sign W R hscope k l he) hi hj)

/-- The actual original ray is glued over a finite CLOSED cover. -/
def globalRay : C(Cut sign × unitInterval,Block sign) where
  toFun := Set.liftCover (rayPiece sign W R hscope) (fun i => rayPieceMap sign W R hscope hr hRW i)
    (rayPiece_agree sign W R hscope hr hRW) (rayPiece_cover sign W R hscope hr hRW)
  continuous_toFun := by
    apply (locallyFinite_of_finite (rayPiece sign W R hscope)).continuous
      (rayPiece_cover sign W R hscope hr hRW) (rayPiece_closed sign W R hscope hr hRW)
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    simpa +unfoldPartialApp only [Set.domRestrict,Set.liftCover_coe] using
      (rayPieceMap sign W R hscope hr hRW i).continuous

theorem globalRay_piece (i : Option (Fin n)) (p : Cut sign × unitInterval)
    (hp : p ∈ rayPiece sign W R hscope i) :
    globalRay sign W R hscope hr hRW p = rayPieceMap sign W R hscope hr hRW i ⟨p,hp⟩ := by
  dsimp only [globalRay,ContinuousMap.coe_mk]
  exact Set.liftCover_of_mem hp

theorem globalRay_exterior (b : Cut sign) (hb : b.val ∈ exterior sign W R hscope) (t : unitInterval) :
    globalRay sign W R hscope hr hRW (b,t) = blockRay sign (b.val,t) :=
  globalRay_piece sign W R hscope hr hRW none (b,t) hb

theorem globalRay_annulus (k : Fin n) (b : Cut sign) (hb : b.val ∈ annulus sign W R hscope k)
    (t : unitInterval) :
    globalRay sign W R hscope hr hRW (b,t) = annularRay sign W R hscope hr hRW k (⟨b.val,hb⟩,t) :=
  globalRay_piece sign W R hscope hr hRW (some k) (b,t) hb

theorem globalRay_param (k : Fin n) (z : loopCircle) (q : NormalDirection) (u t : unitInterval) :
    globalRay sign W R hscope hr hRW (annularBase sign W R hscope hr hRW k (z,(q,u)),t) =
    portRay sign k (W k) (R k) (hscope k)
      ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) (z,(q,(u,t))) := by
  rw [globalRay_annulus sign W R hscope hr hRW k _
    (annulusHomeomorph sign W R hscope hr hRW k (z,(q,u))).property]
  exact annularRay_param sign W R hscope hr hRW k z q u t

theorem globalRay_zero (b : Cut sign) :
    globalRay sign W R hscope hr hRW (b,0) ∈ ActualMultiportCoreNDR.allPortSpine sign := by
  have hb : b.val ∈ cut sign := b.property
  rw [cut_eq sign W R hscope hr hRW] at hb
  rcases hb with he | ha
  · rw [globalRay_exterior sign W R hscope hr hRW b he,blockRay_zero]
    exact Or.inl (blockProjection sign b.val).property
  · obtain ⟨k,hk⟩ := mem_iUnion.mp ha
    rw [globalRay_annulus sign W R hscope hr hRW k b hk]
    exact annularRay_zero sign W R hscope hr hRW k _

theorem globalRay_one (b : Cut sign) :
    globalRay sign W R hscope hr hRW (b,1) = b.val.val := by
  have hb : b.val ∈ cut sign := b.property
  rw [cut_eq sign W R hscope hr hRW] at hb
  rcases hb with he | ha
  · rw [globalRay_exterior sign W R hscope hr hRW b he,blockRay_one]
  · obtain ⟨k,hk⟩ := mem_iUnion.mp ha
    rw [globalRay_annulus sign W R hscope hr hRW k b hk,annularRay_one]

#print axioms globalRay
#print axioms globalRay_one
end Poincare4D.ActualGlobalPortRay
