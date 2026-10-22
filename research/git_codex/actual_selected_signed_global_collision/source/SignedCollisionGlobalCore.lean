import ChangedCollisionLocalization

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedSignedGlobalCollision
open ActualSelectedTriangularNormalization ActualRelativeGermFinite
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy ActualPrescribedGlobalCollisions

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

theorem shift_centered (c:ℂ) (p:ℂ × ℂ) : shift c (p.1-c,p.2)=p := by
  rcases p with ⟨z,w⟩
  change (c+(z-c),w)=(z,w)
  congr 1
  abel

/-- The signed generator implies actual equality using the proved local
endpoint formula, not a definition by equality of images. -/
theorem signed_step_equal (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) (C:Diff) (σ:P.representatives→Bool) (ε:ℝ)
    (hlocal:∀i:P.representatives,∀p∈branchCore ε,∀q∈branchCore ε,
      Tn.H (C (shift i.val.val.1 p))=Tn.H (C (shift i.val.val.2 q)) ↔
        q=KinkyPlumbing.signedSwap (σ i) p)
    {p q:ℂ × ℂ} (h:signedCoreStep P σ ε p q) : Tn.H (C p)=Tn.H (C q) := by
  obtain ⟨i,hp,hq,he⟩ := h
  have hh:=(hlocal i (p.1-i.val.val.1,p.2) hp (q.1-i.val.val.2,q.2) hq).mpr he
  simpa only [shift_centered] using hh

/-- Genuine localization supplies the missing global implication. The
successful local signed formula is intermediate here and discharged by Main. -/
theorem global_signed_of_local (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) (C:Diff)
    (hfix:∀z:ℂ,C (z,0)=(z,0))
    (hi:∀z∈S,JFour.IsInteriorPoint (d z)) (hS:IsCompact S)
    (ε:ℝ) (hε:0<ε) (σ:P.representatives→Bool)
    (hlocal:∀i:P.representatives,∀p∈branchCore ε,∀q∈branchCore ε,
      Tn.H (C (shift i.val.val.1 p))=Tn.H (C (shift i.val.val.2 q)) ↔
        q=KinkyPlumbing.signedSwap (σ i) p) : globalSignedOutput Tn P C σ ε := by
  obtain ⟨U,hU,hKU,hcore⟩:=compact_changed_collision_core Tn P C hfix hi hS hε
  let D:Set (ℂ × ℂ):=Tn.omega ×ˢ ball (0:ℂ) Tn.radius
  have hD:IsOpen D := Tn.omega_open.prod isOpen_ball
  let T:Set (ℂ × ℂ):=U ∩ (C ⁻¹' D ∩ D)
  have hT:IsOpen T := hU.inter ((hD.preimage C.continuous).inter hD)
  obtain ⟨Ω,hΩ,hSΩ,a,ha,hprod⟩:=ActualImmersedNormalThickening.compact_source_normal_radius S hS T hT
    (fun z hz=>⟨hKU ⟨hz,mem_singleton 0⟩,
      by simpa only [mem_preimage,hfix] using
        (show (z,(0:ℂ))∈D from ⟨Tn.contains hz,mem_ball_self Tn.radius_pos⟩),
      Tn.contains hz,mem_ball_self Tn.radius_pos⟩)
  let r:=min a (min (ε/2) (Tn.radius/2))
  have hr:0<r := lt_min ha (lt_min (half_pos hε) (half_pos Tn.radius_pos))
  have hrε:r<ε := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hrr:r<Tn.radius := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self Tn.radius_pos)
  have hsub:Ω ×ˢ ball (0:ℂ) r⊆T :=
    (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))).trans hprod
  have hΩT:Ω⊆Tn.omega := by
    intro z hz
    exact (hsub (show (z,(0:ℂ))∈Ω ×ˢ ball (0:ℂ) r from ⟨hz,mem_ball_self hr⟩)).2.2.1
  have hmaps:MapsTo C (Ω ×ˢ ball (0:ℂ) r) D := fun _ hp=>(hsub hp).2.1
  have hstep:∀{p q:ℂ × ℂ},signedCoreStep P σ ε p q → Tn.H (C p)=Tn.H (C q) :=
    fun h=>signed_step_equal Tn P C σ ε hlocal h
  have hiff:∀p∈Ω ×ˢ ball (0:ℂ) r,∀q∈Ω ×ˢ ball (0:ℂ) r,
      Tn.H (C p)=Tn.H (C q) ↔ p=q ∨ signedCoreStep P σ ε p q ∨ signedCoreStep P σ ε q p := by
    intro p hp q hq
    constructor
    · intro he
      rcases hcore p (hsub hp).1 q (hsub hq).1 he with heq | hforward | hback
      · exact Or.inl heq
      · obtain ⟨i,hl,hr⟩:=hforward
        refine Or.inr (Or.inl ⟨i,hl,hr,?_⟩)
        apply (hlocal i (p.1-i.val.val.1,p.2) hl (q.1-i.val.val.2,q.2) hr).mp
        simpa only [shift_centered] using he
      · obtain ⟨i,hl,hr⟩:=hback
        refine Or.inr (Or.inr ⟨i,hl,hr,?_⟩)
        apply (hlocal i (q.1-i.val.val.1,q.2) hl (p.1-i.val.val.2,p.2) hr).mp
        simpa only [shift_centered] using he.symm
    · rintro (he | he | he)
      · exact congrArg (fun p=>Tn.H (C p)) he
      · exact hstep he
      · exact (hstep he).symm
  refine ⟨Ω,hΩ,hSΩ,hΩT,r,hr,hrε,hrr,hmaps,hiff,?_⟩
  intro p q
  constructor
  · intro h
    induction h with
    | rel a b h => exact hstep h
    | refl => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ hab hbc => exact hab.trans hbc
  · intro he
    rcases (hiff p.val p.property q.val q.property).mp he with h | h | h
    · have hpq:p=q := Subtype.ext h
      subst q
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)

end Poincare4D.ActualSelectedSignedGlobalCollision
#print axioms Poincare4D.ActualSelectedSignedGlobalCollision.global_signed_of_local
