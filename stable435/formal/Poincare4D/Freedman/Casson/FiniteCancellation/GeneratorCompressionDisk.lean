import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionSphere

/-! Source recognition for the actual capped compression. The first step
identifies the ENTIRE local Hopf-annulus piece, including both closed port
circles, with an actual compact annulus. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompressionDisk
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GeneratorHopfBand GeneratorSeifertSurface

abbrev Annulus := Icc (-gap) gap × Circle

def annulusPhysical (negative : Bool) (p : Annulus) : KinkyPlumbing.Ambient :=
  (LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane),
    LocalPlumbingBoundary.secondRadius normalRadius p.1 •
      KinkyPlumbing.planeTwist negative ((Circle.exp (phaseConstant negative)*p.2⁻¹:Circle):Plane))

theorem norm_annulusPhysical (negative : Bool) (p : Annulus) :
    ‖(annulusPhysical negative p).1‖=LocalPlumbingBoundary.firstRadius normalRadius p.1 ∧
    ‖(annulusPhysical negative p).2‖=LocalPlumbingBoundary.secondRadius normalRadius p.1 := by
  have hb := closed_radii p.1.property
  have h0 : (0:ℝ)<normalRadius := by norm_num
  constructor
  · simp only [annulusPhysical,norm_smul,Real.norm_eq_abs,
      abs_of_pos (h0.trans_le hb.1),Circle.norm_coe,mul_one]
  · simp only [annulusPhysical,norm_smul,Real.norm_eq_abs,
      abs_of_pos (h0.trans_le hb.2.1),KinkyPlumbing.norm_planeTwist,Circle.norm_coe,mul_one]

private theorem annulusPhysical_mem (negative : Bool) (p : Annulus) :
    annulusPhysical negative p∈GlobalPlumbingBoundaryLoop.PhysicalBoundary := by
  have hb := closed_radii p.1.property
  have hn := norm_annulusPhysical negative p
  change ((_≤portRadius ∧ _≤normalRadius) ∨ (_≤normalRadius ∧ _≤portRadius)) ∧
    normalRadius≤_ ∧ normalRadius≤_
  rw [hn.1,hn.2]
  refine ⟨?_,hb.1,hb.2.1⟩
  rcases hb.2.2.2.2 with h|h
  · exact Or.inr ⟨h.le,hb.2.2.2.1⟩
  · exact Or.inl ⟨hb.2.2.1,h.le⟩

theorem hopfProduct_annulusPhysical (negative : Bool) (p : Annulus) :
    hopfProduct negative (annulusPhysical negative p) =
      (‖(annulusPhysical negative p).1‖*‖(annulusPhysical negative p).2‖) •
        (Circle.exp (phaseConstant negative):Plane) := by
  rw [(norm_annulusPhysical negative p).1,(norm_annulusPhysical negative p).2]
  simp only [hopfProduct,annulusPhysical]
  rw [map_smul,KinkyPlumbing.planeTwist_involutive]
  simp only [Complex.real_smul,Circle.coe_mul,Circle.coe_inv,Complex.ofReal_mul]
  have hc : (p.2:Plane)≠0 := by exact norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  field_simp

private theorem continuous_annulusPhysical (negative : Bool) : Continuous (annulusPhysical negative) := by
  unfold annulusPhysical LocalPlumbingBoundary.firstRadius LocalPlumbingBoundary.secondRadius
  fun_prop

def annulusMap (negative : Bool) : C(Annulus,{p : LocalPatch negative | localCondition negative p}) where
  toFun p :=
    let q := GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
      ⟨annulusPhysical negative p,annulusPhysical_mem negative p⟩
    ⟨q.val,q.property,by
      have hr : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) q.val =
          annulusPhysical negative p := congrArg Subtype.val
        ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).apply_symm_apply _)
      change hopfProduct negative _=(_*_) • _
      rw [hr]
      exact hopfProduct_annulusPhysical negative p⟩
  continuous_toFun := ((continuous_subtype_val.comp
    (GlobalPlumbingBoundaryLoop.continuous_localBoundaryPoint negative)).comp
      ((continuous_annulusPhysical negative).subtype_mk _)).subtype_mk _

theorem annulusMap_realization (negative : Bool) (p : Annulus) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)
      (annulusMap negative p).val = annulusPhysical negative p :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).apply_symm_apply _)

theorem isClosedEmbedding_annulusMap (negative : Bool) : IsClosedEmbedding (annulusMap negative) := by
  apply (annulusMap negative).continuous.isClosedEmbedding
  intro p q h
  have he := congrArg (fun z : {p : LocalPatch negative | localCondition negative p} =>
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) z.val) h
  rw [annulusMap_realization,annulusMap_realization] at he
  have hn1 := congrArg (fun z : KinkyPlumbing.Ambient => ‖z.1‖) he
  have hn2 := congrArg (fun z : KinkyPlumbing.Ambient => ‖z.2‖) he
  rw [(norm_annulusPhysical negative p).1,(norm_annulusPhysical negative q).1] at hn1
  rw [(norm_annulusPhysical negative p).2,(norm_annulusPhysical negative q).2] at hn2
  have hs : p.1=q.1 := by
    apply Subtype.ext
    rw [←LocalPlumbingBoundary.radius_difference normalRadius (p.1:ℝ),hn1,hn2,
      LocalPlumbingBoundary.radius_difference]
  refine Prod.ext hs ?_
  apply Subtype.ext
  have hf := congrArg Prod.fst he
  change LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)=
    LocalPlumbingBoundary.firstRadius normalRadius q.1 • (q.2:Plane) at hf
  rw [hs] at hf
  exact smul_right_injective Plane
    ((by norm_num : (0:ℝ)<normalRadius).trans_le (closed_radii q.1.property).1).ne' hf

/-- Surjectivity includes both closed port circles and the concave middle
of the actual cross, not just a collar of the generator arc. -/
theorem surjective_annulusMap (negative : Bool) : Function.Surjective (annulusMap negative) := by
  intro p
  let x := KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p.val
  have hb : normalRadius≤‖x.1‖ ∧ normalRadius≤‖x.2‖ :=
    (LocalPlumbingBoundary.localBoundary_iff_norms_ge negative p.val).mp p.property.1
  have hx : (‖x.1‖≤portRadius ∧ ‖x.2‖≤normalRadius) ∨
      (‖x.1‖≤normalRadius ∧ ‖x.2‖≤portRadius) :=
    (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius) p.val).property
  have hs : ‖x.1‖-‖x.2‖∈Icc (-gap) gap := by
    rcases hx with hx|hx <;> dsimp [gap] <;> constructor <;> linarith [hb.1,hb.2]
  let s : Icc (-gap) gap := ⟨‖x.1‖-‖x.2‖,hs⟩
  have hradii : LocalPlumbingBoundary.firstRadius normalRadius s=‖x.1‖ ∧
      LocalPlumbingBoundary.secondRadius normalRadius s=‖x.2‖ := by
    rcases hx with hx|hx
    · have he : ‖x.2‖=normalRadius := le_antisymm hx.2 hb.2
      change LocalPlumbingBoundary.firstRadius normalRadius (‖x.1‖-‖x.2‖)=_ ∧
        LocalPlumbingBoundary.secondRadius normalRadius (‖x.1‖-‖x.2‖)=_
      rw [he]
      simp only [LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,
        max_eq_left (sub_nonneg.mpr hb.1),neg_sub,
        max_eq_right (sub_nonpos.mpr hb.1)]
      constructor <;> ring
    · have he : ‖x.1‖=normalRadius := le_antisymm hx.1 hb.1
      change LocalPlumbingBoundary.firstRadius normalRadius (‖x.1‖-‖x.2‖)=_ ∧
        LocalPlumbingBoundary.secondRadius normalRadius (‖x.1‖-‖x.2‖)=_
      rw [he]
      simp only [LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,
        max_eq_right (sub_nonpos.mpr hb.2),neg_sub,
        max_eq_left (sub_nonneg.mpr hb.2)]
      constructor <;> ring
  have hn : 0<‖x.1‖ := (by norm_num : (0:ℝ)<normalRadius).trans_le hb.1
  let c : Circle := FramingInvariant.phase x.1 (norm_pos_iff.mp hn)
  let a : Annulus := (s,c)
  have hfirst : (annulusPhysical negative a).1=x.1 := by
    change LocalPlumbingBoundary.firstRadius normalRadius s • (x.1/(‖x.1‖:Plane))=x.1
    rw [hradii.1,Complex.real_smul]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')
  have hsecond : (annulusPhysical negative a).2=x.2 := by
    apply (KinkyPlumbing.planeTwist negative).injective
    apply mul_left_cancel₀ (norm_pos_iff.mp hn)
    calc
      x.1*KinkyPlumbing.planeTwist negative (annulusPhysical negative a).2 =
          hopfProduct negative (annulusPhysical negative a) := by rw [←hfirst]; rfl
      _ = (‖(annulusPhysical negative a).1‖*‖(annulusPhysical negative a).2‖) •
          (Circle.exp (phaseConstant negative):Plane) := hopfProduct_annulusPhysical negative a
      _ = (‖x.1‖*‖x.2‖) • (Circle.exp (phaseConstant negative):Plane) := by
        rw [(norm_annulusPhysical negative a).1,(norm_annulusPhysical negative a).2]
        rw [hradii.1,hradii.2]
      _ = hopfProduct negative x := p.property.2.symm
      _ = x.1*KinkyPlumbing.planeTwist negative x.2 := rfl
  refine ⟨a,?_⟩
  apply Subtype.ext
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative (by norm_num) (annulusMap negative a).val=x
  rw [annulusMap_realization]
  exact Prod.ext hfirst hsecond

/-- A whole-piece recognition theorem used by the pending compression-disk
identification. It is not itself the capped source's disk recognition. -/
def localAnnulusHomeomorph (negative : Bool) :
    Annulus ≃ₜ {p : LocalPatch negative | localCondition negative p} :=
  (Equiv.ofBijective (annulusMap negative)
    ⟨(isClosedEmbedding_annulusMap negative).injective,surjective_annulusMap negative⟩).toHomeomorphOfContinuousClosed (annulusMap negative).continuous
      (annulusMap negative).continuous.isClosedMap

def ribbonCoordinates (negative : Bool) (s u : ℝ)
    (hs : (localCoordinates negative (s,u,0)).1∈Icc (-gap) gap) : Annulus :=
  (⟨(localCoordinates negative (s,u,0)).1,hs⟩,
    Circle.exp (localCoordinates negative (s,u,0)).2.1)

/-- The actual full local strip is expressed in the whole annulus
coordinates, including the two port ends and the negative-plumbing bend. -/
theorem annulusPhysical_ribbon (negative : Bool) (s u : ℝ)
    (hs : (localCoordinates negative (s,u,0)).1∈Icc (-gap) gap) :
    annulusPhysical negative (ribbonCoordinates negative s u hs) =
      polarMap (localCoordinates negative (s,u,0)) := by
  let a := ribbonCoordinates negative s u hs
  have hfirst : (annulusPhysical negative a).1=(polarMap (localCoordinates negative (s,u,0))).1 := rfl
  have hp : hopfProduct negative (annulusPhysical negative a) =
      hopfProduct negative (polarMap (localCoordinates negative (s,u,0))) := by
    rw [hopfProduct_annulusPhysical,actual_local_hopfProduct]
    rw [(norm_annulusPhysical negative a).1,(norm_annulusPhysical negative a).2]
    simp only [mul_zero,add_zero]
    rfl
  refine Prod.ext hfirst ?_
  apply (KinkyPlumbing.planeTwist negative).injective
  have hnonzero : (annulusPhysical negative a).1≠0 := norm_ne_zero_iff.mp (by
    rw [(norm_annulusPhysical negative a).1]
    exact ((by norm_num : (0:ℝ)<normalRadius).trans_le (closed_radii hs).1).ne')
  apply mul_left_cancel₀ hnonzero
  change (annulusPhysical negative a).1*KinkyPlumbing.planeTwist negative (annulusPhysical negative a).2 =
    (polarMap (localCoordinates negative (s,u,0))).1*
      KinkyPlumbing.planeTwist negative (polarMap (localCoordinates negative (s,u,0))).2 at hp
  rw [←hfirst] at hp
  exact hp

theorem annulusMap_ribbon (negative : Bool) (s u : ℝ)
    (hs : (localCoordinates negative (s,u,0)).1∈Icc (-gap) gap) :
    (localAnnulusHomeomorph negative (ribbonCoordinates negative s u hs)).val =
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (physicalPoint (localCoordinates negative (s,u,0)) hs)).val := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative (by norm_num)
    (annulusMap negative (ribbonCoordinates negative s u hs)).val = _
  rw [annulusMap_realization,annulusPhysical_ribbon]
  exact (congrArg Subtype.val
    ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).apply_symm_apply
      ⟨polarMap (localCoordinates negative (s,u,0)),(polarMap_mem _ hs).1⟩)).symm

end Poincare4D.CoreFramedTubeBridge.GeneratorCompressionDisk
