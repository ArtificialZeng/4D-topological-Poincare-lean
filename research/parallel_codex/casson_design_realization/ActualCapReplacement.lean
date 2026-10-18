import ActualFiniteMarkedPair
import ComponentFibers
import Poincare4D.BranchingData

/-! The actual one-kink filling supplies a relative replacement block in a
fixed compact handle. No shrinking, Whitehead-link certification or infinite
Casson-handle standardness is assumed or asserted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonFiniteStandardPair FiniteSingleCancellation

abbrev Handle := OriginalCompactHandle
abbrev Signs (b : Bool) : Fin 1 → Bool := fun _ => b
abbrev Parent (b : Bool) := FiniteKinkPlumbing.Space (Signs b)
abbrev Children := FiniteKinkMarkedAttachment.Children childSigns
abbrev Trace := FiniteKinkMarkedAttachment.Trace zeroCount

def fillingCoordinates (b : Bool) : Filled (Signs b) ≃ₜ Handle :=
  (exists_actual_finite_marked_pair (Signs b)).choose

def outerPoint (p : FiniteKinkPorts.OuterTorus 1) : Handle :=
  (⟨p.1,sphere_subset_closedBall p.1.property⟩,p.2)

theorem fillingCoordinates_outer (b : Bool) (p : FiniteKinkPorts.OuterTorus 1) :
    fillingCoordinates b (correctedInclusion (Signs b) p)=outerPoint p :=
  (exists_actual_finite_marked_pair (Signs b)).choose_spec p

/-- Reparameterize the entire zero-kink child, including its normal rim. -/
def childCoordinates : Handle ≃ₜ Children :=
  (((BoundaryTubeMarking.diskScale (FiniteKinkPorts.outerRadius 1) 1
    (FiniteKinkPorts.outerRadius_pos 1) zero_lt_one).prodCongr (Homeomorph.refl _))).trans
    (childrenCoordinates (by norm_num [normalRadius])).symm

def childIn (b : Bool) : C(Children,Filled (Signs b)) :=
  CoreFramedTubeBridge.childrenInclusion (Signs b) zeroCount childSigns

def parentIn (b : Bool) : C(Parent b,Filled (Signs b)) :=
  CoreFramedTubeBridge.parentInclusion (Signs b) zeroCount childSigns

def parentTrace (b : Bool) : Trace → Parent b :=
  FiniteKinkMarkedAttachment.parentMark
    (CoreFramedTubeBridge.explicitAttachMap (Signs b) zeroCount)

def childTrace : Trace → Children :=
  CoreFramedTubeBridge.correctedChildMark childSigns

/-- Actual embedded child cap inside the same fixed handle. -/
def cap (b : Bool) : C(Handle,Handle) :=
  ⟨fillingCoordinates b ∘ childIn b ∘ childCoordinates,
    (fillingCoordinates b).continuous.comp
      ((childIn b).continuous.comp childCoordinates.continuous)⟩

/-- The actual parent block in the same fixed handle coordinates. -/
def block (b : Bool) : C(Parent b,Handle) :=
  ⟨fillingCoordinates b ∘ parentIn b,
    (fillingCoordinates b).continuous.comp (parentIn b).continuous⟩

theorem isClosedEmbedding_cap (b : Bool) : IsClosedEmbedding (cap b) :=
  (fillingCoordinates b).isClosedEmbedding.comp
    ((CoreFramedTubeBridge.isClosedEmbedding_childrenInclusion
      (Signs b) zeroCount childSigns).comp childCoordinates.isClosedEmbedding)

theorem isClosedEmbedding_block (b : Bool) : IsClosedEmbedding (block b) :=
  (fillingCoordinates b).isClosedEmbedding.comp
    (CoreFramedTubeBridge.isClosedEmbedding_parentInclusion
      (Signs b) zeroCount childSigns)

/-- Every point of the complete original outer marking is retained. -/
theorem block_outer (b : Bool) (p : FiniteKinkPorts.OuterTorus 1) :
    block b (FiniteCorrectedOuterMark.correctedMark (Signs b) p)=outerPoint p :=
  fillingCoordinates_outer b p

/-- Exact whole attaching trace equation, with no discarded normal parameters. -/
theorem cap_trace (b : Bool) (a : Trace) :
    cap b (childCoordinates.symm (childTrace a))=block b (parentTrace b a) := by
  change fillingCoordinates b (childIn b
    (childCoordinates (childCoordinates.symm (childTrace a))))=_
  rw [childCoordinates.apply_symm_apply]
  exact congrArg (fillingCoordinates b) (adjunction_coherence childTrace (parentTrace b) a)

theorem parent_mem_child_iff (b : Bool) (p : Parent b) :
    parentIn b p ∈ range (childIn b) ↔ p∈range (parentTrace b) := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨a,_ha,hp⟩ :=
      (Manifold.Attachment.adjunctionCell_eq_lower_iff childTrace (parentTrace b)
        (CoreFramedTubeBridge.injective_correctedChildMark childSigns) c p).mp hc
    exact ⟨a,hp⟩
  · rintro ⟨a,rfl⟩
    exact ⟨childTrace a,adjunction_coherence childTrace (parentTrace b) a⟩

theorem block_mem_cap_iff (b : Bool) (p : Parent b) :
    block b p∈range (cap b) ↔ p∈range (parentTrace b) := by
  constructor
  · rintro ⟨x,hx⟩
    apply (parent_mem_child_iff b p).mp
    exact ⟨childCoordinates x,(fillingCoordinates b).injective hx⟩
  · intro hp
    obtain ⟨c,hc⟩ := (parent_mem_child_iff b p).mpr hp
    refine ⟨childCoordinates.symm c,?_⟩
    change fillingCoordinates b (childIn b (childCoordinates (childCoordinates.symm c)))=_
    rw [childCoordinates.apply_symm_apply,hc]
    rfl

/-- The actual child cap misses every point of the retained original torus. -/
theorem outerPoint_not_mem_cap (b : Bool) (p : FiniteKinkPorts.OuterTorus 1) :
    outerPoint p ∉ range (cap b) := by
  rw [←block_outer b p,block_mem_cap_iff]
  rintro ⟨⟨k,a⟩,ha⟩
  exact FiniteBranchingPlumbingTower.actualCommon_ne_outerMark (Signs b)
    (ExplicitFiniteGeneratorTubes.coordinateLift (Signs b) k
      (FiniteOuterCoordinates.torusCoordinates 0
        (ExplicitFiniteGeneratorTubes.radius (Signs b) k)
        (ExplicitFiniteGeneratorTubes.radius_pos (Signs b) k) a))
    (FiniteCorrectedOuterMark.markingTwist (Signs b) p) ha

/-- The full compact handle is the union of its actual parent block and cap. -/
theorem block_cap_cover (b : Bool) : range (block b) ∪ range (cap b)=univ := by
  apply eq_univ_of_forall
  intro x
  have hx := Manifold.Attachment.adjunction_inclusions_cover childTrace (parentTrace b)
  have hm : (fillingCoordinates b).symm x∈
      range (childIn b) ∪ range (parentIn b) := by
    change _∈range (adjunctionCell childTrace (parentTrace b)) ∪
      range (adjunctionLower (i:=childTrace) (parentTrace b))
    rw [hx];trivial
  rcases hm with ⟨c,hc⟩|⟨p,hp⟩
  · right
    refine ⟨childCoordinates.symm c,?_⟩
    change fillingCoordinates b (childIn b (childCoordinates (childCoordinates.symm c)))=x
    rw [childCoordinates.apply_symm_apply,hc,(fillingCoordinates b).apply_symm_apply]
  · left
    exact ⟨p,congrArg (fillingCoordinates b) hp |>.trans
      ((fillingCoordinates b).apply_symm_apply x)⟩

/-- The actual signed parent minus its ENTIRE generator tube is the entire
complement of the actual child cap, not just an identified subset. -/
def shellHomeomorph (b : Bool) :
    ((range (parentTrace b))ᶜ : Set (Parent b)) ≃ₜ
      ((range (cap b))ᶜ : Set Handle) := by
  let f : ((range (parentTrace b))ᶜ : Set (Parent b)) →
      ((range (cap b))ᶜ : Set Handle) :=
    fun p => ⟨block b p,(block_mem_cap_iff b p).not.mpr p.property⟩
  have hf : Continuous f := ((block b).continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Injective f := by
    intro p q h
    exact Subtype.ext ((isClosedEmbedding_block b).injective (congrArg Subtype.val h))
  have hs : Surjective f := by
    intro x
    have hx : x.val∈range (block b) ∪ range (cap b) := by rw [block_cap_cover];trivial
    obtain ⟨p,hp⟩ := hx.resolve_right x.property
    refine ⟨⟨p,?_⟩,Subtype.ext hp⟩
    intro h
    exact x.property (hp ▸ (block_mem_cap_iff b p).mpr h)
  apply (Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hf
  have hopen : IsOpenEmbedding (fun p : ((range (parentTrace b))ᶜ : Set (Parent b)) =>
      block b p) :=
    (fillingCoordinates b).isOpenEmbedding.comp
      (AdjunctionOffTrace.isOpenEmbedding_parentAwayMap childTrace (parentTrace b)
        (CoreFramedTubeBridge.injective_correctedChildMark childSigns)
        (isCompact_range (FiniteKinkMarkedAttachment.continuous_parentMark
          (CoreFramedTubeBridge.explicitAttachMap (Signs b) zeroCount))).isClosed)
  exact (IsOpenEmbedding.of_comp f
    (isClosedEmbedding_cap b).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal hopen).isOpenMap

end Poincare4D.CassonDesignRealization
