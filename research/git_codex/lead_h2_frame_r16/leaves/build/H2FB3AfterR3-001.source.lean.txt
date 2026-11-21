import H2FB3BenchmarkR3
import H2FHuntB3R3
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 B2S
open DifferentialGeometry.Topology
open CompactTriadInterface (Handle Foot FreeFace)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {S : MorseState D} {p : Crit S}

/-- The unused part of the handle has no second seam with the old piece. -/
def NativeCutOnlyFootR3 (J : NativeCutR2 S p) : Prop :=
  ∀ q, J.cell q ∈ J.before.carrier → q ∈ Foot (Index S p)

/-- The desired ambient upper mark, with the old footprint removed along
its open normal disk and the full new free face included. -/
def NativeCutUpperR3 (J : NativeCutR2 S p) : Set (W U) :=
  J.before.final '' (J.before.triad.faces.upper \
    (J.foot '' {q : Foot (Index S p) | ‖q.val.2.val‖ < 1})) ∪
    J.cell '' FreeFace (Index S p)

/-- Geometric supply for the actual after-sublevel, including its four
ambient marks. It has no characteristic-layer or quotient field. -/
structure SidedAfterMarksR3 (J : NativeCutR2 S p) (C : CanonicalPresentationR5 U) : Prop where
  carrier : C.carrier = Z.carrier ∩ S.f ⁻¹' Iic J.above
  lower : C.lower = J.before.lower
  upper : C.upper = NativeCutUpperR3 J
  side : J.before.side ⊆ C.side

def SidedAfterSupplyR3 (J : NativeCutR2 S p) : Prop :=
  ∃ C : CanonicalPresentationR5 U, SidedAfterMarksR3 J C

private theorem range_old_subset_after (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) : J.before.carrier ⊆ C.carrier := by
  rw [h.carrier,J.carrier_eq]
  exact subset_union_left

private theorem range_cell_subset_after (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) : range J.cell ⊆ C.carrier := by
  rw [h.carrier,J.carrier_eq]
  exact subset_union_right

private def liftedOld (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) : C(J.before.spaces.X,C.spaces.X) :=
  ⟨fun x => C.final_embedding.isEmbedding.toHomeomorph.symm
    ⟨J.before.final x,range_old_subset_after J h (mem_range_self x)⟩,
    C.final_embedding.isEmbedding.toHomeomorph.symm.continuous.comp
      (J.before.final.continuous.subtype_mk _)⟩

private def liftedCell (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) : C(Fin 1 × Handle (Index S p),C.spaces.X) :=
  ⟨fun x => C.final_embedding.isEmbedding.toHomeomorph.symm
    ⟨J.cell x.2,range_cell_subset_after J h (mem_range_self x.2)⟩,
    C.final_embedding.isEmbedding.toHomeomorph.symm.continuous.comp
      ((J.cell.continuous.comp continuous_snd).subtype_mk _)⟩

private theorem liftedOld_final (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) (x : J.before.spaces.X) :
    C.final (liftedOld J h x) = J.before.final x :=
  congrArg Subtype.val (C.final_embedding.isEmbedding.toHomeomorph.apply_symm_apply _)

private theorem liftedCell_final (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) (x : Fin 1 × Handle (Index S p)) :
    C.final (liftedCell J h x) = J.cell x.2 :=
  congrArg Subtype.val (C.final_embedding.isEmbedding.toHomeomorph.apply_symm_apply _)

private theorem oneCell_injective {X Y : Type} {f : X → Y} (hf : Injective f) :
    Injective (fun q : Fin 1 × X => f q.2) := by
  intro x y h
  exact Prod.ext (Subsingleton.elim _ _) (hf h)

private theorem liftedOld_injective (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) : Injective (liftedOld J h) := by
  intro x y he
  apply J.before.final_embedding.injective
  simpa only [liftedOld_final] using congrArg C.final he

private theorem liftedCell_injective (J : NativeCutR2 S p) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) : Injective (liftedCell J h) := by
  intro x y he
  apply oneCell_injective J.cell_embedding.injective
  simpa only [liftedCell_final] using congrArg C.final he

/-- The cut quotient is obtained from the accepted fibre criterion on
the literal carrier union, after exposing the exact crossing fibres. -/
def collaredAttachedCut_of_sidedAfter_R3 (J : NativeCutR2 S p)
    (onlyFoot : NativeCutOnlyFootR3 J) {C : CanonicalPresentationR5 U}
    (h : SidedAfterMarksR3 J C) : CollaredAttachedCutR2 J := by
  let old := liftedOld J h
  let cells := liftedCell J h
  let attach : C(Fin 1 × Foot (Index S p),J.before.spaces.X) :=
    ⟨fun q => J.foot q.2,J.foot.continuous.comp continuous_snd⟩
  let footInc : Fin 1 × Foot (Index S p) → Fin 1 × Handle (Index S p) :=
    fun q => (q.1,q.2.val)
  let F := Sum.elim cells old
  letI : CompactSpace J.before.spaces.X := J.before.triad.compact
  letI : CompactSpace (Foot (Index S p)) :=
    isCompact_iff_compactSpace.mp
      ((isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).isCompact)
  letI : T2Space J.before.spaces.X := J.before.triad.hausdorff
  letI : T2Space C.spaces.X := C.triad.hausdorff
  have hOld := liftedOld_injective J h
  have hCell := liftedCell_injective J h
  have hFcont : Continuous F := Continuous.sumElim cells.continuous old.continuous
  have hFsurj : Surjective F := by
    intro x
    have hx : C.final x ∈ J.before.carrier ∪ range J.cell := by
      rw [← J.carrier_eq,← h.carrier]
      exact mem_range_self x
    rcases hx with ⟨a,ha⟩ | ⟨b,hb⟩
    · refine ⟨Sum.inr a,C.final_embedding.injective ?_⟩
      exact (liftedOld_final J h a).trans ha
    · refine ⟨Sum.inl (0,b),C.final_embedding.injective ?_⟩
      exact (liftedCell_final J h (0,b)).trans hb
  have hFquot : IsQuotientMap F := hFcont.isClosedMap.isQuotientMap hFcont hFsurj
  have hcross (b : Fin 1 × Handle (Index S p)) (a : J.before.spaces.X) :
      F (Sum.inl b) = F (Sum.inr a) ↔ ∃ q, footInc q = b ∧ attach q = a := by
    constructor
    · intro he
      have hx : J.cell b.2 = J.before.final a := by
        change cells b = old a at he
        exact (liftedCell_final J h b).symm.trans
          ((congrArg C.final he).trans (liftedOld_final J h a))
      let f : Foot (Index S p) := ⟨b.2,onlyFoot _ ⟨a,hx.symm⟩⟩
      exact ⟨(b.1,f),rfl,J.before.final_embedding.injective ((J.seam f).symm.trans hx)⟩
    · rintro ⟨q,rfl,rfl⟩
      apply C.final_embedding.injective
      exact (liftedCell_final J h (footInc q)).trans ((J.seam q.2).trans
        (liftedOld_final J h (attach q)).symm)
  let Q := adjunctionHomeomorphOfFibers footInc attach F hFquot hCell hOld hcross
  have hSeam (q : Fin 1 × Foot (Index S p)) : cells (footInc q) = old (attach q) :=
    (hcross (footInc q) (attach q)).2 ⟨q,rfl,rfl⟩
  have hi : Injective C.final := C.final_embedding.injective
  have lowerEq : C.triad.faces.lower = old '' J.before.triad.faces.lower := by
    apply Set.image_injective.mpr hi
    change C.lower = _
    rw [h.lower,Set.image_image]
    change J.before.final '' _ = _
    have he : (fun x => C.final (old x)) = J.before.final := funext (liftedOld_final J h)
    rw [he]
  have upperEq : C.triad.faces.upper = old ''
      (J.before.triad.faces.upper \
        (attach '' {q | ‖q.2.val.2.val‖ < 1})) ∪ cells '' {q | q.2 ∈ FreeFace (Index S p)} := by
    have hattach :
        attach '' {q | ‖q.2.val.2.val‖ < 1} =
          J.foot '' {q : Foot (Index S p) | ‖q.val.2.val‖ < 1} := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.2,hq,rfl⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨(0,q),hq,rfl⟩
    apply Set.image_injective.mpr hi
    rw [image_union,Set.image_image,Set.image_image,hattach]
    change C.upper = _
    rw [h.upper,NativeCutUpperR3]
    congr 1
    · congr 1
      funext x
      exact (liftedOld_final J h x).symm
    · ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨(0,q),hq,liftedCell_final J h (0,q)⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.2,hq,(liftedCell_final J h q).symm⟩
  refine { after := C
           layer := { inclusion := old
                      inclusion_embedding := old.continuous.isClosedEmbedding hOld
                      attach := attach
                      attach_embedding := attach.continuous.isClosedEmbedding
                        (oneCell_injective J.foot_embedding.injective)
                      attach_upper := fun q => J.foot_upper q.2
                      cells := cells
                      cells_embedding := cells.continuous.isClosedEmbedding hCell
                      quotient := Q
                      old_eq := fun _ => rfl
                      cell_eq := fun _ => rfl
                      seam := hSeam
                      lower_eq := lowerEq
                      upper_eq := upperEq }
           foot_eq := fun _ => rfl
           inclusion_eq := liftedOld_final J h
           cell_eq := fun q => liftedCell_final J h (0,q)
           carrier_eq := h.carrier
           retain_side := ?_ }
  intro a ha
  obtain ⟨b,hb,he⟩ := h.side ⟨a,ha,rfl⟩
  have hba : b = old a :=
    hi (he.trans (liftedOld_final J h a).symm)
  exact hba ▸ hb

/-- The only-foot condition is forced by the accepted layer quotient. -/
theorem nativeCutOnlyFoot_of_attached_R3 {J : NativeCutR2 S p}
    (T : CollaredAttachedCutR2 J) : NativeCutOnlyFootR3 J := by
  intro q hq
  obtain ⟨a,ha⟩ := hq
  have hEq : T.layer.cells (0,q) = T.layer.inclusion a :=
    T.after.final_embedding.injective (by rw [T.cell_eq,T.inclusion_eq,ha])
  obtain ⟨f,hf⟩ := layer_cell_intersects_old_only_at_foot T.layer hEq
  have hpair : (0,q) = (f.1,f.2.val) :=
    T.layer.cells_embedding.injective (by rw [T.layer.seam f,hf,hEq])
  have hq' : q = f.2.val := congrArg Prod.snd hpair
  exact hq'.symm ▸ f.2.property

/-- Forget the layer but retain exactly the four ambient marks. -/
theorem sidedAfterMarks_of_attached_R3 {J : NativeCutR2 S p}
    (T : CollaredAttachedCutR2 J) : SidedAfterMarksR3 J T.after := by
  have old_eq : (fun a => T.after.final (T.layer.inclusion a)) = J.before.final :=
    funext T.inclusion_eq
  have cell_eq (q : Fin 1 × Handle (Index S p)) :
      T.after.final (T.layer.cells q) = J.cell q.2 := by
    obtain ⟨j,b⟩ := q
    rw [show j = 0 from Subsingleton.elim _ _,T.cell_eq]
  have foot_eq (q : Fin 1 × Foot (Index S p)) : T.layer.attach q = J.foot q.2 := by
    obtain ⟨j,f⟩ := q
    rw [show j = 0 from Subsingleton.elim _ _,T.foot_eq]
  refine ⟨T.carrier_eq,?_,?_,?_⟩
  · unfold CanonicalPresentationR5.lower
    rw [T.layer.lower_eq, image_image,old_eq]
  · unfold CanonicalPresentationR5.upper NativeCutUpperR3
    rw [T.layer.upper_eq,image_union,image_image,image_image,old_eq]
    have hfoot :
        T.layer.attach '' {q | ‖q.2.val.2.val‖ < 1} =
        J.foot '' {q : Foot (Index S p) | ‖q.val.2.val‖ < 1} := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.2,hq,(foot_eq q).symm⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨(0,q),hq,foot_eq (0,q)⟩
    rw [hfoot]
    congr 1
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.2,hq,(cell_eq q).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(0,q),hq,cell_eq (0,q)⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨T.layer.inclusion a,T.retain_side ha,T.inclusion_eq a⟩

theorem collaredAttachedCut_iff_R3 (J : NativeCutR2 S p) :
    Nonempty (CollaredAttachedCutR2 J) ↔ NativeCutOnlyFootR3 J ∧ SidedAfterSupplyR3 J := by
  constructor
  · rintro ⟨E⟩
    exact ⟨nativeCutOnlyFoot_of_attached_R3 E,E.after,sidedAfterMarks_of_attached_R3 E⟩
  · rintro ⟨hf,C,hC⟩
    exact ⟨collaredAttachedCut_of_sidedAfter_R3 J hf hC⟩

theorem b3aTargetR3_iff_sided_after {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) :
    B3aTargetR3 M ↔
      ∀ p : Crit S, NativeCutOnlyFootR3 (M.cut p) ∧ SidedAfterSupplyR3 (M.cut p) :=
  forall_congr' (fun p => collaredAttachedCut_iff_R3 (M.cut p))

end Poincare4D.H2F
