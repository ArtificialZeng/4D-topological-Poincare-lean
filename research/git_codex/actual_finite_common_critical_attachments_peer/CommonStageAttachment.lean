import CommonCrossingProducer

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open OrderedInteriorSlabs NativeCriticalAttachment TwoCommonCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N} {a c η : ℝ}
namespace CommonCrossing
variable (C : CommonCrossing F c η) (S : CommonStage U g a C.lowerCut)

def beforeHomeo : S.carrier≃ₜC.scales.cut.lowerSet :=
  S.homeo.trans (secondLowerCast C.scales)
def attaching : C.scales.cut.face→S.carrier := (C.beforeHomeo S).symm ∘ C.scales.cut.attaching
abbrev model := AdjunctionSpace C.scales.cut.inclusion (C.attaching S)

def lowerTransport : C.model S≃ₜC.scales.cut.adjunction :=
  adjunctionHomeoOfLowerEquiv C.scales.cut.inclusion C.scales.cut.attaching (C.beforeHomeo S).symm

def stepHomeomorph : C.model S≃ₜSublevelSpace g C.upperCut := (C.lowerTransport S).trans C.homeo

theorem lowerTransport_lower (x : S.carrier) :
    C.lowerTransport S (adjunctionLower (C.attaching S) x)=C.scales.cut.lowerCopy (C.beforeHomeo S x) := rfl

theorem lowerTransport_cell (q : C.scales.cut.cells) :
    C.lowerTransport S (adjunctionCell C.scales.cut.inclusion (C.attaching S) q)=C.scales.cut.cellCopy q := rfl

/-- Endpoint provenance is a real union of old-stage images and every original
new end-cell image. It is not defined using the desired homeomorphism. -/
def stepTrace (Q : Set (CappedCylinder (U:Set P))) (T : Set S.carrier) : Set (C.model S) :=
  adjunctionLower (C.attaching S) '' T ∪
    adjunctionCell C.scales.cut.inclusion (C.attaching S) '' {q | C.scales.cut.allCellMap q∈Q}

theorem step_trace (Q : Set (CappedCylinder (U:Set P))) (T : Set S.carrier)
    (hC : ∀z, (C.homeo z).val∈Q ↔
      (∃x : C.scales.cut.lowerSet, x.val∈Q ∧ z=C.scales.cut.lowerCopy x) ∨
      (∃q : C.scales.cut.cells, C.scales.cut.allCellMap q∈Q ∧ z=C.scales.cut.cellCopy q))
    (hS : ∀z, (S.homeo z).val∈Q ↔ z∈T) (z : C.model S) :
    (C.stepHomeomorph S z).val∈Q ↔ z∈C.stepTrace S Q T := by
  constructor
  · intro hz
    rcases (hC (C.lowerTransport S z)).mp hz with ⟨x,hx,he⟩|⟨q,hq,he⟩
    · let y := (C.beforeHomeo S).symm x
      have hp : (S.homeo y).val=x.val := by
        change ((C.beforeHomeo S) ((C.beforeHomeo S).symm x)).val=x.val
        rw [Homeomorph.apply_symm_apply]
      have hT : y∈T := (hS y).mp (by rw [hp]; exact hx)
      have heq : z=adjunctionLower (C.attaching S) y := by
        apply (C.lowerTransport S).injective
        rw [C.lowerTransport_lower S,show C.beforeHomeo S y=x from (C.beforeHomeo S).apply_symm_apply x]
        exact he
      exact Or.inl ⟨y,hT,heq.symm⟩
    · have heq : z=adjunctionCell C.scales.cut.inclusion (C.attaching S) q := by
        apply (C.lowerTransport S).injective
        rw [C.lowerTransport_cell S]
        exact he
      exact Or.inr ⟨q,hq,heq.symm⟩
  · rintro (⟨x,hx,rfl⟩|⟨q,hq,rfl⟩)
    · apply (hC _).mpr
      exact Or.inl ⟨C.beforeHomeo S x,(hS x).mpr hx,rfl⟩
    · exact (hC _).mpr (Or.inr ⟨q,hq,rfl⟩)

/-- A genuine original all-three-stratum crossing extends an already realized
stage by its complete original quotient and real endpoint provenance. -/
def attach : CommonStage U g a C.upperCut where
  carrier := C.model S
  topology := inferInstance
  homeo := C.stepHomeomorph S
  base := adjunctionLower (C.attaching S) ∘ S.base
  base_continuous := (continuous_adjunctionLower C.scales.cut.inclusion (C.attaching S)).comp S.base_continuous
  bottomTrace := C.stepTrace S (range (bottom (U:Set P))) S.bottomTrace
  topTrace := C.stepTrace S (range (top (U:Set P))) S.topTrace
  ends := fun z => ⟨C.step_trace S _ _ (fun x => (C.ends x).1) (fun x => (S.ends x).1) z,
    C.step_trace S _ _ (fun x => (C.ends x).2) (fun x => (S.ends x).2) z⟩
  depth := min S.depth (c-C.scales.b)
  depth_lt := (min_le_left _ _).trans_lt S.depth_lt
  deep_fixed := by
    intro x hx
    have hs := S.deep_fixed x (hx.trans (min_le_left _ _))
    change (C.homeo (C.scales.cut.lowerCopy (C.beforeHomeo S (S.base x)))).val=x.val
    exact (C.deep _ (by change g (S.homeo (S.base x)).val≤c-C.scales.b; rw [hs]; exact hx.trans (min_le_right _ _))).trans hs

theorem stepHomeomorph_lower (x : S.carrier) :
    C.stepHomeomorph S (adjunctionLower (C.attaching S) x)=C.homeo (C.scales.cut.lowerCopy (C.beforeHomeo S x)) := rfl

theorem stepHomeomorph_cell (q : C.scales.cut.cells) :
    C.stepHomeomorph S (adjunctionCell C.scales.cut.inclusion (C.attaching S) q)=C.homeo (C.scales.cut.cellCopy q) := rfl

theorem attaching_original_point (q : C.scales.cut.face) :
    (C.beforeHomeo S (C.attaching S q)).val=C.scales.cut.allCellMap q.val := by
  change ((C.beforeHomeo S) ((C.beforeHomeo S).symm (C.scales.cut.attaching q))).val=_
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem model_seam (q : C.scales.cut.face) :
    adjunctionLower (i:=C.scales.cut.inclusion) (C.attaching S) (C.attaching S q)=
      adjunctionCell C.scales.cut.inclusion (C.attaching S) (C.scales.cut.inclusion q) :=
  (adjunction_coherence _ _ q).symm
end CommonCrossing
end Poincare4D.FiniteCommonCriticalAttachments
