import IteratedAttachmentStages

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.OrderedInteriorSlabs
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeFiniteCluster NativeFiniteClusterFlow NativeCriticalAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v : ℝ} {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

namespace OrderedSlabData
variable (D : OrderedSlabData U g f₀ f₁ u v N F)
  (hg : Continuous g) (hsub : ∀t : ℝ,IsCompact {x | g x≤t})

/-- Nat recursion forms exactly one full sigma-adjunction for each DISTINCT
original critical value. Each regular gap changes the realization, not the
carrier. No crossing or attaching map is a free recursion parameter. -/
def stages : (k : ℕ)→(hk : k≤(ActualValues.criticalValues F).card)→
    RealizedStage U g u (D.sequence.gapStart ⟨k,Nat.lt_succ_of_le hk⟩)
  | 0, _ => (RealizedStage.initial U g u).recast D.sequence.gapStart_zero.symm
  | k+1, hk =>
    let i : ActualValues.valueIndex F := ⟨k,by omega⟩
    let prev := stages k (by omega)
    let before := (prev.transport (D.gap i.castSucc)).recast (D.sequence.gapEnd_castSucc i)
    ((D.sequence.crossing i).attach before hg (hsub _)).recast (D.sequence.gapStart_succ i).symm

/-- The actual previous stage, including its genuine same-g regular transport,
whose inverse transports the original complete face map at value i. -/
def before (i : ActualValues.valueIndex F) : RealizedStage U g u (D.sequence.lowerCut i) :=
  ((D.stages hg hsub i.val i.isLt.le).transport (D.gap i.castSucc)).recast
    (D.sequence.gapEnd_castSucc i)

def attachingAt (i : ActualValues.valueIndex F) :
    (Sigma (D.sequence.crossing i).scales.faceSpace)→(D.before hg hsub i).carrier :=
  (D.sequence.crossing i).attaching (D.before hg hsub i)

theorem attachingAt_point (i : ActualValues.valueIndex F)
    (q : Sigma (D.sequence.crossing i).scales.faceSpace) :
    D.attachingAt hg hsub i q=(D.before hg hsub i).homeo.symm
      ((D.sequence.crossing i).scales.sigmaAttaching q) := rfl

/-- This equality identifies the next carrier as the literal required quotient,
with the transported ORIGINAL face maps, and varying original handle indices. -/
theorem stages_succ_carrier (i : ActualValues.valueIndex F) :
    (D.stages hg hsub (i.val+1) (Nat.succ_le_of_lt i.isLt)).carrier=
      AdjunctionSpace (D.sequence.crossing i).scales.sigmaInclusion (D.attachingAt hg hsub i) := rfl

/-- At every seam the preceding realization sends the transported full face
back to its literal ORIGINAL Morse chart point. -/
theorem attachingAt_original_point (i : ActualValues.valueIndex F)
    (p : (D.sequence.crossing i).scales.index)
    (q : (D.sequence.crossing i).scales.faceSpace p) :
    ((D.before hg hsub i).homeo (D.attachingAt hg hsub i ⟨p,q⟩)).val=
      ((D.sequence.crossing i).scales.chart p).χ
        (modelHandleMap (F.interior.hk p.val) ((D.sequence.crossing i).scales.q p).ε
          ((D.sequence.crossing i).scales.q p).r ((D.sequence.crossing i).scales.inclusion p q)) := by
  rw [D.attachingAt_point,Homeomorph.apply_symm_apply]
  exact (D.sequence.crossing i).scales.sigmaAttaching_point p q

theorem attachingAt_height (i : ActualValues.valueIndex F)
    (p : (D.sequence.crossing i).scales.index)
    (q : (D.sequence.crossing i).scales.faceSpace p) :
    g ((D.before hg hsub i).homeo (D.attachingAt hg hsub i ⟨p,q⟩)).val=D.sequence.lowerCut i := by
  rw [D.attachingAt_point,Homeomorph.apply_symm_apply]
  exact (D.sequence.crossing i).scales.sigmaAttaching_height p q

/-- The defining quotient seam uses the complete original attaching region. -/
theorem stage_seam (i : ActualValues.valueIndex F)
    (q : Sigma (D.sequence.crossing i).scales.faceSpace) :
    adjunctionLower (i:=(D.sequence.crossing i).scales.sigmaInclusion)
      (D.attachingAt hg hsub i) (D.attachingAt hg hsub i q)=
    adjunctionCell (D.sequence.crossing i).scales.sigmaInclusion (D.attachingAt hg hsub i)
      ((D.sequence.crossing i).scales.sigmaInclusion q) :=
  (adjunction_coherence _ _ q).symm

theorem stages_succ_lower (i : ActualValues.valueIndex F) (x : (D.before hg hsub i).carrier) :
    ((D.stages hg hsub (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionLower (D.attachingAt hg hsub i) x)).val=
    ((D.sequence.crossing i).dynamics.flow
      ((D.sequence.crossing i).scales.simultaneousLower hg ((D.before hg hsub i).homeo x),0) 1).1 := rfl

theorem stages_succ_cell (i : ActualValues.valueIndex F)
    (p : (D.sequence.crossing i).scales.index) (q : (D.sequence.crossing i).scales.cellSpace p) :
    ((D.stages hg hsub (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionCell (D.sequence.crossing i).scales.sigmaInclusion (D.attachingAt hg hsub i) ⟨p,q⟩)).val=
    ((D.sequence.crossing i).dynamics.flow
      (handleRoundEmbedding (F.interior.hk p.val) (ActualValues.criticalValue F i)
        ((D.sequence.crossing i).scales.q p).ε ((D.sequence.crossing i).scales.q p).r
        ((D.sequence.crossing i).scales.q p).δ ((D.sequence.crossing i).scales.q p).θ
        ((D.sequence.crossing i).scales.chart p) q,0) 1).1 :=
  (D.sequence.crossing i).stepHomeomorph_cell (D.before hg hsub i) hg (hsub _) p q

/-- The final gap is included: the codomain is the ENTIRE original upper
sublevel. The underlying carrier is the recursively constructed quotient. -/
def terminal : RealizedStage U g u v :=
  ((D.stages hg hsub (ActualValues.criticalValues F).card le_rfl).transport
    (D.gap (Fin.last (ActualValues.criticalValues F).card))).recast D.sequence.gapEnd_last

abbrev model := (D.terminal hg hsub).carrier

def homeomorph : D.model hg hsub ≃ₜ SublevelSpace g v := (D.terminal hg hsub).homeo

def originalLower : SublevelSpace g u→D.model hg hsub := (D.terminal hg hsub).base

theorem continuous_originalLower : Continuous (D.originalLower hg hsub) :=
  (D.terminal hg hsub).base_continuous

theorem homeomorph_ends (z : D.model hg hsub) :
    ((D.homeomorph hg hsub z).val∈range (bottom (U:Set P)) ↔
      ∃x : SublevelSpace g u,x.val∈range (bottom (U:Set P)) ∧ z=D.originalLower hg hsub x) ∧
    ((D.homeomorph hg hsub z).val∈range (top (U:Set P)) ↔
      ∃x : SublevelSpace g u,x.val∈range (top (U:Set P)) ∧ z=D.originalLower hg hsub x) :=
  (D.terminal hg hsub).ends z

theorem inverse_ends (z : SublevelSpace g v) :
    (z.val∈range (bottom (U:Set P)) ↔
      ∃x : SublevelSpace g u,x.val∈range (bottom (U:Set P)) ∧
        (D.homeomorph hg hsub).symm z=D.originalLower hg hsub x) ∧
    (z.val∈range (top (U:Set P)) ↔
      ∃x : SublevelSpace g u,x.val∈range (top (U:Set P)) ∧
        (D.homeomorph hg hsub).symm z=D.originalLower hg hsub x) := by
  simpa using D.homeomorph_ends hg hsub ((D.homeomorph hg hsub).symm z)

theorem deep_fixed (x : SublevelSpace g u) (hx : g x.val≤(D.terminal hg hsub).depth) :
    (D.homeomorph hg hsub (D.originalLower hg hsub x)).val=x.val :=
  (D.terminal hg hsub).deep_fixed x hx

theorem inverse_deep (z : SublevelSpace g v) (hz : g z.val≤(D.terminal hg hsub).depth) :
    ∃hx : g z.val≤u,(D.homeomorph hg hsub).symm z=D.originalLower hg hsub ⟨z.val,hx⟩ := by
  have hx := hz.trans (D.terminal hg hsub).depth_lt.le
  refine ⟨hx,?_⟩
  apply (D.homeomorph hg hsub).injective
  rw [Homeomorph.apply_symm_apply]
  exact (Subtype.ext (D.deep_fixed hg hsub ⟨z.val,hx⟩ hz)).symm

/-- No nonempty fiber is assumed in the construction. With zero values the
carrier is literally the original lower sublevel and the single gap does all
of the transport. -/
theorem model_of_no_values (h : (ActualValues.criticalValues F).card=0) :
    D.model hg hsub=SublevelSpace g u := by
  unfold model terminal
  change (D.stages hg hsub (ActualValues.criticalValues F).card le_rfl).carrier=_
  have hz (k : ℕ) (hk : k≤(ActualValues.criticalValues F).card) (he : k=0) :
      (D.stages hg hsub k hk).carrier=SublevelSpace g u := by
    subst k
    rfl
  exact hz _ _ h

theorem model_nonempty_iff : Nonempty (D.model hg hsub) ↔ Nonempty (SublevelSpace g v) :=
  ⟨fun ⟨x⟩=>⟨D.homeomorph hg hsub x⟩,fun ⟨x⟩=>⟨(D.homeomorph hg hsub).symm x⟩⟩

/-- An actual original critical point witnesses nonvacuity of the entire upper
and hence of the quotient; there is no Nonempty assumption on the lower. -/
theorem model_nonempty_of_value (i : ActualValues.valueIndex F) : Nonempty (D.model hg hsub) := by
  obtain ⟨p,_hp⟩ := ActualValues.value_witness F i
  apply (D.model_nonempty_iff hg hsub).mpr
  exact ⟨⟨p.val,p.property.1.2⟩⟩

end OrderedSlabData

omit [T2Space P] in
/-- Exhaustive pointwise coverage by the ACTUAL equal-value fibers and open
crossing bands. Distinct critical points may have identical values. -/
theorem ClusterSequence.all_original_points_covered (D : ClusterSequence U F)
    (x : CappedCylinder (U:Set P)) (hx : g x∈Icc u v)
    (hc : IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) :
    ∃i : ActualValues.valueIndex F,∃p : LevelCluster U g u v (ActualValues.criticalValue F i),
      p.val.val=x ∧ g x∈Ioo (D.lowerCut i) (D.upperCut i) := by
  obtain ⟨i,hi⟩ := ActualValues.all_critical_values F x hx hc
  refine ⟨i,⟨⟨x,hx,hc⟩,hi⟩,rfl,?_⟩
  rw [hi]
  exact D.cut_value i

end Poincare4D.OrderedInteriorSlabs
