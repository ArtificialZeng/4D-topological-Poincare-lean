import ClusterAdjunctionGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
namespace ClusterScales
variable (T : ClusterScales U F c)

abbrev sigmaInclusion := FiniteDisjointAdjunction.sigmaInclusion T.inclusion
abbrev sigmaAttaching := FiniteDisjointAdjunction.sigmaAttaching T.attaching
abbrev adjunction := AdjunctionSpace T.sigmaInclusion T.sigmaAttaching
abbrev lowerCopy := adjunctionLower (i:=T.sigmaInclusion) T.sigmaAttaching
abbrev cellCopy := adjunctionCell T.sigmaInclusion T.sigmaAttaching

variable (hg : Continuous g)

def simultaneousLower (x : T.lowerSpace) : CappedCylinder (U:Set P) :=
  let := clusterFintype U F c
  FiniteDisjointAdjunction.patchedLower T.inclusion T.attaching (T.oneHomeomorph hg)
    (S:=T.closedSupport) x

theorem simultaneousLower_local (i : T.index) (x : T.lowerSpace) (hx : x.val∈T.closedSupport i) :
    T.simultaneousLower hg x=morseCapRoundedLowerRound (F.interior.hk i.val) c
      (T.q i).ε (T.q i).r (T.q i).δ (T.q i).θ (T.chart i) x.val := by
  let := clusterFintype U F c
  exact (FiniteDisjointAdjunction.patchedLower_local T.inclusion T.attaching (T.oneHomeomorph hg)
    T.supports_disjoint i x hx).trans (T.one_lower hg i x)

theorem simultaneousLower_outside (x : T.lowerSpace) (hx : ∀i,x.val∉T.closedSupport i) :
    T.simultaneousLower hg x=x.val := by
  let := clusterFintype U F c
  exact FiniteDisjointAdjunction.patchedLower_outside T.inclusion T.attaching (T.oneHomeomorph hg) x hx

omit [T2Space P] in
theorem target_local (i : T.index) (x : CappedCylinder (U:Set P)) (hx : x∈T.closedSupport i) :
    x∈sublevel T.rounded c ↔ x∈sublevel (roundedFunction (T.chart i) (T.q i)) c := by
  change T.rounded x≤c ↔ roundedFunction (T.chart i) (T.q i) x≤c
  rw [T.rounded_local i hx]

omit [T2Space P] in
theorem target_outside (x : CappedCylinder (U:Set P)) (hx : ∀i,x∉T.closedSupport i) :
    x∈sublevel T.rounded c ↔ x∈sublevel g (c-T.b/4) := by
  change T.rounded x≤c ↔ g x≤c-T.b/4
  rw [T.rounded_off_supports hx]
  constructor <;> intro h <;> linarith

/-- The actual entire finite sigma-adjunction, with the original lower set and
all full cells, realized onto the aggregate rounded sublevel. -/
def finiteAttachment (hcompact : IsCompact {x | g x≤c-T.b/4}) :
    T.adjunction ≃ₜ SublevelSpace T.rounded c := by
  let := clusterFintype U F c
  let : CompactSpace T.lowerSpace := isCompact_iff_compactSpace.mp hcompact
  exact FiniteDisjointAdjunction.homeomorph T.inclusion T.attaching (T.oneHomeomorph hg)
    T.supports_disjoint (T.one_lower_outside hg) (T.one_lower_stays hg) (T.one_cell_stays hg)
    T.target_local T.target_outside (fun i=>(T.compact_support i).isClosed)

theorem finiteAttachment_lower (hcompact : IsCompact {x | g x≤c-T.b/4}) (x : T.lowerSpace) :
    (T.finiteAttachment hg hcompact (T.lowerCopy x)).val=T.simultaneousLower hg x := rfl

theorem finiteAttachment_cell (hcompact : IsCompact {x | g x≤c-T.b/4})
    (i : T.index) (d : T.cellSpace i) :
    (T.finiteAttachment hg hcompact (T.cellCopy ⟨i,d⟩)).val=
      handleRoundEmbedding (F.interior.hk i.val) c (T.q i).ε (T.q i).r (T.q i).δ (T.q i).θ
        (T.chart i) d := T.one_cell hg i d

theorem finiteAttachment_seam (hcompact : IsCompact {x | g x≤c-T.b/4})
    (i : T.index) (a : T.faceSpace i) :
    T.finiteAttachment hg hcompact (T.cellCopy ⟨i,T.inclusion i a⟩)=
      T.finiteAttachment hg hcompact (T.lowerCopy (T.attaching i a)) :=
  congrArg (T.finiteAttachment hg hcompact) (adjunction_coherence T.sigmaInclusion T.sigmaAttaching ⟨i,a⟩)

theorem finiteAttachment_protected (hcompact : IsCompact {x | g x≤c-T.b/4})
    (Q : Set (CappedCylinder (U:Set P))) (hQ : Q⊆protectedEnds U F) (z : T.adjunction) :
    (T.finiteAttachment hg hcompact z).val∈Q ↔
      ∃x : T.lowerSpace,x.val∈Q ∧ z=T.lowerCopy x := by
  let := clusterFintype U F c
  exact FiniteDisjointAdjunction.realization_protected T.inclusion T.attaching (T.oneHomeomorph hg)
    T.supports_disjoint (T.one_lower_outside hg) (T.one_lower_stays hg) (T.one_cell_stays hg)
    T.target_local T.target_outside Q (fun i=>(T.support_protected i).mono_right hQ) z

omit [T2Space P] in
theorem sigmaAttaching_point (i : T.index) (a : T.faceSpace i) :
    (T.sigmaAttaching ⟨i,a⟩).val=(T.chart i).χ
      (modelHandleMap (F.interior.hk i.val) (T.q i).ε (T.q i).r (T.inclusion i a)) :=
  roundingAttaching_point (T.chart i) (T.q i) a

omit [T2Space P] in
theorem sigmaAttaching_height (i : T.index) (a : T.faceSpace i) :
    g (T.sigmaAttaching ⟨i,a⟩).val=c-T.b/4 := by
  have h := roundingAttaching_height (T.chart i) (T.q i) a
  exact h.trans (congrArg (fun t=>c-t) (T.scales i).1)

omit [T2Space P] in
theorem cell_full_lower_face (i : T.index) (d : T.cellSpace i) :
    g ((T.chart i).χ (modelHandleMap (F.interior.hk i.val) (T.q i).ε (T.q i).r d))≤c-T.b/4 ↔
      ‖(d.1 : EuclideanSpace ℝ (Fin (F.interior.k i.val)))‖=1 := by
  rw [←(T.scales i).1]
  exact roundingHandle_full_lower_preimage (T.chart i) (T.q i) d


theorem simultaneousLower_deep (x : T.lowerSpace)
    (hx : g x.val≤c-T.b/4-((Real.sqrt T.b/2)^2+T.b/20)/2) :
    T.simultaneousLower hg x=x.val := by
  by_cases h : ∃i,x.val∈T.closedSupport i
  · obtain ⟨i,hi⟩ := h
    rw [T.simultaneousLower_local hg i x hi,←T.one_lower hg i x]
    let q := T.q i
    have hη : q.r^2+q.δ≤2*(((Real.sqrt T.b/2)^2+T.b/20)/2) := by
      dsimp [q]
      rw [(T.scales i).2.1,(T.scales i).2.2.1]
      ring_nf
      exact le_rfl
    have hx' : g x.val≤c-q.ε-((Real.sqrt T.b/2)^2+T.b/20)/2 := by
      dsimp [q]
      rwa [(T.scales i).1]
    exact morseHandleAdjunctionEquivRoundedSublevel_lower_deep (F.interior.hk i.val) c
      q.ε q.r q.δ q.θ q.R₀ q.R₀ q.R₁ (((Real.sqrt T.b/2)^2+T.b/20)/2) (T.chart i)
      q.ε_pos q.δ_pos q.θ_pos q.δ_lt q.θ_lt q.r_pos q.handle_le q.handle_lt
      q.R₀_nonneg q.R₀_lt q.big q.half_bound q.R₀_R₁ q.R₀_nonneg q.big q.outer_bound
      (q.R₁_R₂.le.trans q.R₂_le) hg hη ((T.lowerEquiv i).symm x).property hx'
  · exact T.simultaneousLower_outside hg x (fun i hi=>h ⟨i,hi⟩)

end ClusterScales
end Poincare4D.NativeFiniteCluster
