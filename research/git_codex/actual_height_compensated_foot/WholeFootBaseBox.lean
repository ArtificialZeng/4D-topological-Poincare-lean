import CompensatedFootParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualHeightCompensatedFoot
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart

variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- A compact full disk and a two-sided scalar window in the SAME actual
physical chart. This fixed compact set is selected before the inward collar
or the compensated parameters, avoiding a normal-dependent collar input. -/
structure WholeFootBase {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M→ℝ} {a : ℝ} {S : Set M} (C : CollaredNeatTube T f a S)
    {g : X→ℝ} {ι : M→X} (H : RetainedHalfspaceChart C g ι) (c : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ C.neat.radius
  radius_lt_width : radius < C.width
  width : ℝ
  width_pos : 0 < width
  width_lt_chart : width < H.width
  width_lt_germ : width < C.width
  base : BaseFootBox c width radius → M
  formula : ∀z, base z=H.chart ((z.1:ℝ),(z.2:FootNormal))
  source : ∀z : BaseFootBox c width radius, ((z.1:ℝ),(z.2:FootNormal))∈H.chart.source
  image : ∀z, base z∈D
  closed_embedding : IsClosedEmbedding base
  readout : ∀z, f (base z)=f (T.center (z.1:ℝ))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] in
/-- Internally choose a smaller full normal disk and a fixed compact scalar
window. The selected chart, correction and old normal labels are preserved. -/
theorem exists_whole_foot_base
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M→ℝ} {a : ℝ} {S : Set M} (C : CollaredNeatTube T f a S)
    {g : X→ℝ} {ι : M→X} (H : RetainedHalfspaceChart C g ι)
    (c : ℝ) (hc : c=0 ∨ c=1) : Nonempty (WholeFootBase C H c) := by
  let r : ℝ := min C.neat.radius (C.width/2)
  have hr : 0<r := lt_min C.neat.radius_pos (half_pos C.width_pos)
  have hrC : r≤C.neat.radius := min_le_left _ _
  have hrw : r<C.width := (min_le_right _ _).trans_lt (half_lt_self C.width_pos)
  let d : ℝ := min H.width C.width / 2
  have hd : 0<d := half_pos (lt_min H.width_pos C.width_pos)
  have hdH : d<H.width :=
    (half_lt_self (lt_min H.width_pos C.width_pos)).trans_le (min_le_left _ _)
  have hdC : d<C.width :=
    (half_lt_self (lt_min H.width_pos C.width_pos)).trans_le (min_le_right _ _)
  have hz (z : BaseFootBox c d r) : |(z.1:ℝ)-c|≤d := by
    apply abs_le.mpr
    constructor <;> linarith [z.1.property.1,z.1.property.2]
  have hv (z : BaseFootBox c d r) : ‖(z.2:FootNormal)‖≤r := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using z.2.property
  have hs (z : BaseFootBox c d r) :
      ((z.1:ℝ),(z.2:FootNormal))∈H.chart.source ∧
        H.chart ((z.1:ℝ),(z.2:FootNormal))∈D := by
    rcases hc with rfl|rfl
    · have h := H.initial _ _ ((hv z).trans hrC)
        (by simpa using (hz z).trans_lt hdH)
      exact ⟨h.1,h.2.1⟩
    · have h := H.terminal _ _ ((hv z).trans hrC) ((hz z).trans_lt hdH)
      exact ⟨h.1,h.2.1⟩
  let b : BaseFootBox c d r→M := fun z => H.chart ((z.1:ℝ),(z.2:FootNormal))
  have hb : Continuous b := H.chart.toOpenPartialHomeomorph.continuousOn.comp_continuous
    (by fun_prop) (fun z => (hs z).1)
  have hib : Injective b := by
    intro z z' heq
    have he := H.chart.toOpenPartialHomeomorph.injOn (hs z).1 (hs z').1 heq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he))
  refine ⟨⟨r,hr,hrC,hrw,d,hd,hdH,hdC,b,fun _ => rfl,
    fun z => (hs z).1,fun z => (hs z).2,hb.isClosedEmbedding hib,?_⟩⟩
  intro z
  change f (H.chart ((z.1:ℝ),(z.2:FootNormal)))=f (T.center (z.1:ℝ))
  rw [H.formula]
  rcases hc with rfl|rfl
  · exact ((C.readout _ _ ((hv z).trans hrw.le)).1
      (by simpa using (hz z).trans_lt hdC)).2
  · exact ((C.readout _ _ ((hv z).trans hrw.le)).2
      ((hz z).trans_lt hdC)).2

end Poincare4D.ActualHeightCompensatedFoot
