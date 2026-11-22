import R11FCanonicalExitR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {O : H1.H1Output R} {B : BlueprintR21 O}

def originalLiftDomain (F : FlowExportR3 B) (src : Sphere2 → W U) :
    Set (ℝ × Sphere2) := {p | (p.1,src p.2) ∈ F.flow.domain}

/-- Pointwise finite passage past a strict common cut. There is no
continuity requirement on the individual overrun times. -/
structure PointwiseExitBracket (F : FlowExportR3 B) (src : Sphere2 → W U)
    (sgn : ℝ) (target : Set (W U)) where
  levelHeight : ℝ
  trace_height : ContinuousOn (fun p : ℝ × Sphere2 =>
    F.flow.height (F.flow.map p.1 (src p.2))) (originalLiftDomain F src)
  initial_neg : ∀ x, sgn * (F.flow.height (F.flow.map 0 (src x)) - levelHeight) < 0
  cut_read : ∀ t x, (t,src x) ∈ F.flow.domain →
    sgn * (F.flow.height (F.flow.map t (src x)) - levelHeight) = 0 →
    F.flow.map t (src x) ∈ target
  overrun : ∀ x, ∃ d : ℝ, 0 < sgn*d ∧
    (∀ t : unitInterval, (t.val*d,src x) ∈ F.flow.domain) ∧
    0 < sgn * (F.flow.height (F.flow.map d (src x)) - levelHeight)

variable {F : FlowExportR3 B} {src : Sphere2 → W U} {sgn : ℝ} {target : Set (W U)}
    (J : PointwiseExitBracket F src sgn target)

private def PointwiseExitBracket.score (t : ℝ) (x : Sphere2) : ℝ :=
  sgn * (F.flow.height (F.flow.map t (src x)) - J.levelHeight)

private theorem PointwiseExitBracket.continuous_score :
    ContinuousOn (fun p : ℝ × Sphere2 => J.score p.1 p.2) (originalLiftDomain F src) :=
  continuousOn_const.mul (J.trace_height.sub continuousOn_const)

private theorem PointwiseExitBracket.strict_at (x : Sphere2) (d : ℝ) (hd : 0 < sgn*d)
    (dom : ∀ t : unitInterval, (t.val*d,src x) ∈ F.flow.domain)
    (hpos : 0 < J.score d x) :
    StrictMono (fun t : unitInterval => J.score (t.val*d) x) := by
  have reg : src x ∉ criticalSet B := by
    intro h
    have hz := F.critical_fixed _ h 0 (F.domain_zero _)
    have hd' := F.critical_fixed _ h d (by simpa using dom 1)
    have he : J.score 0 x = J.score d x := by
      unfold PointwiseExitBracket.score
      rw [hz,hd']
    exact (not_le_of_gt hpos) (he ▸ (J.initial_neg x).le)
  let L : OriginalSegmentBracket F (fun _ : Sphere2 => src x) sgn ∅ target :=
    { duration := ContinuousMap.const _ d
      direction := fun _ => hd
      segment := fun t _ => dom t
      startRegular := fun _ => reg
      levelHeight := J.levelHeight
      heightContinuous := J.trace_height.comp_continuous
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_const)
        (fun p => dom p.1)
      zero_read := fun t _ => J.cut_read _ x (dom t)
      ends := fun _ _ => ⟨(J.initial_neg x).le,hpos.le⟩ }
  exact (((L.band continuous_const).bracket x).resolve_left (notMem_empty _)).2.2

private theorem goodDomain_open (hsrc : Continuous src) (d : ℝ) :
    IsOpen {x : Sphere2 | ∀ t : unitInterval, (t.val*d,src x) ∈ F.flow.domain} := by
  let f : unitInterval × Sphere2 → ℝ × W U := fun p => (p.1.val*d,src p.2)
  have hf : Continuous f := ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
    (hsrc.comp continuous_snd)
  let bad : Set (unitInterval × Sphere2) := f ⁻¹' F.flow.domainᶜ
  have hb : IsClosed bad := F.flow.domain_open.isClosed_compl.preimage hf
  have hproj : IsClosed (Prod.snd '' bad) := (hb.isCompact.image continuous_snd).isClosed
  convert hproj.isOpen_compl using 1
  ext x
  constructor
  · intro hx h
    obtain ⟨⟨t,y⟩,ht,rfl⟩ := h
    exact ht (hx t)
  · intro hx t
    by_contra ht
    exact hx ⟨(t,x),ht,rfl⟩

private theorem goodWindow_nhds (hsrc : Continuous src) (x : Sphere2) (d : ℝ)
    (dom : ∀ t : unitInterval, (t.val*d,src x) ∈ F.flow.domain)
    (hpos : 0 < J.score d x) :
    {y : Sphere2 | (∀ t : unitInterval, (t.val*d,src y) ∈ F.flow.domain) ∧
      0 < J.score d y} ∈ 𝓝 x := by
  let good := {y : Sphere2 | ∀ t : unitInterval, (t.val*d,src y) ∈ F.flow.domain}
  have hg : good ∈ 𝓝 x := (goodDomain_open (F := F) hsrc d).mem_nhds dom
  have hsc : ContinuousOn (J.score d) good := J.continuous_score.comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun y hy => by change (d,src y) ∈ F.flow.domain; simpa using hy 1)
  have hc := (hsc x dom).continuousAt hg
  have hp := hc.tendsto (isOpen_Ioi.mem_nhds hpos)
  exact (inter_mem hg hp : _)

def PointwiseExitBracket.patch {G : BeltWorld (W U) Sphere2}
    (flow_eq : G.flow = originalTransport F.flow) (height_eq : G.height = F.flow.height)
    (hsrc : Continuous src) (obs : Set (W U)) (s : Sphere2) :
    ExitPatch G src obs target sgn J.levelHeight s := by
  let d := (J.overrun s).choose
  obtain ⟨hd,hdom,hpos⟩ := (J.overrun s).choose_spec
  let waits := Metric.mem_nhds_iff.mp (goodWindow_nhds J hsrc s d hdom hpos)
  let ε := waits.choose
  obtain ⟨hε,hsmall⟩ := waits.choose_spec
  let K := closedBall s (ε/2)
  have hK {x : Sphere2} (hx : x ∈ K) :
      (∀ t : unitInterval, (t.val*d,src x) ∈ F.flow.domain) ∧ 0 < J.score d x :=
    hsmall (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith)))
  have hi : s ∈ interior (ball s (ε/2)) := by
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self (by positivity)
  have hnear : s ∈ interior K := interior_mono ball_subset_closedBall hi
  let T := fun p : unitInterval × K => (p.1.val*d,src p.2.val)
  have hT : Continuous T := ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
    (hsrc.comp (continuous_subtype_val.comp continuous_snd))
  let τ : C(unitInterval × K,W U) :=
    ⟨fun p => F.flow.map (p.1.val*d) (src p.2.val),
      F.flow.continuous.comp_continuous hT (fun p => (hK p.2.property).1 p.1)⟩
  let q : C(unitInterval × K,ℝ) :=
    ⟨fun p => J.score (p.1.val*d) p.2.val,
      J.continuous_score.comp_continuous (((continuous_subtype_val.comp continuous_fst).mul
        continuous_const).prodMk (continuous_subtype_val.comp continuous_snd))
        (fun p => (hK p.2.property).1 p.1)⟩
  let L : ClearingBand G.flow (fun x : K => src x.val) obs target :=
    { duration := ContinuousMap.const _ d
      in_domain := fun t x => by rw [flow_eq]; exact (hK x.property).1 t
      trace := τ
      trace_eq := fun _ _ => by rw [flow_eq]; rfl
      score := q
      section_read := fun t x => J.cut_read _ x.val ((hK x.property).1 t)
      bracket := fun x => Or.inr ⟨by simpa [q,PointwiseExitBracket.score] using (J.initial_neg x.val).le,
        by simpa [q] using (hK x.property).2.le,
        J.strict_at x.val d hd (hK x.property).1 (hK x.property).2⟩ }
  refine ⟨K,isCompact_closedBall _ _,hnear,L,fun _ => hd,?_⟩
  intro t x
  rw [height_eq]
  rfl

section Actual

variable {seed : OriginalRealization U} {C : CanonicalReturns seed} {b : CanonicalBAction C}

def canonicalPlusComparison_of_pointwise
    (H : ∀ i c, PointwiseExitBracket C.joint.flowExport
      (plusSource (canonicalR3World C) b i c) (H3.dir i) (C.h3.toR3.T.M2 i)) :
    CanonicalPlusComparison b :=
  canonicalPlusComparison_of_exitPatches
    { cutHeight := fun i c => (H i c).levelHeight
      initial_neg := fun i c => (H i c).initial_neg
      patch := fun i c => (H i c).patch rfl rfl (((b.Bmove i).map 1).symm.continuous.comp
        ((canonicalR3World C).rawA i c).continuous) (lowerObstacles C.h3.toR3 i) }

def canonicalMinusTransport_of_pointwise
    (H : ∀ i c, PointwiseExitBracket C.joint.flowExport
      (minusSource (canonicalR3World C) b i c) (H3.dir i) (C.h3.toR3.T.M2 i)) :
    CanonicalMinusTransport b :=
  canonicalMinusTransport_of_exitPatches
    { cutHeight := fun i c => (H i c).levelHeight
      patch := fun i c => (H i c).patch rfl rfl (((b.Bmove (i+1)).map 1).continuous.comp
        ((canonicalR3World C).rawD i c).continuous) (upperObstacles C i) }

end Actual

end Poincare4D.R11F.R3
