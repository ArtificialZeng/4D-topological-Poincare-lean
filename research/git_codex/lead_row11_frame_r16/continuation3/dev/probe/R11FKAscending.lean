import R11FRegularSheetGerm
import R11FOpenComparison

noncomputable section

namespace Poincare4D.R11F

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval Topology
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge H3
open ManifoldRelativeImmersion (JFour)
open Thm51Rows34.R2 (sheetCoordinates)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed) (i : ℕ)

private abbrev XLevel := C.h3.toR3.T.M2 i
private abbrev XSystem := C.h3.toR3.T.Xsystem i
private abbrev XOrient := (C.h3.toR3.a.xsys i).orient

/-- The source of a K column is its exact connected component throughout
the argument. The ambient chart restriction reads the full pushed carrier. -/
theorem canonicalX_ascending_isEmbedding (a : AIndex C.h3.toR3.T i) :
    IsEmbedding (ascending C.h3.toR3.T i a) := by
  let T := C.h3.toR3.T
  have incl : IsEmbedding (inc (T.M1 i) (T.M2 i) (T.M1inM2 i)) := by
    apply IsEmbedding.of_comp (g := (Subtype.val : T.M2 i → W U))
      (inc (T.M1 i) (T.M2 i) (T.M1inM2 i)).continuous continuous_subtype_val
    exact IsEmbedding.subtypeVal
  apply incl.comp
  cases a with
  | inl k =>
    let B := C.blueprint.core.raw.Xhandles i
    let f := inc B.middle (T.M1 i) (T.Xsystem i).middle_in
    have hf : IsEmbedding f := by
      apply IsEmbedding.of_comp (g := (Subtype.val : T.M1 i → W U)) f.continuous continuous_subtype_val
      exact IsEmbedding.subtypeVal
    exact hf.comp (B.ascending_emb k).isEmbedding
  | inr a =>
    cases a with
    | inl k => exact (C.h3.toR3.a.xsys i).pushPlus_embedding.comp IsEmbedding.subtypeVal
    | inr k => exact (C.h3.toR3.a.xsys i).pushMinus_embedding.comp IsEmbedding.subtypeVal

/-- The original normalization regular locus and interior of the literal
four-level suffice. Main-section membership is a producer of the first fact. -/
def XRegularInteriorAt (a : AIndex C.h3.toR3.T i) (v : (XSystem C i).domain a) : Prop :=
  letI : ChartedSpace (EuclideanHalfSpace 4) (XLevel C i) := (C.h3.toR3.T.M2smooth i).charts
  v ∈ ((XOrient C i).A a).source.regular ∧ JFour.IsInteriorPoint (ascending C.h3.toR3.T i a v)

theorem canonicalX_germ_of_regular_interior (a : AIndex C.h3.toR3.T i)
    (v : (XSystem C i).domain a) (hv : XRegularInteriorAt C i a v) :
    Nonempty (SingleSheetGerm _ (range (ascending C.h3.toR3.T i a))
      (ascending C.h3.toR3.T i a v)) := by
  letI : ChartedSpace (EuclideanHalfSpace 4) (XLevel C i) := (C.h3.toR3.T.M2smooth i).charts
  let O := XOrient C i
  let G := O.A a
  let M := O.ambient
  let f := ascending C.h3.toR3.T i a
  let B := G.source.chart v
  let A := M.charts.chart (M.into (f v))
  have hB : v ∈ B.source := G.source.mem_source v hv.1
  have hA : M.into (f v) ∈ A.source := M.charts.mem_source _ (G.image_regular v hv.1)
  obtain ⟨E,hE,hread⟩ := actualOpenComparison M.into M.embedding A (f v) hv.2 hA
  let V := B.target ∩ (f ∘ B.symm) ⁻¹' E.source
  have hV : IsOpen V :=
    (f.continuous.comp_continuousOn B.symm.continuousOn).isOpen_inter_preimage
      B.open_target E.open_source
  have hvV : B v ∈ V := by
    refine ⟨B.map_source hB,?_⟩
    change f (B.symm (B v)) ∈ E.source
    rwa [B.left_inv hB]
  have heq : (E ∘ f ∘ B.symm) =ᶠ[𝓝 (B v)] (A ∘ M.into ∘ f ∘ B.symm) :=
    Filter.mem_of_superset (hV.mem_nhds hvV) (fun _ hu => hread _ hu.2)
  have hs : ContDiffAt ℝ ∞ (A ∘ M.into ∘ f ∘ B.symm) (B v) :=
    G.smooth v hv.1
  have hr : Injective (fderiv ℝ (A ∘ M.into ∘ f ∘ B.symm) (B v)) :=
    G.rank_two v hv.1
  have hd : fderiv ℝ (E ∘ f ∘ B.symm) (B v) =
      fderiv ℝ (A ∘ M.into ∘ f ∘ B.symm) (B v) := heq.fderiv_eq
  apply singleSheetGerm_of_regularEmbedding f (canonicalX_ascending_isEmbedding C i a)
    v B E hB hE (hs.congr_of_eventuallyEq heq)
  rw [hd]
  exact hr

theorem canonicalX_regular_of_mainSection (a : AIndex C.h3.toR3.T i)
    (v : (XSystem C i).domain a) (hmain : v ∈ (XSystem C i).mainSection a)
    (hint : letI : ChartedSpace (EuclideanHalfSpace 4) (XLevel C i) :=
        (C.h3.toR3.T.M2smooth i).charts
      JFour.IsInteriorPoint (ascending C.h3.toR3.T i a v)) :
    XRegularInteriorAt C i a v :=
  ⟨(XOrient C i).A_regular a v hmain,hint⟩

def XAscendingRegularInteriorLeaf (j : C.XIndex i) : Prop :=
  ∀ t : unitInterval, 0 < t.val → t.val < 1 →
    XRegularInteriorAt C i (C.xPair i j).a ((C.xPair i j).aArc t)

theorem canonicalX_germ_at_of_regular_interior (j : C.XIndex i) (t : unitInterval)
    (h : XRegularInteriorAt C i (C.xPair i j).a ((C.xPair i j).aArc t)) :
    XAscendingGermAt C i j t := by
  have he : (C.xRead i j).loop (secondHalf t) = C.xA i j ((C.xPair i j).aArc t) := by
    have hp : secondHalf t = ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩ :=
      Subtype.ext (by change (1+t.val)/2 = _; rw [add_comm 1 t.val])
    rw [hp]
    exact (C.h3.toR3.X.attachment i j).a_half t
  change Nonempty (SingleSheetGerm _ (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t)))
  rw [he]
  exact canonicalX_germ_of_regular_interior C i (C.xPair i j).a ((C.xPair i j).aArc t)
    h

theorem canonicalX_middle_germs_of_regular_interior (j : C.XIndex i)
    (h : XAscendingRegularInteriorLeaf C i j) :
    XMiddleAscendingGerms C i j :=
  (canonicalX_open_germs_iff_middle C i j).mp
    (fun t h₀ h₁ => canonicalX_germ_at_of_regular_interior C i j t (h t h₀ h₁))

/-- Regularity and actual level interior are needed only where the two
specific endpoint charts do not already supply the germ. -/
def XMiddleRegularInteriorLeaf (j : C.XIndex i) : Prop :=
  ∃ (E₀ : EndpointRead _ (range (C.xD i j)) (range (C.xA i j)) (C.xFirst i j))
    (E₁ : EndpointRead _ (range (C.xD i j)) (range (C.xA i j)) (C.xSecond i j)),
    ∀ t : unitInterval, 0 < t.val → t.val < 1 →
      C.xA i j ((C.xPair i j).aArc t) ∉ E₀.chart.source →
      C.xA i j ((C.xPair i j).aArc t) ∉ E₁.chart.source →
      XRegularInteriorAt C i (C.xPair i j).a ((C.xPair i j).aArc t)

theorem canonicalX_middle_germs_of_middle_regular_interior (j : C.XIndex i)
    (h : XMiddleRegularInteriorLeaf C i j) :
    XMiddleAscendingGerms C i j := by
  obtain ⟨E₀,E₁,ht⟩ := h
  exact ⟨E₀,E₁,fun t h₀ h₁ hn₀ hn₁ =>
    canonicalX_germ_at_of_regular_interior C i j t (ht t h₀ h₁ hn₀ hn₁)⟩

end Poincare4D.R11F
