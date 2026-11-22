import H3OriginalCornersRaw
import H3CornerSource
import H3CornerChart

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalCorner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

theorem original_source_corners (C : BPairCertificate B first second χd χa ud vd ua va) :
    Nonempty (SourceGerm C.descending false × SourceGerm C.ascending true) ∧
    Nonempty (SourceGerm C.descending true × SourceGerm C.ascending false) := by
  obtain ⟨d₀⟩ := sourceTarget_holds _ _ _ _ _ C.descending false
  obtain ⟨a₀⟩ := sourceTarget_holds _ _ _ _ _ C.ascending true
  obtain ⟨d₁⟩ := sourceTarget_holds _ _ _ _ _ C.descending true
  obtain ⟨a₁⟩ := sourceTarget_holds _ _ _ _ _ C.ascending false
  exact ⟨⟨d₀, a₀⟩, ⟨d₁, a₁⟩⟩

private theorem desc_center (C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool) :
    (B.d k ∘ nativeRead χd C.descending.curve r) 0 = cornerValue first second r := by
  have h := nativeRead_axis C.descending r 0
  cases r
  · simpa [cornerValue, C.descending.start] using congrArg (B.d k) h
  · simpa [cornerValue, C.descending.finish] using congrArg (B.d k) h

private theorem asc_center (C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool) :
    (B.a j ∘ nativeRead χa C.ascending.curve (!r)) 0 = cornerValue first second r := by
  have h := nativeRead_axis C.ascending (!r) 0
  cases r
  · calc
      _ = B.a j first.y := by simpa [C.ascending.finish] using congrArg (B.a j) h
      _ = _ := first.equal.symm
  · calc
      _ = B.a j second.y := by simpa [C.ascending.start] using congrArg (B.a j) h
      _ = _ := second.equal.symm

theorem actualCorner_at (C : BPairCertificate B first second χd χa ud vd ua va)
    (r : Bool) (G : ActualGerms C r) : Nonempty (ActualCorner C r G) := by
  letI := (T.Nsmooth i 7).charts
  obtain ⟨D⟩ := sourceTarget_holds _ _ _ _ _ C.descending r
  obtain ⟨A⟩ := sourceTarget_holds _ _ _ _ _ C.ascending (!r)
  let θD := sourceMap C.descending.curve r
  let θA := sourceMap C.ascending.curve (!r)
  have hD0 : θD 0 = C.descending.curve (outward r 0) := by simp [θD, sourceMap]
  have hA0 : θA 0 = C.ascending.curve (outward (!r) 0) := by simp [θA, sourceMap]
  let G' := G.pullback θD θA (sourceMap_smooth _ (curve_smooth C.descending) r)
    (sourceMap_smooth _ (curve_smooth C.ascending) (!r)) hD0 hA0 D.derivative_eq A.derivative_eq
  obtain ⟨M⟩ : Nonempty (ActualModel C r G) := cornerChart_exists
    ((B.d k).continuous.comp (nativeRead_continuous C.descending r))
    ((B.a j).continuous.comp (nativeRead_continuous C.ascending (!r)))
    (desc_center C r) (asc_center C r) G'
  have hk : C.pair.k = k := congrArg Sigma.fst C.first_eq
  have hj : C.pair.j = j := congrArg (fun h : SheetEvent B.d B.a => h.2.1) C.first_eq
  refine ⟨⟨D, A, M, ?_, ?_, ?_⟩⟩
  · cases r
    · exact C.first_eq
    · exact C.second_eq
  · intro s hs
    have hs' : (s.val : ℂ) ∈ ball 0 M.radius := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg s.property.1] using hs
    rw [M.desc_axis _ hs']
    change B.d k (nativeRead χd C.descending.curve r (s.val : ℂ)) = _
    rw [nativeRead_axis C.descending, C.circle.interval_read]
    rw [show physicalLoop C.pair (descHalf (outwardParam r s)) =
      B.d C.pair.k (C.pair.dArc (outwardParam r s)) from C.circle.d_half _]
    rw [hk, C.dArc_eq]
  · intro t ht
    have ht' : (t.val : ℂ) ∈ ball 0 M.radius := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg t.property.1] using ht
    rw [M.asc_axis _ ht']
    change B.a j (nativeRead χa C.ascending.curve (!r) (t.val : ℂ)) = _
    rw [nativeRead_axis C.ascending, C.circle.interval_read]
    rw [show physicalLoop C.pair (ascHalf (outwardParam (!r) t)) =
      B.a C.pair.j (C.pair.aArc (outwardParam (!r) t)) from C.circle.a_half _]
    rw [hj, C.aArc_eq]

theorem actualCornerTarget_holds : actualCornerTarget (B := B) (first := first) (second := second)
    (χd := χd) (χa := χa) (ud := ud) (vd := vd) (ua := ua) (va := va) := by
  intro C G₀ G₁
  obtain ⟨M₀⟩ := actualCorner_at C false G₀
  obtain ⟨M₁⟩ := actualCorner_at C true G₁
  exact ⟨M₀, M₁⟩

end Poincare4D.H3.OriginalCorner
