import H3CornerDeterminants

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient intersectionDerivative)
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
  {M : IntersectionAmbient (T.N i 7)} {O : OrientedSheets M B.d B.a}

abbrev OriginalLevelChart (T : RawMiddle Bc) (i : ℕ) :=
  letI := (T.Nsmooth i 7).charts
  LevelChart (S := T.N i 7)

abbrev hitAt (first second : SheetHit B.d B.a k j) (r : Bool) :=
  if r then second else first

abbrev OriginalHitAdmission (O : OrientedSheets M B.d B.a)
    (_C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool)
    (e : OriginalLevelChart T i) :=
  letI := (T.Nsmooth i 7).charts
  HitAdmission O (hitAt first second r) e

abbrev descEndpoint (C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool) :=
  C.descending.curve (outward r 0)

abbrev ascEndpoint (C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool) :=
  C.ascending.curve (outward (!r) 0)

theorem descEndpoint_read (C : BPairCertificate B first second χd χa ud vd ua va)
    (r : Bool) : χd.e.symm (descEndpoint C r) = (hitAt first second r).x := by
  cases r <;> exact nativeEndpoint C.descending _

theorem ascEndpoint_read (C : BPairCertificate B first second χd χa ud vd ua va)
    (r : Bool) : χa.e.symm (ascEndpoint C r) = (hitAt first second r).y := by
  cases r <;> exact nativeEndpoint C.ascending _

/-- Positivity in the chart orders of the actual three changes. -/
def PositiveOriginalChanges (C : BPairCertificate B first second χd χa ud vd ua va)
    {r : Bool} {e : OriginalLevelChart T i} (H : OriginalHitAdmission O C r e) : Prop :=
  letI := (T.Nsmooth i 7).charts
  0 < realDet H.ambientJacobian ∧
  0 < realDet (H.descJacobian χd (descEndpoint C r)) ∧
  0 < realDet (H.ascJacobian χa (ascEndpoint C r))

theorem originalGerms_of_admission (C : BPairCertificate B first second χd χa ud vd ua va)
    (r : Bool) (e : OriginalLevelChart T i) (H : OriginalHitAdmission O C r e) :
    letI := (T.Nsmooth i 7).charts
    ∃ G : ActualGerms C r, G.chart = e := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  have hg := H.nativeGerms (descEndpoint_read C r) (ascEndpoint_read C r)
  cases r <;> exact hg

theorem originalCorner_of_admission (C : BPairCertificate B first second χd χa ud vd ua va)
    (r : Bool) (e : OriginalLevelChart T i) (H : OriginalHitAdmission O C r e) :
    letI := (T.Nsmooth i 7).charts
    ∃ G : ActualGerms C r, G.chart = e ∧ Nonempty (ActualCorner C r G) := by
  obtain ⟨G, he⟩ := originalGerms_of_admission C r e H
  exact ⟨G, he, actualCorner_at C r G⟩

/-- The derivative of this very corner branch sum factors through the
literal native sheet reads and the two outward source maps. -/
theorem ActualCorner.combined_derivative
    {C : BPairCertificate B first second χd χa ud vd ua va} {r : Bool}
    {G : ActualGerms C r} (N : ActualCorner C r G) :
    letI := (T.Nsmooth i 7).charts
    N.model.derivative.toContinuousLinearMap =
      (readJacobian (G.chart ∘ B.d k ∘ χd.e.symm) (G.chart ∘ B.a j ∘ χa.e.symm)
        (descEndpoint C r) (ascEndpoint C r)).comp
        (N.descSource.derivative.toContinuousLinearMap.prodMap
          N.ascSource.derivative.toContinuousLinearMap) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let d := G.chart ∘ B.d k ∘ χd.e.symm
  let a := G.chart ∘ B.a j ∘ χa.e.symm
  let θ := sourceMap C.descending.curve r
  let φ := sourceMap C.ascending.curve (!r)
  have hθ : θ 0 = descEndpoint C r := by simp [θ, sourceMap]
  have hφ : φ 0 = ascEndpoint C r := by simp [φ, sourceMap]
  have hd : HasFDerivAt d (fderiv ℝ d (descEndpoint C r)) (θ 0) := by
    rw [hθ]
    exact ((G.desc_smooth.contDiffAt (G.desc_open.mem_nhds G.desc_mem)).differentiableAt
      (by simp)).hasFDerivAt
  have ha : HasFDerivAt a (fderiv ℝ a (ascEndpoint C r)) (φ 0) := by
    rw [hφ]
    exact ((G.asc_smooth.contDiffAt (G.asc_open.mem_nhds G.asc_mem)).differentiableAt
      (by simp)).hasFDerivAt
  have h := branchSum_derivative (hd.comp 0 N.descSource.derivative_eq)
    (ha.comp 0 N.ascSource.derivative_eq) (G.chart (cornerValue first second r))
  have he := N.model.derivative_eq.unique h
  rw [he]
  rfl

/-- Exact product formula on the actual corner derivative. The two squared
norms are the arc straightening determinants. -/
theorem ActualCorner.oriented_determinant
    {C : BPairCertificate B first second χd χa ud vd ua va} {r : Bool}
    {G : ActualGerms C r} (N : ActualCorner C r G)
    (H : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C r G.chart) :
    letI := (T.Nsmooth i 7).charts
    realDet N.model.derivative.toContinuousLinearMap =
      realDet (intersectionDerivative (O.D k) (O.A j) (hitAt first second r).x
        (hitAt first second r).y) *
        realDet H.ambientJacobian * realDet (H.descJacobian χd (descEndpoint C r)) *
        realDet (H.ascJacobian χa (ascEndpoint C r)) *
        Complex.normSq (velocity C.descending.curve r) *
        Complex.normSq (velocity C.ascending.curve (!r)) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  rw [N.combined_derivative]
  rw [show ∀ (L : Four →L[ℝ] Four) (d a : ℂ →L[ℝ] ℂ),
      realDet (L.comp (d.prodMap a)) = realDet L * realDet d * realDet a from
    fun L d a => by
      change LinearMap.det (L.toLinearMap.comp
        (d.toLinearMap.prodMap a.toLinearMap)) = _
      rw [LinearMap.det_comp, LinearMap.det_prodMap]
      ring]
  rw [H.determinant (descEndpoint_read C r) (ascEndpoint_read C r),
    sourceGerm_det N.descSource, sourceGerm_det N.ascSource]

theorem ActualCorner.oriented_sign
    {C : BPairCertificate B first second χd χa ud vd ua va} {r : Bool}
    {G : ActualGerms C r} (N : ActualCorner C r G)
    (H : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C r G.chart)
    (h : PositiveOriginalChanges C H) :
    letI := (T.Nsmooth i 7).charts
    detSign (realDet N.model.derivative.toContinuousLinearMap) = O.sign k j (hitAt first second r) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨hK, hD, hA⟩ := h
  rw [N.oriented_determinant H,
    detSign_mul_pos (Complex.normSq_pos.mpr N.ascSource.velocity_ne),
    detSign_mul_pos (Complex.normSq_pos.mpr N.descSource.velocity_ne),
    detSign_mul_pos hA, detSign_mul_pos hD, detSign_mul_pos hK]
  rfl

/-- The labels used in the recorded pair can be read via its dependent events. -/
def sheetEventSign {S : Set (Section10Skeleton.W U)} {κ ι : Type}
    {d : κ → C(Section10Skeleton.Sphere2, S)} {a : ι → C(Section10Skeleton.Sphere2, S)}
    (σ : SignedSheets d a) (h : SheetEvent d a) : ℤ := σ.sign h.1 h.2.1 h.2.2

theorem original_pair_opposite_labels (C : BPairCertificate B first second χd χa ud vd ua va) :
    B.signs.sign k j first = -B.signs.sign k j second := by
  have h : sheetEventSign B.signs (C.pair.event false) =
      -sheetEventSign B.signs (C.pair.event true) := C.pair.opposite
  rw [C.first_eq, C.second_eq] at h
  exact h

theorem original_pair_opposite_r2 (C : BPairCertificate B first second χd χa ud vd ua va)
    (h₀ : B.signs.sign k j first = O.sign k j first)
    (h₁ : B.signs.sign k j second = O.sign k j second) :
    O.sign k j first = -O.sign k j second := by
  rw [← h₀, ← h₁]
  exact original_pair_opposite_labels C

theorem original_pair_opposite_r2_of_same (C : BPairCertificate B first second χd χa ud vd ua va)
    (h : B.signs = O.signed) : O.sign k j first = -O.sign k j second := by
  have hh := original_pair_opposite_labels C
  rw [h] at hh
  exact hh

end Poincare4D.H3.OriginalCorner
