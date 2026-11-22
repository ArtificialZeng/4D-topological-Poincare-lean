import H3XMarkedSlideTransport

/-! The endpoint equalities use the actual oriented derivatives at the
two matched hit pairs. On the parallel cap the source derivative read
is multiplied by the requested ± orientation. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 Matrix
open Thm51Rows34.R2 (intersectionDerivative)

structure NativeHitDetTrack (source target : ℝ) where
  det : ℝ → ℝ
  continuous : ContinuousOn det (Icc (0 : ℝ) 1)
  nonzero : ∀ t ∈ Icc (0 : ℝ) 1, det t ≠ 0
  source_eq : det 0 = source
  target_eq : det 1 = target

private def normalSign (u : ℝ) : ℤ := if 0 < u then 1 else -1

private def NativeHitDetTrack.toSigned {x y : ℝ} (D : NativeHitDetTrack x y)
    {s t : ℤ} (hs : s = normalSign x) (ht : t = normalSign y) :
    HitDeterminantTrack s t where
  det := D.det
  continuous := D.continuous
  nonzero := D.nonzero
  source_eq := by rw [D.source_eq]; exact hs
  target_eq := by rw [D.target_eq]; exact ht

private theorem normalSign_mul_unit (c : ℤ) (hc : c = 1 ∨ c = -1)
    (x : ℝ) (hx : x ≠ 0) : normalSign ((c : ℝ) * x) = c * normalSign x := by
  rcases hc with rfl | rfl
  · simp
  · rcases lt_or_gt_of_ne hx with hn | hp
    · have hn' : ¬ 0 < x := not_lt_of_ge hn.le
      have hp' : 0 < -x := neg_pos.mpr hn
      simp [normalSign,hn',hp']
    · have hn' : ¬ 0 < -x := by linarith
      simp [normalSign,hn',hp]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {a : H3aCertificateR3 T} {i : ℕ} {M : DMatrix (B := B) i}
  {S : PassPresentation (B := B) i M}
  {e : TransvectionStruct (DIndex (B := B) i) ℤ}
  {G : MarkedBeltPatch S e} {E : GluedBeltExport G}

def beltIntersectionDet (H : OrientedBeltHits a S)
    (k : DIndex (B := B) i) (α : AIndex T i) (p : ActualBeltHit S k α) : ℝ :=
  (intersectionDerivative (H.D k) ((a.xsys i).orient.A α) p.d p.ap).toLinearMap.det

private theorem sign_at_actual_det (H : OrientedBeltHits a S)
    (k : DIndex (B := B) i) (α : AIndex T i) (p : ActualBeltHit S k α) :
    H.table.sign k α p = normalSign (beltIntersectionDet H k α p) := rfl

/-- Exact endpoint determinants on the one chosen native re-export. -/
structure NativeMarkedOrientationRead (H : OrientedBeltHits a S)
    (V : MarkedSlidePhysicalRead E a) where
  other_track : ∀ k (hk : k ≠ e.j) α p,
    NativeHitDetTrack (beltIntersectionDet H k α (V.other k hk α p))
      (beltIntersectionDet V.hits k α p)
  moved_track : ∀ α p,
    NativeHitDetTrack
      (Sum.elim (beltIntersectionDet H e.j α)
        (fun q => (e.c : ℝ) * beltIntersectionDet H e.i α q) (V.moved α p))
      (beltIntersectionDet V.hits e.j α p)

def NativeMarkedOrientationRead.toSigned {H : OrientedBeltHits a S}
    {V : MarkedSlidePhysicalRead E a} (O₀ : NativeMarkedOrientationRead H V)
    (unit : e.c = 1 ∨ e.c = -1) : MarkedSlideOrientationRead H V where
  other_track k hk α p :=
    (O₀.other_track k hk α p).toSigned (sign_at_actual_det H k α _) (sign_at_actual_det V.hits k α p)
  moved_track α p := by
    let d := O₀.moved_track α p
    refine d.toSigned ?_ (sign_at_actual_det V.hits e.j α p)
    rcases h : V.moved α p with q | q
    · change H.table.sign e.j α q = normalSign (beltIntersectionDet H e.j α q)
      exact sign_at_actual_det H e.j α q
    · have hd := d.nonzero 0 (by norm_num)
      rw [d.source_eq, h] at hd
      have hn : beltIntersectionDet H e.i α q ≠ 0 := fun hz => hd (by simp [hz])
      change e.c * H.table.sign e.i α q =
        normalSign ((e.c : ℝ) * beltIntersectionDet H e.i α q)
      rw [sign_at_actual_det H e.i α q]
      exact (normalSign_mul_unit e.c unit _ hn).symm

#print axioms beltIntersectionDet
#print axioms NativeMarkedOrientationRead.toSigned
end Poincare4D.H3X
