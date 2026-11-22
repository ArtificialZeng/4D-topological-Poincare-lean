import H3XPassPresentation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 Matrix
open Thm51Rows34.R2 (ImmersedSurface TransverseAt intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core}

structure PassBasis (T : RawMiddle B.core) where
  basis : ∀ i, (DIndex (B := B) i → ℤ) ≃ₗ[ℤ] (DIndex (B := B) i → ℤ)
  matching : ∀ i, DIndex (B := B) i ≃ AIndex T i
  delta : ∀ i (v : DIndex (B := B) i → ℤ) α,
    (T.unverifiedCoefficients i).intersectionMap (basis i v) α = v ((matching i).symm α)

def passBasis_of_nonsingular (hn : AugmentedNonsingular T) : PassBasis T := by
  let normal := passNormalForm_of_nonsingular hn
  choose f m hm using normal
  exact ⟨f, m, hm⟩

abbrev PresentationFamily (f : PassBasis T) :=
  ∀ i, PassPresentation (B := B) i (f.basis i).toLinearMap.toMatrix'

theorem presentationFamily_of_steps (f : PassBasis T)
    (steps : ∀ i, PassStepLeaves (B := B) i) : Nonempty (PresentationFamily f) := by
  exact ⟨fun i => (c3_of_step_leaves i (f.basis i) (steps i)).some⟩

private def passDescending {f : PassBasis T} (S : PresentationFamily f)
    (i : ℕ) (k : DIndex (B := B) i) : C(Sphere2, T.M2 i) :=
  (inc (S i).passed.middle (T.M2 i)
      (fun _ h => T.M1inM2 i ((T.Xsystem i).middle_in ((S i).middle_eq ▸ h)))).comp
    ((S i).passed.descending (Fin.cast (S i).three_eq.symm k))

def normalizePresentation (f : PassBasis T) (S : PresentationFamily f) :
    PassNormalization T where
  basis := f.basis
  matching := f.matching
  delta := f.delta
  descending := passDescending S
  embedded i k := by
    apply Continuous.isClosedEmbedding (passDescending S i k).continuous
    intro x y h
    let k' := Fin.cast (S i).three_eq.symm k
    have he := congrArg (fun z : T.M2 i => z.val) h
    change ((S i).passed.descending k' x).val = ((S i).passed.descending k' y).val at he
    exact ((S i).passed.descending_emb k').injective (Subtype.ext he)

variable {a : H3aCertificateR3 T} {N : PassNormalization T}

/-- C4, F:3841–3843. Signed transverse intersections on the actual passed
sheets. The column count is on literal sheet parameters. -/
structure PostPassGeometry (a : H3aCertificateR3 T) (N : PassNormalization T) where
  passedD : ∀ i k, ImmersedSurface (a.xsys i).orient.ambient (N.descending i k)
  passedD_regular : ∀ i k x, x ∈ (passedD i k).source.regular
  finite : ∀ i k α, Fintype (SheetIntersection N i k α)
  on_main : ∀ i k α (p : SheetIntersection N i k α), p.ap ∈ (T.Xsystem i).mainSection α
  oriented : ∀ i k α (p : SheetIntersection N i k α),
    TransverseAt (passedD i k) ((a.xsys i).orient.A α) p.d p.ap
  standard : ∀ i k, SheetIntersection N i k (N.matching i k)
  standard_positive : ∀ i k,
    intersectionSign (passedD i k) ((a.xsys i).orient.A (N.matching i k))
      (standard i k).d (standard i k).ap = 1
  chart : ∀ i k α (p : SheetIntersection N i k α),
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (Subtype.val '' range (ascending T i α)) (Subtype.val '' range (N.descending i k))
      (N.descending i k p.d).val)
  count_delta : ∀ i k α,
    letI := finite i k α
    (∑ p : SheetIntersection N i k α,
      intersectionSign (passedD i k) ((a.xsys i).orient.A α) p.d p.ap) =
      if k = (N.matching i).symm α then 1 else 0

def PostPassGeometry.configuration (G : PostPassGeometry a N) :
    PostPassConfiguration N where
  finite := G.finite
  sign i k α p := intersectionSign (G.passedD i k) ((a.xsys i).orient.A α) p.d p.ap
  sign_unit i k α p := by unfold intersectionSign; split <;> simp
  on_main := G.on_main
  standard := G.standard
  standard_positive := G.standard_positive
  coefficient_comparison i v α := by
    rw [N.delta]
    simp_rw [G.count_delta, mul_ite, mul_one, mul_zero]
    simp

def passCertificate (F : FlowExportR3 B) (a : H3aCertificateR3 T)
    (f : PassBasis T) (S : PresentationFamily f)
    (G : PostPassGeometry a (normalizePresentation f S)) :
    HandlePassCertificateR2 (a.toR2 F.flow) (normalizePresentation f S) G.configuration where
  passed i := (S i).passed
  passedExport i := (S i).presentationExport
  three_eq i := (S i).three_eq
  two_eq i := (S i).two_eq
  middle_eq i := (S i).middle_eq
  ascending_eq i := (S i).ascending_eq
  descending_eq i k s := by
    change ((S i).passed.descending k s).val =
      ((S i).passed.descending (Fin.cast (S i).three_eq.symm (Fin.cast (S i).three_eq k)) s).val
    simp
  boundary_eq i v j := by
    have h := (S i).boundary_eq v j
    rw [LinearMap.toMatrix'_mulVec] at h
    change (S i).passed.boundary (fun k => v (Fin.cast (S i).three_eq k)) j =
      (B.core.raw.Xhandles i).boundary ((f.basis i).toLinearMap v) (Fin.cast (S i).two_eq j)
    exact h
  transverse := G.chart
  passedD := G.passedD
  passedD_regular := G.passedD_regular

theorem g0pass_of_geometry (F : FlowExportR3 B) (a : H3aCertificateR3 T)
    (f : PassBasis T) (S : PresentationFamily f)
    (G : PostPassGeometry a (normalizePresentation f S)) :
    G0pass (a.toR2 F.flow) (normalizePresentation f S) G.configuration
      (passCertificate F a f S G) :=
  fun i k α p => ⟨G.oriented i k α p, rfl⟩

#print axioms presentationFamily_of_steps
#print axioms normalizePresentation
#print axioms passCertificate
#print axioms g0pass_of_geometry
end Poincare4D.H3X
