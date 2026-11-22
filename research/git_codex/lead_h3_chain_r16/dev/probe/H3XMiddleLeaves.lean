import H3XStatementsR5

/-! The raw middle and its A-leaves are carried at one fixed anchored input. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

-- F:3822–3825. The composed interval itself must be in the local domain.
def alongFlow_compose {X : Type} [TopologicalSpace X] {g₀ g₁ g₂ : X → W U}
    {Φ : ThreadingContract.LocalMorseFlow R}
    (f : AlongFlow Φ g₀ g₁) (g : AlongFlow Φ g₁ g₂)
    (h : ∀ t : unitInterval, ∀ x, ((t : ℝ) * (g.time x + f.time x), g₀ x) ∈ Φ.domain) :
    AlongFlow Φ g₀ g₂ where
  time := g.time + f.time
  segment := h
  arrive x := by
    have hf : (f.time x, g₀ x) ∈ Φ.domain := by simpa using f.segment 1 x
    have hg : (g.time x, Φ.map (f.time x) (g₀ x)) ∈ Φ.domain := by
      simpa [← f.arrive] using g.segment 1 x
    have ht : (g.time x + f.time x, g₀ x) ∈ Φ.domain := by simpa using h 1 x
    change g₂ x = Φ.map (g.time x + f.time x) (g₀ x)
    rw [Φ.add _ _ _ hf hg ht, ← f.arrive]
    exact g.arrive x

variable {T : RawMiddle B.core}

/-- A6, F:3821–3833. This keeps the surgery source and all tracks explicit.
The last fields certify the composed tracks on the same flow. -/
structure MiddleProvenanceLeaves (F : FlowExportR3 B) (a : H3aCertificateR3 T) : Prop where
  surgery : ∀ i, KIsSurgery (a.ksrc i)
  Kflow : ∀ i, Nonempty (KFlow F.flow (a.ksrc i))
  Xflow : ∀ i, Nonempty (XFlow F.flow T a.minus i)
  direct : ∀ i, Nonempty (DirectFlowR3 F.flow a i)
  signed : ∀ i, (a.xsys i).orient.Agrees (T.unverifiedCoefficients i)

/-- A1, A3–A8. Supply the selected levels and towers once. A2 is a
geometric input to the B-system supplier and is not assumed to be proved here. -/
def middleCertificate (L : SlabLevelsR2 T) (b : ∀ i, BSystemR2 T L i)
    (k : ∀ i, KSourceR2 (b i)) (m : MinusThreads T)
    (x : ∀ i, XCertificateR2 T m i) (off : ∀ i, XDisjointR3 T m i) :
    H3aCertificateR3 T :=
  ⟨L, b, k, m, x, off⟩

theorem middleProvenance_of_named (F : FlowExportR3 B) (a : H3aCertificateR3 T)
    (A : MiddleProvenanceLeaves F a) :
    G0middleR3 F.flow T a :=
  ⟨A.surgery, A.Kflow, A.Xflow, A.direct, A.signed⟩

#print axioms alongFlow_compose
#print axioms middleProvenance_of_named
end Poincare4D.H3X
