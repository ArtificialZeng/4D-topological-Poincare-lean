import OneChunkSanity
/-! EXPECTED FAILURE (archived). The variant "the exchanged chunk is a smooth
`CompactTriad` with smooth immersive inclusion" cannot be discharged from the
topological record: the certificate carries no charted smooth structure. -/
noncomputable section
open Set TopologicalSpace Poincare4D Poincare4D.Section10Skeleton Poincare4D.Section10H6
open scoped Manifold ContDiff
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The false-variant port: a smooth triad on the SAME carrier. -/
def SmoothAfterMove (Z : RelTriad U) : Type :=
  {T : CompactTriadInterface.CompactTriad U // T.carrier = Z.carrier}

-- Attempt: reuse the topological certificate as the smooth one.
example (Z : RelTriad U) (c : TopCertificate Z) : SmoothAfterMove Z :=
  ⟨{ carrier := Z.carrier, compact := Z.compact, inclusion_smooth := c.manifold }, rfl⟩
