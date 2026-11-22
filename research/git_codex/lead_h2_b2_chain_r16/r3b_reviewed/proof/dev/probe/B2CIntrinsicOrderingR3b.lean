import B2CIntrinsicCutoffAssemblyR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

variable (A : AdmissibleInputR3 D)

/-- The only end data used by intrinsic gluing. The middle-band
support remains in the carrier. -/
def B2CIntrinsicEndSupplyR3b :=
  ∀ (S : AdmissibleState A) (p q : W U) (J : B2CIntrinsicPairWindowR3b S p q),
    B2CIntrinsicPhysicalEndsR3b J

/-- The remaining local geometric producer. It chooses the quantitative
chart radii and an intrinsic general-position perturbation with separated
section footprints. Compact chart and background input is already proved. -/
def B2CIntrinsicSeparationSupplyR3b : Prop :=
  ∀ (S : AdmissibleState A), InjOn S.val.f (Crit S.val) →
    ∀ p q, (p,q) ∈ B2CInversions S.val →
      (∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) →
      ∀ J : B2CIntrinsicPairWindowR3b S p q, Nonempty (B2CIntrinsicChartBackgroundR3b J) →
      ∃ (G : B2CIntrinsicChartBackgroundR3b J) (E : B2CIntrinsicStripR3b G)
        (F : B2CIntrinsicFlowR3b E), Nonempty (B2CIntrinsicSeparationR3b F)

/-- When actual physical ends are among the marked horizontal levels,
the active band misses them for every admissible state. -/
def intrinsicEnds_of_horizontal_marksR3b
    (h : nativeModel.boundary (W U) ∩ Z.carrier ⊆ Z.lower ∪ Z.upper) :
    B2CIntrinsicEndSupplyR3b A := by
  intro S p q J
  apply intrinsicPhysicalEnds_of_interiorR3b J
  intro x hx
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  intro hb
  have hEnd := h ⟨hb,hx.1⟩
  rcases hEnd with hL | hU
  · have hN : x ∈ D.N := D.faces_in (by rw [Z.boundary_eq]; exact Or.inl (Or.inl hL))
    have hZero := (S.val.fixed hN).trans (D.lower x hL)
    exact ((A.δ_pos.trans J.a_in).not_ge (hZero ▸ hx.2.1)).elim
  · have hN : x ∈ D.N := D.faces_in (by rw [Z.boundary_eq]; exact Or.inr hU)
    have hOne := (S.val.fixed hN).trans (D.upper x hU)
    have hLess : J.b < 1 := J.b_in.trans (by linarith [A.δ_pos])
    exact (hLess.not_ge (hOne ▸ hx.2.2)).elim

/-- From the intrinsic local end tests and separation, the cutoff,
jointly supported adjacent swaps and finite sorting are all outputs. -/
theorem b2s2R3b_of_intrinsic_separation [SecondCountableTopology P]
    (ends : B2CIntrinsicEndSupplyR3b A) (sep : B2CIntrinsicSeparationSupplyR3b A) :
    B2S2R3b A := by
  let : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  apply b2s2R3b_of_intrinsic_inversion_cutoffs (A := A)
  intro S hinj p q hInv hAdj J
  obtain ⟨G,E,F,⟨H⟩⟩ := sep S hinj p q hInv hAdj J
    (exists_intrinsic_chart_backgroundR3b J (ends S p q J))
  exact intrinsic_cutoff_of_separated_footprintsR3b F H

end Poincare4D.B2S.StandaloneR3b
