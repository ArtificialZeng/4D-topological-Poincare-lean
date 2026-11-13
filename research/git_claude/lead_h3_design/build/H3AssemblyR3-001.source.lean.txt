import H3TargetR3

/-!
# §10 H3, revision 3 — assembly and consumers (LEAD-CL-H3-DESIGN)

Original theorem INCOMPLETE. Elementary statements only.
* `h3_assemblyR3`, `h3StatementR3_of_subtargets`: the four sub-targets, for the exported
  flow, give the frozen statement.
* `PackageR3.toR2`: a revision-3 package IS a revision-2 package (so every revision-2
  consumer adapter applies); `g0middle_of_R3`.
* `h3b_of_cellular`: the flow lemma and the excision lemma give H3b.
* `two_returns_same_towerR3`; parity lemmas for the exchanged block.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21 PresentationExportR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

section Cellular
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- The rows of the exchanged block are three-cells in the direction of chunk `i`. -/
theorem hX3_is3 (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three) : (hX3 Bc i k).is3 i := by
  simp [Handle.is3, hX3]

/-- Its honest and `K⁺` columns are two-cells in the direction of chunk `i`. -/
theorem hX2_not_is3 (i : ℕ) (j : Fin (Bc.raw.Xhandles i).two) : ¬ (hX2 Bc i j).is3 i := by
  simp [Handle.is3, hX2]
theorem hB2_not_is3 (i : ℕ) (j : Fin (Bc.raw.Bhandles i).two) : ¬ (hB2 Bc i j).is3 i := by
  simp [Handle.is3, hB2]

/-- PARITY (re-review Q2): the triad three-handles of `B_{i+1}` are TWO-cells in the
direction of chunk `i`. So the `K⁻_{i+1}` columns are ordinary cellular incidences. -/
theorem hB3_succ_not_is3 (i : ℕ) (c : Fin (Bc.raw.Bhandles (i+1)).three) :
    ¬ (hB3 Bc (i+1) c).is3 i := by
  simp only [Handle.is3, hB3, Sum.isLeft_inl, iff_true]
  omega

/-- D-RR2. The flow lemma and the excision lemma give nonsingularity of every phase of
the frozen provenance. -/
theorem nonsingular_of_cellular {Γ : CellularExportR3 Bc}
    {Φ : ThreadingContract.LocalMorseFlow R} (hI : Γ.Identified Φ) (hE : Γ.Excision)
    {T : RawMiddle Bc} (a : H3aCertificateR3 T) (hG : G0middleR3 Φ T a) :
    AugmentedNonsingular T := fun i => by
  have hM : ((T.unverifiedCoefficients i).intersectionMap :
        (Fin (Bc.raw.Xhandles i).three → ℤ) → _) =
      (fun (w : ExchangedTwo Bc i → ℤ) (α : AIndex T i) => w (aIndexEquivR3 a i α)) ∘
        Γ.boundary i := by
    funext v α
    exact hI T a hG i v α
  unfold Section10SkeletonR2.SignedIntersectionsR2.Nonsingular
  rw [hM]
  exact (bijective_precomp (aIndexEquivR3 a i)).comp (hE i)

end Cellular

section Assembly
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

/-- The revision-3 provenance for the exported flow is the revision-2 provenance:
`EvenConvention` comes from the export. -/
theorem g0middle_of_R3 (F : FlowExportR3 B) {T : RawMiddle B.core} {a : H3aCertificateR3 T}
    (h : G0middleR3 F.flow T a) : G0middle T (a.toR2 F.flow) :=
  ⟨F.even, h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- ASSEMBLY REDUCTION, revision 3. -/
theorem h3_assemblyR3 (F : FlowExportR3 B) (ha : H3aTargetR3 B F) (hb : H3bTargetR3 B F)
    (hc : H3cTargetR3 B F) (hd : H3dTargetR3 B F) : H3TargetAtR3 B F := by
  obtain ⟨T, a, hG⟩ := ha
  have hn := hb T a hG
  obtain ⟨N, C, c, hp⟩ := hc T a hG hn
  obtain ⟨X, J, ⟨d⟩⟩ := hd T a N C c hG hp
  exact ⟨⟨T, a, hn, N, C, c, X, J, d, hG, hp⟩⟩

/-- The frozen statement from the four sub-targets. -/
theorem h3StatementR3_of_subtargets
    (h : ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B), Hypotheses B →
      H3aTargetR3 B F ∧ H3bTargetR3 B F ∧ H3cTargetR3 B F ∧ H3dTargetR3 B F) :
    H3StatementR3 R := fun O B F hB =>
  h3_assemblyR3 F (h O B F hB).1 (h O B F hB).2.1 (h O B F hB).2.2.1 (h O B F hB).2.2.2

/-- D-RR2. The chain-level supplier discharges H3b. -/
theorem h3b_of_cellular (F : FlowExportR3 B) (Γ : CellularExportR3 B.core)
    (hI : exchangedChainTargetR3 B F Γ) (hE : excisionTargetR3 B) : H3bTargetR3 B F :=
  fun _ a hG => nonsingular_of_cellular hI (hE Γ) a hG

variable {F : FlowExportR3 B} (p : PackageR3 B F)

/-- A revision-3 package is a revision-2 package: all revision-2 consumers apply. -/
def PackageR3.toR2 : PackageR2 B where
  T := p.T
  a := p.a.toR2 F.flow
  nonsingular := p.nonsingular
  N := p.N
  C := p.C
  c := p.c
  X := p.X
  J := p.J
  d := p.d.base
  prov := ⟨g0middle_of_R3 F p.prov.1, p.prov.2⟩

theorem PackageR3.h3a (q : PackageR3 B F) : H3aTargetR3 B F := ⟨q.T, q.a, q.prov.1⟩
theorem PackageR3.towers_target : postPassTowerTarget p.N := p.toR2.towers_target
theorem PackageR3.request_target : requestFamilyTarget p.X := p.toR2.request_target
theorem PackageR3.bridge_target : requestBridgeTarget p.J := p.toR2.bridge_target

/-- Skeleton `H3TargetR3` (the port's), once its slot holds for the package's phase. -/
theorem PackageR3.skeletonH3 (D : RemainingGeometryR3 R)
    (hD : D.towers O.ends B.core p.toR2.legacyMiddle) : H2R5Port.H3TargetR3 R D B.core :=
  p.toR2.h3TargetR3 D hD

theorem PackageR3.skeletonPass (D : RemainingGeometryR3 R)
    (hD : D.passes O.ends B.core p.toR2.legacyMiddle p.toR2.legacyPass) :
    HandlePassTargetR3 R D p.toR2.legacyMiddle := p.toR2.handlePassTargetR3 D hD

/-- H6's exchange port on an action of THIS package (H6 needs no edit). -/
def PackageR3.exchangePort {H : ReturnedFamilyR3 p.J.toLegacy} {M : PrescribedMotionR3 H}
    (I : WhitneyActionR3 (p.N.toLegacy p.X) H M) (i : ℕ) : Prop :=
  H2R5PortH6.oneChunkExchangeTarget I i

/-- The `K⁺` and the `K⁻` request of a tower of `B_{i+1}` return to the SAME tower. In
revision 3 this forces nothing: `OneMoveActionR3` has one formula per tower. -/
theorem two_returns_same_towerR3 (i : ℕ) (j : Fin (p.T.Bconstructed (i+1)).count) :
    (p.J.BtargetFrame (i+1) j).framed.tower =
      (p.d.base.minusRequest i j).targetFrame.framed.tower :=
  (p.J.Btarget (i+1) j).trans (p.d.base.minus_target i j).symm

end Assembly
end Poincare4D.H3
