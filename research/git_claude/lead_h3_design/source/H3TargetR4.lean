import H3AssemblyR3

/-! R4 frozen design. Original theorem INCOMPLETE; all geometric producers OPEN.
F:3607–3621, 3633–3640, 3854–3873: incidence and relative-pair compatibility.
F:3875–3899: full motion and honest final belt spheres. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21 PresentationExportR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
open Thm51Rows34.R2 (IntersectionAmbient ImmersedSurface TransverseAt intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}


/-- The review Q2 support law, independent of a particular realization. -/
def IncidenceSupportR4 {H I : Type} (rows cols : I → Set H) (odd : I → Prop)
    (inc : H → H → ℤ) : Prop :=
  ∀ σ τ, inc σ τ ≠ 0 → ∃ i,
    (odd i ∧ σ ∈ rows i ∧ τ ∈ cols i) ∨
    (¬ odd i ∧ σ ∈ cols i ∧ τ ∈ rows i)

section MiddleR4
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

def rowHandleR4 (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three) : Handle Bc := hX3 Bc i k
def colHandleR4 (i : ℕ) (β : ExchangedTwo Bc i) : Handle Bc :=
  Sum.elim (hX2 Bc i) (Sum.elim (hB2 Bc i) (hB3 Bc (i+1))) β

def Tail3R4 (i : ℕ) (b : Handle Bc →₀ ℤ) : Prop :=
  ∀ σ ∈ b.support, σ.is3 i ∧ i ≤ σ.1

def tailBoundaryR4 (Γ : CellularExportR3 Bc) (i : ℕ) (b : Handle Bc →₀ ℤ)
    (τ : Handle Bc) : ℤ := b.sum fun σ m => m * Γ.chunkInc i σ τ

/-- Explicit split relative-pair compatibility. These are coordinate chain maps,
not bijectivity fields. H2 must derive them from the actual attachment/pair maps.
The finite column inclusion and row restriction are the actual coordinate maps. -/
structure PairCompatibilityR4 (Γ : CellularExportR3 Bc) (i : ℕ) where
  rowLift : (Fin (Bc.raw.Xhandles i).three → ℤ) →ₗ[ℤ] (Handle Bc →₀ ℤ)
  colLift : (ExchangedTwo Bc i → ℤ) →ₗ[ℤ] (Handle Bc →₀ ℤ)
  row_support : ∀ v σ, σ ∈ (rowLift v).support → ∃ k, σ = rowHandleR4 i k
  row_eval : ∀ v k, rowLift v (rowHandleR4 i k) = v k
  col_support : ∀ v τ, τ ∈ (colLift v).support → ∃ β, τ = colHandleR4 i β
  col_eval : ∀ v β, colLift v (colHandleR4 i β) = v β
  include_d : ∀ v τ, ¬ τ.is3 i → i ≤ τ.1 →
    tailBoundaryR4 Γ i (rowLift v) τ = colLift (Γ.boundary i v) τ
  restrict_d : ∀ b, Tail3R4 i b → ∀ β,
    Γ.boundary i (fun k => b (rowHandleR4 i k)) β =
      tailBoundaryR4 Γ i b (colHandleR4 i β)

structure CellularExportR4 (Bc : BlueprintCore E) where
  toR3 : CellularExportR3 Bc
  initialEmpty : (Bc.raw.Bhandles 0).three = 0
  support : IncidenceSupportR4 (fun i => range (rowHandleR4 (Bc := Bc) i))
    (fun i => range (colHandleR4 (Bc := Bc) i)) (fun i => i % 2 = 1) toR3.inc
  pairs : ∀ i, PairCompatibilityR4 toR3 i

end MiddleR4

section Joint
variable {R : OriginalRealization U} {O : H1.H1Output R}

/-- Canonical characteristic-cell centres in the SAME exported handle decomposition. -/
def handleCenterR4 (B : BlueprintR21 O) (σ : Handle B.core) : W U :=
  match σ with
  | ⟨i, Sum.inl (Sum.inl k)⟩ => (B.Bexport i).canonical.final
      ((B.Bexport i).canonical.threeCenter ((B.Bexport i).d k))
  | ⟨i, Sum.inl (Sum.inr k)⟩ => (B.Xexport i).canonical.final
      ((B.Xexport i).canonical.threeCenter ((B.Xexport i).d k))
  | ⟨i, Sum.inr (Sum.inl j)⟩ => (B.Bexport i).canonical.final
      ((B.Bexport i).canonical.twoCenter ((B.Bexport i).a j))
  | ⟨i, Sum.inr (Sum.inr j)⟩ => (B.Xexport i).canonical.final
      ((B.Xexport i).canonical.twoCenter ((B.Xexport i).a j))

/-- A sampled unparametrized connecting trajectory. Asymptotic limits, not finite
flow from a critical point. One sample per orbit is required by the owner. -/
def ConnectingR4 (B : BlueprintR21 O) (F : FlowExportR3 B)
    (σ τ : Handle B.core) (p : W U) : Prop :=
  σ.is3 1 ∧ ¬ τ.is3 1 ∧ p ∉ criticalSet B ∧
  (∀ t : ℝ, (t,p) ∈ F.flow.domain) ∧
  Filter.Tendsto (fun t : ℝ => F.flow.map t p) Filter.atTop (nhds (handleCenterR4 B σ)) ∧
  Filter.Tendsto (fun t : ℝ => F.flow.map t p) Filter.atBot (nhds (handleCenterR4 B τ))

/-- Actual integral relative singular chains of the odd-direction pair (W,V).
H2 tailLower uses the top boundary in the odd direction. -/
def relativeComplexR4 (U : Opens P) :=
  DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (W U))
    (range (ProperCobordism.top (U : Set P))) (ModuleCat.of ℤ ℤ)

/-- Joint flow/cellular export, owned by H2. All cross-chunk incidences and the
comparison refer to the same B and F. Exact even sign/Identified is a FIELD.
The comparison equations are chain-level; no quasi-isomorphism is claimed here. -/
structure JointExportR4 (B : BlueprintR21 O) where
  flowExport : FlowExportR3 B
  cellular : CellularExportR4 B.core
  orbitSamples : Handle B.core → Handle B.core → Finset (W U)
  connecting : ∀ σ τ p, p ∈ orbitSamples σ τ → ConnectingR4 B flowExport σ τ p
  complete : ∀ σ τ p, ConnectingR4 B flowExport σ τ p →
    ∃ q ∈ orbitSamples σ τ, ∃ t : ℝ, flowExport.flow.map t q = p
  uniqueOrbit : ∀ σ τ p, p ∈ orbitSamples σ τ → ∀ q, q ∈ orbitSamples σ τ →
    (∃ t : ℝ, flowExport.flow.map t p = q) → p = q
  orientation : ∀ σ τ, W U → ℤ
  orientation_unit : ∀ σ τ p, p ∈ orbitSamples σ τ →
    orientation σ τ p = 1 ∨ orientation σ τ p = -1
  incidence : ∀ σ τ, cellular.toR3.inc σ τ = ∑ p ∈ orbitSamples σ τ, orientation σ τ p
  globalD : (Handle B.core →₀ ℤ) →ₗ[ℤ] (Handle B.core →₀ ℤ)
  globalD_eq : ∀ b τ, globalD b τ = tailBoundaryR4 cellular.toR3 1 b τ
  compare3 : (Handle B.core →₀ ℤ) →ₗ[ℤ] (relativeComplexR4 U).X 3
  compare2 : (Handle B.core →₀ ℤ) →ₗ[ℤ] (relativeComplexR4 U).X 2
  compare_d : ∀ b, (relativeComplexR4 U).d 3 2 (compare3 b) = compare2 (globalD b)
  identified : cellular.toR3.Identified flowExport.flow

/-- Forgetful maps never assert a producer for an arbitrary R3 export. -/
def JointExportR4.toFlowR3 {B : BlueprintR21 O} (Q : JointExportR4 B) := Q.flowExport
def JointExportR4.toCellularR3 {B : BlueprintR21 O} (Q : JointExportR4 B) := Q.cellular.toR3

structure PackageR4 (B : BlueprintR21 O) (Q : JointExportR4 B) where
  toR3 : PackageR3 B Q.flowExport

def H3aTargetR4 (B : BlueprintR21 O) (Q : JointExportR4 B) : Prop := H3aTargetR3 B Q.flowExport
def H3cTargetR4 (B : BlueprintR21 O) (Q : JointExportR4 B) : Prop := H3cTargetR3 B Q.flowExport
def H3dTargetR4 (B : BlueprintR21 O) (Q : JointExportR4 B) : Prop := H3dTargetR3 B Q.flowExport
def H3TargetAtR4 (B : BlueprintR21 O) (Q : JointExportR4 B) : Prop := Nonempty (PackageR4 B Q)
def H3StatementR4 (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (Q : JointExportR4 B), Hypotheses B → H3TargetAtR4 B Q
end Joint

section Action
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}
structure OneMoveActionR4 (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
    {A : H3aCertificateR3 T} {N : PassNormalization T} {C : PostPassConfiguration N}
    {X : PostPassTowers N C} {J : RequestFamily N C X} (D : H3dCertificateR3 Φ A X J)
    (H : ReturnedFamilyR3 J.toLegacy) (Hm : MinusReturned D.base) where
  Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  whitney : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  half_casson : ∀ m (t : unitInterval) x,
    (Bmove m).map (firstHalf t) x = (A.bsys m).casson.map t x
  half_whitney : ∀ m (t : unitInterval) x,
    (Bmove m).map (secondHalf t) x = (whitney m).map t ((A.bsys m).casson.map 1 x)
  formula0 : ∀ j, C(unitInterval × ThreadingContract.CompactHandle
    ((T.Bconstructed 0).tree j) (J.Brequest 0 j).radius, W U)
  formula : ∀ i j, C(unitInterval × ThreadingContract.CompactHandle
    ((T.Bconstructed (i+1)).tree j) (D.base.minusRequest i j).radius, W U)
  start0 : ∀ j z, formula0 j (0,z) = ((H.Bchosen 0 j).returned.chart z).val
  start : ∀ i j z, formula i j (0,z) = ((Hm.chosen i j).returned.chart z).val
  action0 : ∀ j t z,
    (whitney 0).map t ((H.Bchosen 0 j).returned.chart z).val = formula0 j (t,z)
  action : ∀ i j t z,
    (whitney (i+1)).map t ((Hm.chosen i j).returned.chart z).val = formula i j (t,z)
  support : BsupportR2 D.base H Hm Bmove
  level : ∀ m t, (whitney m).map t '' (T.N m 7) = T.N m 7
  offB : ∀ m k j, Disjoint ((Bmove m).map 1 '' (T.withPostPass X).Bdescending m k)
    ((T.withPostPass X).Bascending m j)

/-- H5 final belt data, not the ambient image of a nonspherical K complex.
Casson/Whitney phase compatibility is explicit. The source for the minus push
is the FULL endpoint applied to the RAW descending sphere. -/
structure FinalBeltDataR4 (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
    (A : H3aCertificateR3 T) (Bmove whitney : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) where
  belt : ∀ i, AIndex T i → C(Sphere2, W U)
  honest : ∀ i j, range (belt i (Sum.inl j)) =
    Subtype.val '' (T.Xsystem i).ascendingCarrier (Sum.inl j)
  casson_fixes_a : ∀ i j s, (A.bsys i).casson.map 1 ((A.bsys i).a j s).val = ((A.bsys i).a j s).val
  whitney_fixes_a : ∀ i j s, (whitney i).map 1 ((A.bsys i).a j s).val = ((A.bsys i).a j s).val
  plus : ∀ i c, AlongFlow Φ
    (fun s : Sphere2 => ((A.bsys i).a ((A.ksrc i).plusIndex c) s).val)
    (belt i (Sum.inr (Sum.inl c)))
  minus : ∀ i c, AlongFlow Φ
    (fun s : Sphere2 => (Bmove (i+1)).map 1
      (((Bc.raw.Bhandles (i+1)).descending ((A.ksrc (i+1)).minusIndex c)) s).val)
    (belt i (Sum.inr (Sum.inr c)))

/-- Named OPEN H5 obligation relating complex-based pairing to honest final belts.
It supplies exact crossing carriers AND transverse matched points, for every column. -/
def FinalPairingR4 {Φ : ThreadingContract.LocalMorseFlow R} {T : RawMiddle Bc}
    {A : H3aCertificateR3 T} {N : PassNormalization T} {C : PostPassConfiguration N}
    (X : PostPassTowers N C) (Bmove whitney Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (L : FinalBeltDataR4 Φ A Bmove whitney) : Prop :=
  ∀ i k α,
    let D := (Xmove i).map 1 '' (Subtype.val '' range (N.descending i k))
    let Ac := match α with
      | Sum.inl _ => (T.withPostPass X).Xascending i α
      | Sum.inr (Sum.inl _) => (Bmove i).map 1 '' (T.withPostPass X).Xascending i α
      | Sum.inr (Sum.inr _) => (Bmove (i+1)).map 1 '' (T.withPostPass X).Xascending i α
    D ∩ range (L.belt i α) = D ∩ Ac ∧
      (N.matching i k = α → ∀ p, D ∩ Ac = {p} →
        Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i) (range (L.belt i α)) D p))

end Action
end Poincare4D.H3
