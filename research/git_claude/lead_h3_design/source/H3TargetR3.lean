import H3AssemblyR2

/-!
# §10 H3, revision 3 — FROZEN statements (LEAD-CL-H3-DESIGN, re-review RR1–RR5)

Definitions and targets ONLY. The original theorem is INCOMPLETE. Nothing is proved to
exist. `H3Target.lean` and `H3TargetR2.lean` are unchanged; the component structures of
revision 2 (`BSystemR2`, `KSourceR2`, `KIsSurgery`, `KFlow`, `XFlow`, `XCertificateR2`,
`HandlePassCertificateR2`, `H3dCertificateR2`, …) are reused. Line numbers `F:n` refer to
the current Freedman text file.

* D-RR1 `FlowExportR3`: the flow is an INPUT (owed by H2), gradient-like for a height
  assembled from the chunk Morse heights, with `EvenConvention` as a field. Every target
  takes `F : FlowExportR3 B`; the certificate has no flow field.
* D-RR2 `CellularExportR3`: a frozen cellular complex of `(W,V)` in flow-direction
  indices; the blocks of the exchanged chunk are DEFINED from it (transposed for even
  `i`); `identifiedTarget` and `excisionTarget` are separate open Props.
* D-RR3 `XDisjointR3`, `CollarOff`: the missing disjointness.
* D-RR4a/b `OneMoveActionR3`: ONE Whitney formula per tower, on the chart returned from
  the `K⁻` copy (chunk `0`: from the `K⁺` copy, there is no `K⁻_0` copy in use); `Bmove`
  is Casson on `[0,1/2]` then Whitney on `[1/2,1]`; the `K⁺` columns are flow transports.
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
open Thm51Rows34.R2 (IntersectionAmbient ImmersedSurface TransverseAt intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-! ## D-RR1: the flow export (owed by H2) -/
section FlowExport
variable {R : OriginalRealization U} {O : H1.H1Output R}

/-- The critical points of all chunk Morse functions, in `W`: the centres of the
characteristic cells of every `B_i` and `X_i` export. -/
def criticalSet (B : BlueprintR21 O) : Set (W U) :=
  ⋃ i, ((B.Bexport i).canonical.final '' (range (B.Bexport i).canonical.twoCenter ∪
          range (B.Bexport i).canonical.threeCenter)) ∪
       ((B.Xexport i).canonical.final '' (range (B.Xexport i).canonical.twoCenter ∪
          range (B.Xexport i).canonical.threeCenter))

/-- D-RR1. What H3 needs from H2: ONE flow of `W`, gradient-like for a height assembled
from the chunk Morse heights (F:3822–3825, 3878–3880).
* `B_height`, `X_height`: on every canonical core the global height is an increasing
  affine function of the chunk's own height for odd `i`, decreasing for even `i`
  (F:3637–3640, 3766–3767).
* `critical_fixed`, `strict`: the flow is stationary exactly at the chunk critical
  points and the height strictly increases along every other flow line.
* `even`: `EvenConvention`, a FIELD of the export. -/
structure FlowExportR3 (B : BlueprintR21 O) where
  flow : ThreadingContract.LocalMorseFlow R
  domain_zero : ∀ w, ((0 : ℝ), w) ∈ flow.domain
  critical_fixed : ∀ w ∈ criticalSet B, ∀ t, (t,w) ∈ flow.domain → flow.map t w = w
  strict : ∀ w t, (t,w) ∈ flow.domain → 0 < t → w ∉ criticalSet B →
    flow.height w < flow.height (flow.map t w)
  Boffset : ℕ → ℝ
  Bscale : ℕ → ℝ
  Bscale_pos : ∀ i, 0 < Bscale i
  B_height : ∀ i x, flow.height ((B.Bexport i).canonical.final x) =
    Boffset i + dir i * Bscale i * (B.Bexport i).canonical.triad.regular.height x
  Xoffset : ℕ → ℝ
  Xscale : ℕ → ℝ
  Xscale_pos : ∀ i, 0 < Xscale i
  X_height : ∀ i x, flow.height ((B.Xexport i).canonical.final x) =
    Xoffset i + dir i * Xscale i * (B.Xexport i).canonical.triad.regular.height x
  even : EvenConvention B.core flow

end FlowExport

/-! ## H3a, revision 3 -/
section Middle
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- D-RR3. The tower copies in `M¹_i` are pairwise disjoint and miss the HONEST ascending
spheres of `X_i` (F:3826–3828: the honest spheres are disjoint from the components of
`K⁺_i ∪ K⁻_{i+1}`; the copies are neighbourhoods of the spines inside those). -/
structure XDisjointR3 (T : RawMiddle Bc) (m : MinusThreads T) (i : ℕ) : Prop where
  plus_pairwise : ∀ j j', j ≠ j' → Disjoint (Subtype.val '' range (T.Bthread i j).e)
    (Subtype.val '' range (T.Bthread i j').e)
  minus_pairwise : ∀ j j', j ≠ j' → Disjoint (Subtype.val '' range (m.thread i j).e)
    (Subtype.val '' range (m.thread i j').e)
  plus_off_honest : ∀ j (jj : Fin (Bc.raw.Xhandles i).two),
    Disjoint (Subtype.val '' range (T.Bthread i j).e)
      (Subtype.val '' range ((T.Xsystem i).ascending (Sum.inl jj)))
  minus_off_honest : ∀ j (jj : Fin (Bc.raw.Xhandles i).two),
    Disjoint (Subtype.val '' range (m.thread i j).e)
      (Subtype.val '' range ((T.Xsystem i).ascending (Sum.inl jj)))

/-- H3a certificate, revision 3: revision 2 WITHOUT a flow field, plus `XDisjointR3`. -/
structure H3aCertificateR3 (T : RawMiddle Bc) where
  slabs : SlabLevelsR2 T
  bsys : ∀ i, BSystemR2 T slabs i
  ksrc : ∀ i, KSourceR2 (bsys i)
  minus : MinusThreads T
  xsys : ∀ i, XCertificateR2 T minus i
  xdisj : ∀ i, XDisjointR3 T minus i

/-- The revision-2 certificate of a revision-3 certificate, for a GIVEN flow. -/
def H3aCertificateR3.toR2 {T : RawMiddle Bc} (a : H3aCertificateR3 T)
    (Φ : ThreadingContract.LocalMorseFlow R) : H3aCertificateR2 T where
  slabs := a.slabs
  flow := Φ
  bsys := a.bsys
  ksrc := a.ksrc
  minus := a.minus
  xsys := a.xsys

/-- The surgered complexes reach `M¹_i` along ONE flow line each: the composite of the
two pushes of `KFlow` and `XFlow` is itself a flow push (needed by the transport field
of `OneMoveActionR3`). -/
structure DirectFlowR3 (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
    (a : H3aCertificateR3 T) (i : ℕ) where
  plus : AlongFlow Φ (fun x : (a.ksrc i).plusCore => x.val)
    (fun x => ((T.Xsystem i).pushPlus ((a.ksrc i).plusIso x)).val)
  minus : AlongFlow Φ (fun x : (a.ksrc (i+1)).minusCore => x.val)
    (fun x => ((T.Xsystem i).pushMinus ((a.ksrc (i+1)).minusIso x)).val)

/-- THE frozen provenance of a certified middle phase, for the exported flow `Φ`.
(`EvenConvention` is a field of the export, not of the provenance.) -/
def G0middleR3 (Φ : ThreadingContract.LocalMorseFlow R) (T : RawMiddle Bc)
    (a : H3aCertificateR3 T) : Prop :=
  (∀ i, KIsSurgery (a.ksrc i)) ∧
  (∀ i, Nonempty (KFlow Φ (a.ksrc i))) ∧
  (∀ i, Nonempty (XFlow Φ T a.minus i)) ∧
  (∀ i, Nonempty (DirectFlowR3 Φ a i)) ∧
  ∀ i, (a.xsys i).orient.Agrees (T.unverifiedCoefficients i)

/-! ## H3d, revision 3 -/

/-- D-RR3. A point of a pushed collar misses the passed and the original `D`'s, the X
towers and the X shadows of chunk `i`. -/
def CollarOff {T : RawMiddle Bc} {N : PassNormalization T} {C : PostPassConfiguration N}
    (X : PostPassTowers N C) (i : ℕ) (p : W U) : Prop :=
  (∀ k, p ∉ Subtype.val '' range (N.descending i k)) ∧
  (∀ k, p ∉ Subtype.val '' range ((T.Xsystem i).descending k)) ∧
  (∀ t, p ∉ Subtype.val '' range ((X.XT i).tower t).e) ∧
  ∀ t, p ∉ Subtype.val '' range (X.attachment i t).shadow

/-- H3d certificate, revision 3: revision 2 for the exported flow, plus D-RR3 for the
pushed collars of both copies. -/
structure H3dCertificateR3 (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
    (A : H3aCertificateR3 T) {N : PassNormalization T} {C : PostPassConfiguration N}
    (X : PostPassTowers N C) (J : RequestFamily N C X) where
  base : H3dCertificateR2 (A.toR2 Φ) X J
  plus_collar_off : ∀ i j st, CollarOff X i ((base.plus_pushed i j).collar st).val
  minus_collar_off : ∀ i j st, CollarOff X i ((base.minus_pushed i j).collar st).val

/-! ## D-RR4: the one-move action proposed to H5 -/

/-- The first and the second half of the unit interval. -/
def firstHalf (t : unitInterval) : unitInterval :=
  ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
def secondHalf (t : unitInterval) : unitInterval :=
  ⟨(1 + t.val) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

/-- D-RR4a, D-RR4b. The B side of the Whitney action, as H5 should state it.
* `half_casson`, `half_whitney`: `Bmove m` is the Casson isotopy on `[0,1/2]` and the
  Whitney motion `whitney m` (after the time-one Casson map) on `[1/2,1]`.
* `formula0`/`action0`: the towers of `B_0` are moved by the handle returned from their
  `K⁺` copy. `formula`/`action`: every tower of `B_{i+1}` is moved by the handle
  returned from its `K⁻_{i+1}` copy (F:3881, 3885–3886, 3898–3899). There is ONE formula
  per tower; the `K⁺_{i+1}` returned chart carries none. The coordinate action is stated
  for `whitney`, i.e. on the Whitney half and relative to the post-Casson sheets.
* `support`: `BsupportR2` (both tracks and the Casson support).
* `offB`: the port's conclusion, for the concatenated motion and the RAW spheres.
* `plus_transport`: the moved position of every `K⁺_m` point of `M¹_m` is the flow
  transport, by the exported flow, of the moved position of its source in `N¹_m`. -/
structure OneMoveActionR3 (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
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
  plus_transport : ∀ m, AlongFlow Φ
    (fun x : (A.ksrc m).plusCore => (Bmove m).map 1 x.val)
    (fun x => (Bmove m).map 1 ((T.Xsystem m).pushPlus ((A.ksrc m).plusIso x)).val)

/-! ## D-RR2: the cellular export and the exchanged blocks -/

/-- All handles of all chunks: triad three-handles of `B_i`, `X_i` (left) and triad
two-handles of `B_i`, `X_i` (right). -/
abbrev Handle (Bc : BlueprintCore E) :=
  Σ i : ℕ, (Fin (Bc.raw.Bhandles i).three ⊕ Fin (Bc.raw.Xhandles i).three) ⊕
    (Fin (Bc.raw.Bhandles i).two ⊕ Fin (Bc.raw.Xhandles i).two)

def hB3 (Bc : BlueprintCore E) (i : ℕ) (k : Fin (Bc.raw.Bhandles i).three) : Handle Bc :=
  ⟨i, Sum.inl (Sum.inl k)⟩
def hX3 (Bc : BlueprintCore E) (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three) : Handle Bc :=
  ⟨i, Sum.inl (Sum.inr k)⟩
def hB2 (Bc : BlueprintCore E) (i : ℕ) (j : Fin (Bc.raw.Bhandles i).two) : Handle Bc :=
  ⟨i, Sum.inr (Sum.inl j)⟩
def hX2 (Bc : BlueprintCore E) (i : ℕ) (j : Fin (Bc.raw.Xhandles i).two) : Handle Bc :=
  ⟨i, Sum.inr (Sum.inr j)⟩

/-- `σ` is a three-cell in the direction of chunk `n`: a triad three-handle of a chunk
of the same parity, or a triad two-handle of a chunk of the other parity (F:3637–3640,
3864–3866, 3889–3891). -/
def Handle.is3 {Bc : BlueprintCore E} (n : ℕ) (σ : Handle Bc) : Prop :=
  (σ.1 % 2 = n % 2) ↔ σ.2.isLeft = true

/-- D-RR2. A frozen cellular chain complex of `(W,V)` for the handle decomposition of
the blueprint, in FLOW-direction indices (the direction of the odd chunks). `inc σ τ` is
the incidence of the flow-direction three-cell `σ` on the two-cell `τ`.
* `inc_parity`, `col_finite`, `row_finite`: it is a locally finite complex `C₃ → C₂`.
* `X_block`, `B_block`: inside one chunk it is the canonical incidence, transposed for
  even `i`.
* `acyclic`: `H_*(W,V) = 0`.
* `tail_surj`, `tail_ker`: Spec #3 at chain level (F:3633–3636): in the direction of
  chunk `n`, the complex of the chunks `≥ n` is onto, and its cycles are exactly the
  chains on the three-handles of `B_n`.
OWED by H2 with the Diagram 10.6 incidence. Its geometric meaning (incidence = oriented
count of flow lines of the exported flow) is NOT expressible here. -/
structure CellularExportR3 (Bc : BlueprintCore E) where
  inc : Handle Bc → Handle Bc → ℤ
  inc_parity : ∀ σ τ, inc σ τ ≠ 0 → σ.is3 1 ∧ ¬ τ.is3 1
  col_finite : ∀ τ, {σ | inc σ τ ≠ 0}.Finite
  row_finite : ∀ σ, {τ | inc σ τ ≠ 0}.Finite
  X_block : ∀ i k j, (if i % 2 = 1 then inc (hX3 Bc i k) (hX2 Bc i j)
      else inc (hX2 Bc i j) (hX3 Bc i k)) = (Bc.raw.Xhandles i).boundary (Pi.single k 1) j
  B_block : ∀ i k j, (if i % 2 = 1 then inc (hB3 Bc i k) (hB2 Bc i j)
      else inc (hB2 Bc i j) (hB3 Bc i k)) = (Bc.raw.Bhandles i).boundary (Pi.single k 1) j
  acyclic : ∀ c : Handle Bc →₀ ℤ, (∀ τ ∈ c.support, ¬ τ.is3 1) →
    ∃! b : Handle Bc →₀ ℤ, (∀ σ ∈ b.support, σ.is3 1) ∧
      ∀ τ, ¬ τ.is3 1 → (b.sum fun σ n => n * inc σ τ) = c τ
  tail_surj : ∀ n (c : Handle Bc →₀ ℤ), (∀ τ ∈ c.support, ¬ τ.is3 n ∧ n ≤ τ.1) →
    ∃ b : Handle Bc →₀ ℤ, (∀ σ ∈ b.support, σ.is3 n ∧ n ≤ σ.1) ∧
      ∀ τ, ¬ τ.is3 n → n ≤ τ.1 →
        (b.sum fun σ m => m * (if n % 2 = 1 then inc σ τ else inc τ σ)) = c τ
  tail_ker : ∀ n (b : Handle Bc →₀ ℤ), (∀ σ ∈ b.support, σ.is3 n ∧ n ≤ σ.1) →
    ((∀ τ, ¬ τ.is3 n → n ≤ τ.1 →
        (b.sum fun σ m => m * (if n % 2 = 1 then inc σ τ else inc τ σ)) = 0) ↔
      ∀ σ ∈ b.support, ∃ k, σ = hB3 Bc n k)

/-- The incidence in the direction of chunk `i`: transposed for even `i`. -/
def CellularExportR3.chunkInc {Bc : BlueprintCore E} (Γ : CellularExportR3 Bc) (i : ℕ)
    (σ τ : Handle Bc) : ℤ := if i % 2 = 1 then Γ.inc σ τ else Γ.inc τ σ

/-- D-RR2. The matrix of the exchanged chunk `i`, DEFINED from the cellular export: the
three-handles of `X_i` against the two-handles of `X_i`, the two-handles of `B_i`
(`K⁺_i` columns) and the triad three-handles of `B_{i+1}` (`K⁻_{i+1}` columns). -/
def CellularExportR3.matrix {Bc : BlueprintCore E} (Γ : CellularExportR3 Bc) (i : ℕ)
    (k : Fin (Bc.raw.Xhandles i).three) : ExchangedTwo Bc i → ℤ :=
  Sum.elim (fun j => Γ.chunkInc i (hX3 Bc i k) (hX2 Bc i j))
    (Sum.elim (fun j => Γ.chunkInc i (hX3 Bc i k) (hB2 Bc i j))
      (fun c => Γ.chunkInc i (hX3 Bc i k) (hB3 Bc (i+1) c)))

/-- The boundary `C₃ → C₂` of the exchanged chunk `i`. -/
def CellularExportR3.boundary {Bc : BlueprintCore E} (Γ : CellularExportR3 Bc) (i : ℕ)
    (v : Fin (Bc.raw.Xhandles i).three → ℤ) (β : ExchangedTwo Bc i) : ℤ :=
  ∑ k, v k * Γ.matrix i k β

/-- The augmented index re-labelled by handles (as `aIndexEquiv`, for revision 3). -/
def aIndexEquivR3 {T : RawMiddle Bc} (a : H3aCertificateR3 T) (i : ℕ) :
    AIndex T i ≃ ExchangedTwo Bc i :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (a.ksrc i).plusIndex (a.ksrc (i+1)).minusIndex)

/-- D-RR2, the flow lemma (OPEN, a statement about the exported flow `Φ`): for every
phase of the frozen provenance the oriented intersection matrix is the exchanged block
of the cellular export. -/
def CellularExportR3.Identified {Bc : BlueprintCore E} (Γ : CellularExportR3 Bc)
    (Φ : ThreadingContract.LocalMorseFlow R) : Prop :=
  ∀ (T : RawMiddle Bc) (a : H3aCertificateR3 T), G0middleR3 Φ T a →
    ∀ i (v : Fin (Bc.raw.Xhandles i).three → ℤ) (α : AIndex T i),
      (T.unverifiedCoefficients i).intersectionMap v α = Γ.boundary i v (aIndexEquivR3 a i α)

/-- D-RR2, Siebenmann's excision at chain level (OPEN, a statement about the cellular
export ALONE, F:3866–3868): every exchanged block is bijective. It is to be DERIVED from
the fields of `CellularExportR3`; it is not a field. -/
def CellularExportR3.Excision {Bc : BlueprintCore E} (Γ : CellularExportR3 Bc) : Prop :=
  ∀ i, Bijective (Γ.boundary i)

end Middle

/-! ## Package and targets, revision 3 -/
section Targets
variable {R : OriginalRealization U} {O : H1.H1Output R}

/-- The output of H3, revision 3, for the exported flow `F`. -/
structure PackageR3 (B : BlueprintR21 O) (F : FlowExportR3 B) where
  T : RawMiddle B.core
  a : H3aCertificateR3 T
  nonsingular : AugmentedNonsingular T
  N : PassNormalization T
  C : PostPassConfiguration N
  c : HandlePassCertificateR2 (a.toR2 F.flow) N C
  X : PostPassTowers N C
  J : RequestFamily N C X
  d : H3dCertificateR3 F.flow a X J
  prov : G0middleR3 F.flow T a ∧ G0pass (a.toR2 F.flow) N C c

/-- OPEN. H3a, revision 3. -/
def H3aTargetR3 (B : BlueprintR21 O) (F : FlowExportR3 B) : Prop :=
  ∃ (T : RawMiddle B.core) (a : H3aCertificateR3 T), G0middleR3 F.flow T a

/-- OPEN. H3b, revision 3. -/
def H3bTargetR3 (B : BlueprintR21 O) (F : FlowExportR3 B) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificateR3 T), G0middleR3 F.flow T a →
    AugmentedNonsingular T

/-- OPEN. H3c, revision 3. -/
def H3cTargetR3 (B : BlueprintR21 O) (F : FlowExportR3 B) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificateR3 T), G0middleR3 F.flow T a →
    AugmentedNonsingular T →
    ∃ (N : PassNormalization T) (C : PostPassConfiguration N)
      (c : HandlePassCertificateR2 (a.toR2 F.flow) N C), G0pass (a.toR2 F.flow) N C c

/-- OPEN. H3d, revision 3. -/
def H3dTargetR3 (B : BlueprintR21 O) (F : FlowExportR3 B) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificateR3 T) (N : PassNormalization T)
    (C : PostPassConfiguration N) (c : HandlePassCertificateR2 (a.toR2 F.flow) N C),
    G0middleR3 F.flow T a → G0pass (a.toR2 F.flow) N C c →
    ∃ (X : PostPassTowers N C) (J : RequestFamily N C X),
      Nonempty (H3dCertificateR3 F.flow a X J)

/-- OPEN. D-RR2: the flow lemma of the chain-level supplier, for a given cellular export. -/
def exchangedChainTargetR3 (B : BlueprintR21 O) (F : FlowExportR3 B)
    (Γ : CellularExportR3 B.core) : Prop := Γ.Identified F.flow

/-- OPEN. D-RR2: the algebraic excision lemma, for every cellular export. -/
def excisionTargetR3 (B : BlueprintR21 O) : Prop :=
  ∀ Γ : CellularExportR3 B.core, Γ.Excision

/-- H3 for one blueprint and its flow export, revision 3. OPEN. -/
def H3TargetAtR3 (B : BlueprintR21 O) (F : FlowExportR3 B) : Prop := Nonempty (PackageR3 B F)

/-- FROZEN H3 statement, revision 3: for every blueprint with the H2-side hypotheses
and EVERY flow export of it. (Named `H3StatementR3` because `H2R5Port.H3TargetR3` is the
skeleton's target and both namespaces are opened by consumers.) -/
def H3StatementR3 (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B), Hypotheses B →
    H3TargetAtR3 B F

end Targets
end Poincare4D.H3
