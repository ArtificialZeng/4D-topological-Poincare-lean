import H3AssemblyR3
import ThreadingTransport

/-!
# §10 H4 and H5 — FROZEN statements (LEAD-CL-H45-DESIGN)

Definitions and targets ONLY. The original theorem is INCOMPLETE. No geometric output is proved to
exist. Everything is stated over the SAME H3 revision-3 package `Pk : PackageR3 B F` and
its flow export `F`. Line numbers `F:n` refer to the Freedman text file.

H4 (F:3874–3881), per request `ρ` (a `K⁺` request `Pk.J.Brequest i j`, a `K⁻` request
`Pk.d.base.minusRequest i j` or an X request `Pk.J.Xrequest i j`):
* `Threaded ρ`: the EXACT consumer interface of Theorems 5.1/1.1 in the threading
  contract (`PlacementInput` projected to `OpenCassonPlacement` + `RelativeOpenStandard`); `suppliedThreadingTarget` is
  the same interface through the bridge's `PlacementInput`.
* `TowerTube ρ`: the slide along `ρ.flow`: a `SameTrackTube` avoiding `ρ.protectedSet`
  whose source contains the whole source tower, which lands in the target tower and
  carries the source frame to the target frame.
* `H4Output Pk`: the returned charts of all three request families, with tubes that
  contain the whole tower copy and the pushed collar (X: the Whitney shadow).

H5 (F:3882–3900): `H5Output Pk Ho` = B side (`BSide`: the fields of H3's
`OneMoveActionR3` with the exact support bound `BSupport := BsupportR2`, see
`H45Assembly.oneMove_point_on_track_or_casson`) and X side (`XSide`, with `delta`), in
the shapes read by H6 (`movedDescending`, `movedAscending`, `removed`, `added`).
`RemovesPair` is the set-level effect of ONE Whitney trick.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H45
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Poincare4D.H3
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-! ## H4, one request -/
section Request
variable {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}

/-- The bridge's exact projection of one Theorem-5.1 source placement and its
model/collar comparisons. No supplier theorem is restated. -/
def placementOf {ρ : ThreadingRequestR3 R S₀ S₁ Q} (I : PlacementInput ρ) :
    ThreadingContract.OpenCassonPlacement ρ.sourceFrame.framed I.source.defining.Retained :=
  letI := ρ.sourceFrame.charts
  Section10RequestBridge.Placement.toPlacement ⟨I.source, I.raw, I.lift⟩

/-- OPEN supplier output: the exact bridge placement input and the existing
relative-standardness interface on that SAME placement. -/
structure Threaded (ρ : ThreadingRequestR3 R S₀ S₁ Q) where
  input : PlacementInput ρ
  standard : ThreadingContract.RelativeOpenStandard (placementOf input)

/-- The chosen chart is the contract's own construction. -/
def Threaded.chosen {ρ : ThreadingRequestR3 R S₀ S₁ Q} (θ : Threaded ρ) :
    ThreadingContract.ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok :=
  ThreadingContract.chosenHandleOfRelative (placementOf θ.input) θ.standard ρ.radius ρ.radius_ok

/-- OPEN. H4a for one request. -/
def threadingTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) : Prop := Nonempty (Threaded ρ)

/-- Supplier form of H4a, separating 5.1 placement/model/collar inputs from
relative standardisation (the 1.1-style consumer AFTER collar normalisation). -/
def suppliedThreadingTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) : Prop :=
  ∃ I : PlacementInput ρ, Nonempty (ThreadingContract.RelativeOpenStandard (placementOf I))

/-- The returned chart retains the origin of its chosen source handle. -/
def Produced {ρ : ThreadingRequestR3 R S₀ S₁ Q} (c : ReturnedChartR3 ρ) : Prop :=
  ∃ θ : Threaded ρ, c.chosen = θ.chosen

/-- H4b, the slide (F:3877–3881 "slide them along gradient lines of the Morse function
back into the level in which their containing tower was first constructed").
* `tube`: a flow box of the request's flow whose tracks avoid the protected set;
* `covers`: its source contains the WHOLE source tower (so every chosen handle fits);
* `tower_in`: the source tower lands in the target tower;
* `cut_le`, `frame_eq`: the source collar is carried to the target collar, with the
  normal coordinates (the framing), wherever the target collar is defined. -/
structure TowerTube (ρ : ThreadingRequestR3 R S₀ S₁ Q) where
  tube : ThreadingContract.SameTrackTube R ρ.flow S₀ S₁ ρ.protectedSet
  covers : range ρ.sourceFrame.framed.tower.e ⊆ tube.source
  tower_in : ∀ x (hx : x ∈ range ρ.sourceFrame.framed.tower.e),
    (tube.terminal ⟨x, covers hx⟩).val ∈ range ρ.targetFrame.framed.tower.e
  cut_le : ρ.sourceFrame.framed.cut ≤ ρ.targetFrame.framed.cut
  frame_eq : ∀ (x : ThreadingContract.OpenCollar Q ρ.targetFrame.framed.cut)
    (hx : ρ.sourceFrame.framed.frame ⟨x.val, lt_of_le_of_lt cut_le x.property⟩ ∈ tube.source),
    (tube.terminal ⟨_, hx⟩).val = ρ.targetFrame.framed.frame x

/-- OPEN. H4b for one request: a tower tube whose source also contains `Z` (the pushed
collar of the request; for an X request the Whitney shadow). -/
def returnTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) (Z : Set S₀) : Prop :=
  ∃ τ : TowerTube ρ, Z ⊆ τ.tube.source

/-- A returned chart whose tube contains the whole source tower. -/
def Covered {ρ : ThreadingRequestR3 R S₀ S₁ Q} (c : ReturnedChartR3 ρ) : Prop :=
  range ρ.sourceFrame.framed.tower.e ⊆ c.tube.source

/-- OPEN. H4 for one request: a returned chart with a tube covering the tower and `Z`. -/
def requestTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) (Z : Set S₀) : Prop :=
  ∃ c : ReturnedChartR3 ρ, Produced c ∧ Covered c ∧ Z ⊆ c.tube.source

end Request

/-! ## H4, the package -/
section H4
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

/-- The output of H4 for the H3 package `Pk`: the returned charts of the `K⁺` and X
requests (`H`, the port's family for `Pk.J.toLegacy`) and of the `K⁻` requests (`Hm`).
* `Bcovered`, `Xcovered`, `Mcovered`: every tube contains its whole source tower;
* `Bcollar`, `Mcollar`: the `K⁺`/`K⁻` tube contains the pushed collar of its tower copy
  (the flow image of the open Whitney collar, `H3dCertificateR2.plus_pushed`,
  `minus_pushed`);
* `Xshadow`: the X tube (the X towers are not moved) contains the whole Whitney shadow.
H4 does not construct requests. -/
structure H4Output (Pk : PackageR3 B F) where
  H : ReturnedFamilyR3 Pk.J.toLegacy
  Hm : MinusReturned Pk.d.base
  Bproduced : ∀ i j, Produced (H.Bchosen i j)
  Xproduced : ∀ i j, Produced (H.Xchosen i j)
  Mproduced : ∀ i j, Produced (Hm.chosen i j)
  Bcovered : ∀ i j, Covered (H.Bchosen i j)
  Xcovered : ∀ i j, Covered (H.Xchosen i j)
  Mcovered : ∀ i j, Covered (Hm.chosen i j)
  Bcollar : ∀ i j, range (Pk.d.base.plus_pushed i j).collar ⊆ (H.Bchosen i j).tube.source
  Mcollar : ∀ i j, range (Pk.d.base.minus_pushed i j).collar ⊆ (Hm.chosen i j).tube.source
  Xshadow : ∀ i j, range (Pk.X.attachment i j).shadow ⊆ (H.Xchosen i j).tube.source

/-- OPEN. H4a for all requests of the package. -/
def H4aTarget (Pk : PackageR3 B F) : Prop :=
  (∀ i j, threadingTarget (Pk.J.Brequest i j)) ∧
  (∀ i j, threadingTarget (Pk.J.Xrequest i j)) ∧
  ∀ i j, threadingTarget (Pk.d.base.minusRequest i j)

/-- OPEN. H4b for all requests of the package. -/
def H4bTarget (Pk : PackageR3 B F) : Prop :=
  (∀ i j, returnTarget (Pk.J.Brequest i j) (range (Pk.d.base.plus_pushed i j).collar)) ∧
  (∀ i j, returnTarget (Pk.J.Xrequest i j) (range (Pk.X.attachment i j).shadow)) ∧
  ∀ i j, returnTarget (Pk.d.base.minusRequest i j) (range (Pk.d.base.minus_pushed i j).collar)

/-- H4 for one package. OPEN. -/
def H4TargetAt (Pk : PackageR3 B F) : Prop := Nonempty (H4Output Pk)

end H4

/-! ## H5 -/
section H5
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

/-- The set-level effect of ONE Whitney trick `h` on the pair `{p,q}` of intersection
points of the sheets `D`, `A`: both points are intersections, they are removed, and no
intersection is created or otherwise lost (F:3882–3883). -/
structure RemovesPair (h : W U → W U) (D A : Set (W U)) (p q : W U) : Prop where
  mem_p : p ∈ D ∩ A
  mem_q : q ∈ D ∩ A
  ne : p ≠ q
  result : h '' D ∩ A = (D ∩ A) \ {p, q}

/-- The moved passed descending sphere `k` of `X_i` (the set H6 reads). -/
def movedD (Pk : PackageR3 B F) (Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) (i : ℕ)
    (k : Fin (B.core.raw.Xhandles i).three) : Set (W U) :=
  (Xmove i).map 1 '' (Subtype.val '' range (Pk.N.descending i k))

/-- The moved augmented ascending carrier `a` (the set H6 reads): honest spheres fixed,
`K⁺_i` columns moved by `Bmove i`, `K⁻_{i+1}` columns by `Bmove (i+1)` (F:3898–3899). -/
def movedA (Pk : PackageR3 B F) (Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) (i : ℕ)
    (a : AIndex Pk.T i) : Set (W U) :=
  match a with
  | .inl _ => (Pk.T.withPostPass Pk.X).Xascending i a
  | .inr (.inl _) => (Bmove i).map 1 '' (Pk.T.withPostPass Pk.X).Xascending i a
  | .inr (.inr _) => (Bmove (i+1)).map 1 '' (Pk.T.withPostPass Pk.X).Xascending i a

/-- The region of the B motion of chunk `m` near its own level: `B_m` and the two slabs
that carry `N¹_m` (`SlabLevelsR2.N_in`; the bound of `BSystemR2.casson_support`). -/
def bRegion (Pk : PackageR3 B F) (m : ℕ) : Set (W U) :=
  (B.core.raw.B m).carrier ∪ (B.core.raw.slabs m (Pk.a.slabs.slab 0)).carrier ∪
    (B.core.raw.slabs m (Pk.a.slabs.slab 1)).carrier

/-- A coarser diagnostic bound for the B motion: the own region of the chunk, the `K⁺` tubes and
(chunks `i+1`) the `K⁻` tubes, which reach `M¹_i`. -/
def BRegionSupport (Pk : PackageR3 B F) (Ho : H4Output Pk)
    (Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) : Prop :=
  (Bmove 0).support ⊆ (⋃ j, (Ho.H.Bchosen 0 j).tube.box.target) ∪ bRegion Pk 0 ∧
  ∀ i, (Bmove (i+1)).support ⊆ (⋃ j, (Ho.H.Bchosen (i+1) j).tube.box.target) ∪
    (⋃ j, (Ho.Hm.chosen i j).tube.box.target) ∪ bRegion Pk (i+1)

/-- The lead's unchanged support contract: both return tracks and Casson support.
The larger own-region bound above is only a diagnostic consequence. -/
def BSupport (Pk : PackageR3 B F) (Ho : H4Output Pk)
    (Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) : Prop :=
  BsupportR2 Pk.d.base Ho.H Ho.Hm Bmove

/-- H5, B side (levels `N¹_m`). The fields of H3's `OneMoveActionR3`, with the same `BsupportR2` bound, and the boundary condition of the Whitney half.
* `half_casson`, `half_whitney`: `Bmove m` is the Casson isotopy on `[0,1/2]` and the
  Whitney motion `whitney m`, after the time-one Casson map, on `[1/2,1]`.
* `formula0`/`action0`: the towers of `B_0` are moved by the handle returned from the
  `K⁺` copy; `formula`/`action`: every tower of `B_{i+1}` by the handle returned from
  its `K⁻_{i+1}` copy. ONE formula per tower; no formula on `Ho.H.Bchosen (i+1) j`.
* `offB`: the conclusion (F:3884–3887), for the concatenated motion and the raw spheres.
* `plus_transport`: the moved `K⁺_m` points of `M¹_m` are flow transports. -/
structure BSide (Pk : PackageR3 B F) (Ho : H4Output Pk) where
  Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  whitney : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  half_casson : ∀ m (t : unitInterval) x,
    (Bmove m).map (firstHalf t) x = (Pk.a.bsys m).casson.map t x
  half_whitney : ∀ m (t : unitInterval) x,
    (Bmove m).map (secondHalf t) x = (whitney m).map t ((Pk.a.bsys m).casson.map 1 x)
  formula0 : ∀ j, C(unitInterval × ThreadingContract.CompactHandle
    ((Pk.T.Bconstructed 0).tree j) (Pk.J.Brequest 0 j).radius, W U)
  formula : ∀ i j, C(unitInterval × ThreadingContract.CompactHandle
    ((Pk.T.Bconstructed (i+1)).tree j) (Pk.d.base.minusRequest i j).radius, W U)
  start0 : ∀ j z, formula0 j (0,z) = ((Ho.H.Bchosen 0 j).returned.chart z).val
  start : ∀ i j z, formula i j (0,z) = ((Ho.Hm.chosen i j).returned.chart z).val
  action0 : ∀ j t z,
    (whitney 0).map t ((Ho.H.Bchosen 0 j).returned.chart z).val = formula0 j (t,z)
  action : ∀ i j t z,
    (whitney (i+1)).map t ((Ho.Hm.chosen i j).returned.chart z).val = formula i j (t,z)
  support : BSupport Pk Ho Bmove
  level : ∀ m t, (whitney m).map t '' (Pk.T.N m 7) = Pk.T.N m 7
  boundary : ∀ m t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth m 7) →
    (whitney m).map t x = x
  offB : ∀ m k j, Disjoint ((Bmove m).map 1 '' (Pk.T.withPostPass Pk.X).Bdescending m k)
    ((Pk.T.withPostPass Pk.X).Bascending m j)
  plus_transport : ∀ m, AlongFlow F.flow
    (fun x : (Pk.a.ksrc m).plusCore => (Bmove m).map 1 x.val)
    (fun x => (Bmove m).map 1 ((Pk.T.Xsystem m).pushPlus ((Pk.a.ksrc m).plusIso x)).val)

/-- H5, X side (levels `M²_i`, F:3882 "at all the levels `N¹_i` and `M²_i`"), for a
given B motion: ONE formula per X tower on its returned chart (the X towers are not
moved by H4), support in the X tubes, and the conclusion `delta` (F:3896–3900). -/
structure XSide (Pk : PackageR3 B F) (Ho : H4Output Pk)
    (Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) where
  Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  formula : ∀ i j, C(unitInterval × ThreadingContract.CompactHandle
    ((Pk.X.XT i).tree j) (Pk.J.Xrequest i j).radius, W U)
  start : ∀ i j z, formula i j (0,z) = ((Ho.H.Xchosen i j).returned.chart z).val
  action : ∀ i j t z,
    (Xmove i).map t ((Ho.H.Xchosen i j).returned.chart z).val = formula i j (t,z)
  support : ∀ i, (Xmove i).support ⊆ ⋃ j, (Ho.H.Xchosen i j).tube.box.target
  boundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.M2smooth i) →
    (Xmove i).map t x = x
  level : ∀ i t, (Xmove i).map t '' (Pk.T.M2 i) = Pk.T.M2 i
  local_supports : LocallyFinite (fun i => (Bmove i).support ∪ (Xmove i).support)
  delta : ∀ i k a,
    (Pk.N.matching i k = a → ∃ p, movedD Pk Xmove i k ∩ movedA Pk Bmove i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
        (movedA Pk Bmove i a) (movedD Pk Xmove i k) p)) ∧
    (Pk.N.matching i k ≠ a → Disjoint (movedD Pk Xmove i k) (movedA Pk Bmove i a))

/-- The output of H5: the ambient isotopy `ℓ` (F:3883), chunk by chunk. -/
structure H5Output (Pk : PackageR3 B F) (Ho : H4Output Pk) where
  b : BSide Pk Ho
  x : XSide Pk Ho b.Bmove

/-- What H6 reads of an H5 output. -/
def H5Output.movedTrace {Pk : PackageR3 B F} {Ho : H4Output Pk} (I : H5Output Pk Ho) (i : ℕ)
    (k : Fin (B.core.raw.Bhandles i).three) : Set (W U) :=
  (I.b.Bmove i).map 1 '' B.core.BhandleTrace i k
def H5Output.removed {Pk : PackageR3 B F} {Ho : H4Output Pk} (I : H5Output Pk Ho) (i : ℕ) :
    Set (W U) := ⋃ k, I.movedTrace i k
def H5Output.added {Pk : PackageR3 B F} {Ho : H4Output Pk} (I : H5Output Pk Ho) (i : ℕ) :
    Set (W U) := ⋃ k, I.movedTrace (i+1) k

/-- OPEN. H5, B side. -/
def H5BTarget (Pk : PackageR3 B F) (Ho : H4Output Pk) : Prop := Nonempty (BSide Pk Ho)

/-- OPEN. H5, X side, for ONE given B side (not claimed for every B side). -/
def H5XTarget {Pk : PackageR3 B F} {Ho : H4Output Pk} (b : BSide Pk Ho) : Prop :=
  Nonempty (XSide Pk Ho b.Bmove)

/-- H5 for one package and one H4 output. OPEN. -/
def H5TargetAt (Pk : PackageR3 B F) (Ho : H4Output Pk) : Prop := Nonempty (H5Output Pk Ho)

end H5

/-! ## Frozen statements -/
section Statements

/-- FROZEN H4 statement: every H3 revision-3 package has returned charts for all its
requests. -/
def H4Statement {U : Opens P} (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F),
    H4TargetAt Pk

/-- FROZEN H5 statement: every H4 output of every package carries a Whitney action. -/
def H5Statement {U : Opens P} (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F)
    (Ho : H4Output Pk), H5TargetAt Pk Ho

/-- FROZEN joint statement, as the chain H3 → H6 uses it: for every package SOME H4
output carries a Whitney action. Implied by `H4Statement` and `H5Statement`. -/
def H45Statement {U : Opens P} (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F),
    ∃ Ho : H4Output Pk, H5TargetAt Pk Ho

end Statements
end Poincare4D.H45
