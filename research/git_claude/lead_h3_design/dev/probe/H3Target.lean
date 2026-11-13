import H2R5ReindexR21
import H2R5PortReductions

/-!
# §10 H3 on the R2.1 blueprint — FROZEN statements (LEAD-CL-H3-DESIGN)

Definitions and targets ONLY. The original theorem is INCOMPLETE. Nothing is proved to
exist. Freedman 1982 pp. 448–450 (lines 3761–3878 of the text file); see `SPEC.md`.

Input: `B : BlueprintR21 O` (H2 revision 2.1) and nothing else. Output: `Package B`, the
bridge data `(T, N, C, X, J)` over `B.core` with four certificates.

* H3a  `H3aCertificate`: sheets after Casson moves, B tower coverage, K provenance, the
  augmented D/A system, mini-slab containments.
* H3b  `AugmentedNonsingular`; `ExchangedComplex` (the chain-level shadow of the
  six-dimensional exchanged chunk; see the WARNING there).
* H3c  `HandlePassCertificate`: the passed spheres are the attaching spheres of an
  exported handle structure of the SAME chunk with the changed incidence.
* H3d  `H3dCertificate`: X towers not moved, negligibility, B tower attachments.

All certificates are NECESSARY conditions. What is still not statable (orientation of
signs, surgery and flow provenance of K, group-ring pairings, Lemma 10.2) enters the
sub-targets through ONE explicit slot, `Provenance`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21 PresentationExportR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-! ## Sheets, signed intersections, tower coverage (generic in the level `S`) -/
section Sheets
variable {S : Set (W U)} {κ ι : Type}

/-- A sheet intersection of `d k` and `a j`: a pair of preimages (as the bridge's
`SheetIntersection`). -/
structure SheetHit (d : κ → C(Sphere2,S)) (a : ι → C(Sphere2,S)) (k : κ) (j : ι) where
  x : Sphere2
  y : Sphere2
  equal : d k x = a j y

abbrev SheetEvent (d : κ → C(Sphere2,S)) (a : ι → C(Sphere2,S)) :=
  Σ k : κ, Σ j : ι, SheetHit d a k j

/-- Finitely many intersections, each a standard transverse point of the level, with
`±1` labels. CAVEAT: agreement of the labels with local orientations is NOT stated
(open leaf O-a5; intended notion `Thm51Rows34.R2.intersectionSign`). -/
structure SignedSheets (d : κ → C(Sphere2,S)) (a : ι → C(Sphere2,S)) where
  finite : ∀ k j, Fintype (SheetHit d a k j)
  sign : ∀ k j, SheetHit d a k j → ℤ
  sign_unit : ∀ k j p, sign k j p = 1 ∨ sign k j p = -1
  transverse : ∀ k j (p : SheetHit d a k j),
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 S
      (Subtype.val '' range (a j)) (Subtype.val '' range (d k)) (d k p.x).val)

/-- Two intersections of the SAME two sheets with opposite labels and clean embedded
sheet arcs (the bridge's `WhitneyPair`, without an excess condition). -/
structure SheetPair {d : κ → C(Sphere2,S)} {a : ι → C(Sphere2,S)} (σ : SignedSheets d a) where
  k : κ
  j : ι
  first : SheetHit d a k j
  second : SheetHit d a k j
  distinct : first ≠ second
  opposite : σ.sign k j first = -σ.sign k j second
  dArc : C(unitInterval, Sphere2)
  aArc : C(unitInterval, Sphere2)
  d_start : dArc 0 = first.x
  d_end : dArc 1 = second.x
  a_start : aArc 0 = second.y
  a_end : aArc 1 = first.y
  d_embedded : IsEmbedding dArc
  a_embedded : IsEmbedding aArc
  d_clean : ∀ t : unitInterval, 0 < t.val → t.val < 1 → ∀ j' y, d k (dArc t) ≠ a j' y
  a_clean : ∀ t : unitInterval, 0 < t.val → t.val < 1 → ∀ k' x, a j (aArc t) ≠ d k' x

def SheetPair.event {d : κ → C(Sphere2,S)} {a : ι → C(Sphere2,S)} {σ : SignedSheets d a}
    (p : SheetPair σ) (b : Bool) : SheetEvent d a := ⟨p.k, p.j, if b then p.second else p.first⟩

/-- Every tower pairs two intersections; the tower ends are in bijection with ALL
intersections (Freedman 3772–3774: towers "pairing the intersections"). -/
structure TowerCoverage {d : κ → C(Sphere2,S)} {a : ι → C(Sphere2,S)} (σ : SignedSheets d a)
    (F : TowerFamily S) where
  pair : Fin F.count → SheetPair σ
  coverage : (Fin F.count × Bool) ≃ SheetEvent d a
  coverage_eq : ∀ j b, coverage (j,b) = (pair j).event b

/-- Root loop and shadow annulus of a framed tower on a `SheetPair`: the bridge's
`WhitneyAttachment`, for arbitrary sheets. The Whitney-framing comparison is NOT stated. -/
structure SheetAttachment {R : OriginalRealization U} {d : κ → C(Sphere2,S)}
    {a : ι → C(Sphere2,S)} {σ : SignedSheets d a} (p : SheetPair σ) {Q : LevelTree}
    (F : ThreadingContract.ActualFramedTower R S Q) where
  root : C(unitInterval, CoreCassonTarget.OpenAttachingRegion Q)
  root_closed : root 0 = root 1
  root_normal_zero : ∀ t, ((root t).2 : ℂ) = 0
  root_covers : ∀ z : CoreCassonTarget.OpenAttachingRegion Q, (z.2 : ℂ) = 0 → ∃ t, root t = z
  root_simple : Set.InjOn root {t : unitInterval | t.val < 1}
  loop : C(unitInterval, S)
  d_half : ∀ t : unitInterval,
    loop ⟨t.val / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩ = d p.k (p.dArc t)
  a_half : ∀ t : unitInterval,
    loop ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩ =
      a p.j (p.aArc t)
  shadow : C(unitInterval × unitInterval, S)
  shadow_root : ∀ t, shadow (0,t) = F.framed.tower.e (ThreadingContract.rootOpenIn Q (root t))
  shadow_loop : ∀ t, shadow (1,t) = loop t
  shadow_closed : ∀ s, shadow (s,0) = shadow (s,1)

end Sheets

/-! ## H3a -/
section Middle
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- The B system of chunk `i` (Freedman 3763–3774).
* `casson`: the Casson moves of Lemma 10.1 as an ambient isotopy preserving
  `N^{1/7} = T.N i 1`. DESIGN CHOICE: only the descending spheres move.
* `d`, `a`: the sheets, as maps into `N¹ = T.N i 7`; `d` lies in `N^{1/7}`.
* `signs`, `cover`: all intersections are transverse and paired by `T.Bconstructed i`.
* `negligible`: sheets and towers are π₁-negligible in `N¹`. -/
structure BSystem (T : RawMiddle Bc) (i : ℕ) where
  casson : Section10SkeletonR2.AmbientIsotopyR2 U
  casson_level : ∀ t, casson.map t '' (T.N i 1) = T.N i 1
  casson_boundary : ∀ t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 1) →
    casson.map t x = x
  d : Fin (Bc.raw.Bhandles i).three → C(Sphere2, T.N i 7)
  a : Fin (Bc.raw.Bhandles i).two → C(Sphere2, T.N i 7)
  d_eq : ∀ k s, (d k s).val = casson.map 1 ((Bc.raw.Bhandles i).descending k s).val
  a_eq : ∀ j s, (a j s).val = ((Bc.raw.Bhandles i).ascending j s).val
  d_first : ∀ k s, (d k s).val ∈ T.N i 1
  signs : SignedSheets d a
  cover : TowerCoverage signs (T.Bconstructed i)
  negligible : Pi1Negligible (X := T.N i 7)
    {x | (∃ k, x ∈ range (d k)) ∨ (∃ j, x ∈ range (a j)) ∨
      ∃ t, x ∈ range ((T.Bconstructed i).tower t).e}

/-- Provenance of `K⁺_i`, `K⁻_i` (Freedman 3819–3828), consequences only.
* `plusIndex`, `minusIndex`: a component of `K⁺` is one ascending sphere of `B_i`
  with tubes and towers; a component of `K⁻` is one descending sphere.
* The pushes into `M¹_i` are embeddings with disjoint images, off the honest spheres.
* `thread_level`, `thread_in_plus`: `T.Bthread i j` is the copy of tower `j` inside the
  pushed `K⁺_i`. The copy inside `K⁻_i` (in `M¹_{i-1}`) has NO slot in `RawMiddle`. -/
structure KSystem (T : RawMiddle Bc) (i : ℕ) where
  plusIndex : ConnectedComponents (T.K.plus i) ≃ Fin (Bc.raw.Bhandles i).two
  minusIndex : ConnectedComponents (T.K.minus i) ≃ Fin (Bc.raw.Bhandles i).three
  pushPlus_embedding : IsEmbedding (T.Xsystem i).pushPlus
  pushMinus_embedding : IsEmbedding (T.Xsystem i).pushMinus
  push_disjoint : Disjoint (range (T.Xsystem i).pushPlus) (range (T.Xsystem i).pushMinus)
  honest_disjoint : ∀ j : Fin (Bc.raw.Xhandles i).two,
    Disjoint (range ((T.Xsystem i).ascending (Sum.inl j)))
      (range (T.Xsystem i).pushPlus ∪ range (T.Xsystem i).pushMinus)
  thread_level : T.BthreadLevel i = T.M1 i
  thread_in_plus : ∀ j x, ((T.Bthread i j).e x).val ∈
    Subtype.val '' range (T.Xsystem i).pushPlus

/-- The augmented D/A system in `M¹_i` (Freedman 3824–3836).
* `transverse`: every recorded hit is a standard transverse point of `M¹_i`.
* `honest_block`: on the honest ascending spheres of `X_i` the coefficient map is the
  canonical incidence of `X_i` (through `middleLevelRegularTarget`).
* `A_negligible`, `D_negligible`: the two collections are separately π₁-negligible. -/
structure XCertificate (T : RawMiddle Bc) (i : ℕ) where
  transverse : ∀ k a p, p ∈ (T.unverifiedCoefficients i).hits k a →
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M1 i)
      (Subtype.val '' (T.Xsystem i).ascendingCarrier a)
      (Subtype.val '' range ((T.Xsystem i).descending k)) p.val)
  honest_block : ∀ (v : Fin (Bc.raw.Xhandles i).three → ℤ) (j : Fin (Bc.raw.Xhandles i).two),
    (T.unverifiedCoefficients i).intersectionMap v (Sum.inl j) = (Bc.raw.Xhandles i).boundary v j
  A_negligible : Pi1Negligible (X := T.M1 i) (⋃ a, (T.Xsystem i).ascendingCarrier a)
  D_negligible : Pi1Negligible (X := T.M1 i) (⋃ k, range ((T.Xsystem i).descending k))

/-- Mini-slab containments (Freedman 3763–3772, 3823, 3842–3848). NECESSARY ONLY: the
levels are not identified as middle levels of the unions. The slab superscripts are not
legible in the source; probable reading `nSlab = (1,2)`, `mSlab = 4`, `mSlab' = 3`,
`eSlab = eSlab' = 5`. Only the shape (which chunk index each slab has) is committed. -/
structure SlabLevels (T : RawMiddle Bc) where
  nSlab : Fin 2 → Fin Bc.raw.slabCount
  mSlab : Fin Bc.raw.slabCount
  mSlab' : Fin Bc.raw.slabCount
  eSlab : Fin Bc.raw.slabCount
  eSlab' : Fin Bc.raw.slabCount
  N_in : ∀ i, T.N i 7 ⊆ (Bc.raw.B i).carrier ∪ ⋃ s, (Bc.raw.slabs i (nSlab s)).carrier
  N_middle : ∀ i, T.N i 7 ∩ (Bc.raw.B i).carrier = (Bc.raw.Bhandles i).middle
  M1_in : ∀ i, T.M1 i ⊆ (Bc.raw.X i).carrier ∪ (Bc.raw.slabs i mSlab).carrier ∪
    (Bc.raw.slabs (i+1) mSlab').carrier
  M1_middle : ∀ i, T.M1 i ∩ (Bc.raw.X i).carrier = (Bc.raw.Xhandles i).middle
  M2_in : ∀ i, T.M2 i ⊆ (Bc.raw.X i).carrier ∪ (Bc.raw.slabs i mSlab).carrier ∪
    (Bc.raw.slabs (i+1) mSlab').carrier ∪ (Bc.raw.slabs i eSlab).carrier ∪
    (Bc.raw.slabs (i+1) eSlab').carrier

/-- H3a certificate of a raw middle phase. -/
structure H3aCertificate (T : RawMiddle Bc) where
  slabs : SlabLevels T
  bsys : ∀ i, BSystem T i
  ksys : ∀ i, KSystem T i
  xsys : ∀ i, XCertificate T i

/-! ## H3b -/

/-- H3b: the integral augmented pairing of every `X_i` is nonsingular (Freedman
3837–3838, 3851–3869). Same Prop as `AugmentedNonsingularTargetR3`, on `RawMiddle`. -/
def AugmentedNonsingular (T : RawMiddle Bc) : Prop :=
  ∀ i, (T.unverifiedCoefficients i).Nonsingular

/-- Chain-level shadow of the six-dimensional exchanged chunk `Z̄_i` (Freedman
3852–3868): a finite free complex `C₃ → C₂` with bijective boundary, re-indexed onto the
coefficient map. WARNING: `boundary` is a FREE field, so the existence of this record is
EQUIVALENT to nonsingularity (`exchangedComplex_iff`). It has content only once
`boundary` is the cellular boundary of an actual six-dimensional object; no such object
exists in the environment (open leaf O-b1). -/
structure ExchangedComplex {Z : RelTriad U} {Q : Relative23 Z}
    {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ} {S : Set (W U)}
    {F : Section10SkeletonR2.XSystemR2 Q K i S}
    (q : Section10SkeletonR2.SignedIntersectionsR2 F) where
  three : ℕ
  two : ℕ
  boundary : (Fin three → ℤ) →ₗ[ℤ] (Fin two → ℤ)
  acyclic : Bijective boundary
  d : Fin three ≃ Fin Q.three
  a : Fin two ≃ Section10SkeletonR2.AIndexR2 Q K i
  identification : ∀ (v : Fin Q.three → ℤ) (j : Section10SkeletonR2.AIndexR2 Q K i),
    boundary (fun k => v (d k)) (a.symm j) = q.intersectionMap v j

def exchangedComplexTarget (T : RawMiddle Bc) : Prop :=
  ∀ i, Nonempty (ExchangedComplex (T.unverifiedCoefficients i))

/-- The algebraic content of `PassNormalization.basis/matching/delta`, for any integer
matrix. Equivalent to bijectivity (`passNormalForm_iff`). -/
def PassNormalForm {n : ℕ} {α : Type} (M : (Fin n → ℤ) →ₗ[ℤ] (α → ℤ)) : Prop :=
  ∃ (basis : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (matching : Fin n ≃ α),
    ∀ v a, M (basis v) a = v (matching.symm a)

/-! ## H3c -/

/-- H3c certificate (Freedman 3838–3839): the handle passes are ACTUAL.
`passed i` is a second 2/3-handle presentation of the SAME triad `X_i`, exported on
R2.1, with the same middle level and ascending spheres; its descending spheres are the
passed spheres of `N`; its incidence is the old incidence after the basis change.
`transverse`: all post-pass sheet intersections are standard transverse points of `M²`. -/
structure HandlePassCertificate {T : RawMiddle Bc} (N : PassNormalization T)
    (C : PostPassConfiguration N) where
  passed : ∀ i, Relative23 (Bc.raw.X i)
  passedExport : ∀ i, PresentationExportR21 (passed i)
  three_eq : ∀ i, (passed i).three = (Bc.raw.Xhandles i).three
  two_eq : ∀ i, (passed i).two = (Bc.raw.Xhandles i).two
  middle_eq : ∀ i, (passed i).middle = (Bc.raw.Xhandles i).middle
  ascending_eq : ∀ i (j : Fin (passed i).two) s, ((passed i).ascending j s).val =
    ((Bc.raw.Xhandles i).ascending (Fin.cast (two_eq i) j) s).val
  descending_eq : ∀ i (k : Fin (passed i).three) s, ((passed i).descending k s).val =
    (N.descending i (Fin.cast (three_eq i) k) s).val
  boundary_eq : ∀ i (v : Fin (Bc.raw.Xhandles i).three → ℤ) (j : Fin (passed i).two),
    (passed i).boundary (fun k => v (Fin.cast (three_eq i) k)) j =
      (Bc.raw.Xhandles i).boundary (N.basis i v) (Fin.cast (two_eq i) j)
  transverse : ∀ i k a (p : SheetIntersection N i k a),
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (Subtype.val '' range (ascending T i a)) (Subtype.val '' range (N.descending i k))
      (N.descending i k p.d).val)

/-! ## H3d -/

/-- H3d certificate (Freedman 3842–3850, 3870–3878).
* `not_moved`, `same_height`: the X towers are threaded where they were built.
* `negligible`: `{D} ∪ {A} ∪ {T'}` is π₁-negligible in `M²_i`.
* `Battachment`: the target frame of every B tower is attached to its sheet pair. -/
structure H3dCertificate {T : RawMiddle Bc} (A : H3aCertificate T) {N : PassNormalization T}
    {C : PostPassConfiguration N} (X : PostPassTowers N C) (J : RequestFamily N C X) where
  not_moved : ∀ i j, X.sourceFrame i j = X.targetFrame i j
  same_height : ∀ i j, (J.Xmorse i j).sourceHeight = (J.Xmorse i j).targetHeight
  negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range (N.descending i k)) ∨ (∃ a, x ∈ range (ascending T i a)) ∨
      ∃ t, x ∈ range ((X.XT i).tower t).e}
  Battachment : ∀ i j, SheetAttachment ((A.bsys i).cover.pair j) (J.BtargetFrame i j)

/-- The one slot for what the certificates cannot state yet: "this certified middle
phase / this pass is the one Freedman constructs" (orientation of the signs, surgery
and flow provenance of `K`, group-ring pairings, Lemma 10.2). The assembly holds for
EVERY choice of the slot; choosing it is the remaining design debt of H3. -/
structure Provenance (Bc : BlueprintCore E) where
  middle : ∀ T : RawMiddle Bc, H3aCertificate T → Prop
  pass : ∀ {T : RawMiddle Bc}, H3aCertificate T → ∀ N : PassNormalization T,
    PostPassConfiguration N → Prop

end Middle

/-! ## Package and targets over the R2.1 blueprint -/
section Targets
variable {R : OriginalRealization U} {O : H1.H1Output R}

/-- The output of H3 for one R2.1 blueprint: exactly the data the request bridge
(`PostPassTowers`, `RequestFamily`) and the H6 port (`WhitneyActionR3 (N.toLegacy X)`)
are indexed by, with the four certificates. -/
structure Package (B : BlueprintR21 O) where
  T : RawMiddle B.core
  a : H3aCertificate T
  nonsingular : AugmentedNonsingular T
  N : PassNormalization T
  C : PostPassConfiguration N
  c : HandlePassCertificate N C
  X : PostPassTowers N C
  J : RequestFamily N C X
  d : H3dCertificate a X J

/-- What H3 may assume of the blueprint: the two load-bearing H2 targets and the two
separate open Props written for H3 (`middleLevelRegularTarget`, `slabConventionR21`). -/
def Hypotheses (B : BlueprintR21 O) : Prop :=
  H2R5.classToTailTargetR21 B ∧ H2R5.chunkMorseProvenanceTargetR21 B ∧
  H2R5.middleLevelRegularTarget B ∧ H2R5.slabConventionR21 B

/-- OPEN. H3a: a certified raw middle phase of the designated provenance. -/
def H3aTarget (B : BlueprintR21 O) (G : Provenance B.core) : Prop :=
  ∃ (T : RawMiddle B.core) (a : H3aCertificate T), G.middle T a

/-- OPEN. H3b: nonsingularity of every such phase. -/
def H3bTarget (B : BlueprintR21 O) (G : Provenance B.core) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificate T), G.middle T a → AugmentedNonsingular T

/-- OPEN. H3c: certified handle passes for every nonsingular such phase. -/
def H3cTarget (B : BlueprintR21 O) (G : Provenance B.core) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificate T), G.middle T a → AugmentedNonsingular T →
    ∃ (N : PassNormalization T) (C : PostPassConfiguration N),
      G.pass a N C ∧ Nonempty (HandlePassCertificate N C)

/-- OPEN. H3d: post-pass X towers and the request family for every such pass. -/
def H3dTarget (B : BlueprintR21 O) (G : Provenance B.core) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificate T) (N : PassNormalization T)
    (C : PostPassConfiguration N), G.middle T a → G.pass a N C →
    Nonempty (HandlePassCertificate N C) →
    ∃ (X : PostPassTowers N C) (J : RequestFamily N C X), Nonempty (H3dCertificate a X J)

/-- H3 for one blueprint. OPEN. -/
def H3TargetAt (B : BlueprintR21 O) : Prop := Nonempty (Package B)

/-- FROZEN H3 statement: every R2.1 blueprint of every H1 output that satisfies the
H2-side hypotheses has an H3 package. NECESSARY ONLY (the certificates are). -/
def H3Target (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O), Hypotheses B → H3TargetAt B

end Targets
end Poincare4D.H3
