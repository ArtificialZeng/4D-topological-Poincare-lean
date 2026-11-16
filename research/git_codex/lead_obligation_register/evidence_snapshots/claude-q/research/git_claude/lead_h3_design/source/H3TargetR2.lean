import H3Assembly
import R34IntersectionDefs

/-!
# §10 H3, revision 2 — FROZEN statements (LEAD-CL-H3-DESIGN, answer to review R1–R8)

Definitions and targets ONLY. The original theorem is INCOMPLETE. Nothing is proved to
exist. `H3Target.lean` (revision 1) is unchanged; this file supersedes its certificates,
package and targets. Freedman line numbers are those of the current text file.

* R2: every intersection sign is DERIVED from oriented immersion data
  (`Thm51Rows34.R2.intersectionSign`); the bridge's free sign fields are tied to it.
* R3: towers, shadows, tower copies, sheets are pairwise disjoint as Freedman needs.
* R1: the provenance `G0middle`/`G0pass` is FIXED (no slot) and stored in `PackageR2`.
  It says where `K` comes from: surgery of `{d} ∪ {a} ∪ towers` and the gradient flow.
* R4: the `K⁻_{i+1}` copies of the towers of `B_{i+1}` in `M¹_i`, their requests and
  attachments; `BsupportR2` is the support statement proposed to H5.
* R5: `EvenConvention` and the direction `dir i` of every push.
* R6: `casson_support`, injective slab indices; `M8` is located by a lemma.
* R7: `exchangedChainTarget`.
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

/-! ## Oriented sheets (R2) and clean attachments (R3), generic in the level -/
section Sheets
variable {S : Set (W U)} {κ ι : Type}

/-- The union of all sheets. -/
def sheetUnion (d : κ → C(Sphere2,S)) (a : ι → C(Sphere2,S)) : Set S :=
  {x | (∃ k, x ∈ range (d k)) ∨ ∃ j, x ∈ range (a j)}

/-- R2. Oriented smooth immersion data of all sheets in ONE oriented ambient, every
intersection transverse in the oriented sense. There is NO sign field. -/
structure OrientedSheets (M : IntersectionAmbient S) (d : κ → C(Sphere2,S))
    (a : ι → C(Sphere2,S)) where
  D : ∀ k, ImmersedSurface M (d k)
  A : ∀ j, ImmersedSurface M (a j)
  D_regular : ∀ k x, x ∈ (D k).source.regular
  A_regular : ∀ j y, y ∈ (A j).source.regular
  finite : ∀ k j, Fintype (SheetHit d a k j)
  transverse : ∀ k j (p : SheetHit d a k j), TransverseAt (D k) (A j) p.x p.y
  standard : ∀ k j (p : SheetHit d a k j),
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 S
      (Subtype.val '' range (a j)) (Subtype.val '' range (d k)) (d k p.x).val)

/-- The oriented local intersection number (first sheet `d`, second sheet `a`). -/
def OrientedSheets.sign {M : IntersectionAmbient S} {d : κ → C(Sphere2,S)}
    {a : ι → C(Sphere2,S)} (o : OrientedSheets M d a) (k : κ) (j : ι) (p : SheetHit d a k j) : ℤ :=
  intersectionSign (o.D k) (o.A j) p.x p.y

theorem OrientedSheets.sign_unit {M : IntersectionAmbient S} {d : κ → C(Sphere2,S)}
    {a : ι → C(Sphere2,S)} (o : OrientedSheets M d a) (k : κ) (j : ι) (p : SheetHit d a k j) :
    o.sign k j p = 1 ∨ o.sign k j p = -1 := by
  unfold OrientedSheets.sign intersectionSign
  split <;> simp

/-- The revision-1 record with DERIVED signs. -/
def OrientedSheets.signed {M : IntersectionAmbient S} {d : κ → C(Sphere2,S)}
    {a : ι → C(Sphere2,S)} (o : OrientedSheets M d a) : SignedSheets d a where
  finite := o.finite
  sign := o.sign
  sign_unit := o.sign_unit
  transverse := o.standard

/-- R3. An attachment whose shadow annulus is embedded, meets the sheets only in its
Whitney loop (`s = 1`) and the towers of the family only in its root circle (`s = 0`). -/
structure CleanAttachment {R : OriginalRealization U} {d : κ → C(Sphere2,S)}
    {a : ι → C(Sphere2,S)} {σ : SignedSheets d a} (p : SheetPair σ) {Q : LevelTree}
    (F : ThreadingContract.ActualFramedTower R S Q) (Fam : TowerFamily S)
    extends SheetAttachment p F where
  shadow_injective : Set.InjOn shadow {st : unitInterval × unitInterval | st.2.val < 1}
  shadow_off_sheets : ∀ s t : unitInterval, s.val < 1 → shadow (s,t) ∉ sheetUnion d a
  shadow_off_towers : ∀ s t : unitInterval, 0 < s.val → ∀ j, shadow (s,t) ∉ range (Fam.tower j).e

end Sheets

/-! ## Gradient flow pushes (R1, R4, R5) -/
section Flow
variable {R : OriginalRealization U}

/-- `finish x` is reached from `start x` along the flow line of `Φ`, in continuous time,
through a segment inside the flow domain (Freedman 3822–3825: "pushing via the associated
gradient-like Morse flow", "without meeting any singularity"). -/
structure AlongFlow (Φ : ThreadingContract.LocalMorseFlow R) {X : Type} [TopologicalSpace X]
    (start finish : X → W U) where
  time : C(X, ℝ)
  segment : ∀ (t : unitInterval) (x : X), ((t : ℝ) * time x, start x) ∈ Φ.domain
  arrive : ∀ x, finish x = Φ.map (time x) (start x)

/-- R5. The direction of the handle structure of chunk `i` relative to the flow:
`+1` for odd `i`, `-1` (upside-down, Freedman 3766–3767) for even `i`. -/
def dir (i : ℕ) : ℝ := if i % 2 = 1 then 1 else -1

/-- R5. Blueprint/flow hypothesis: a flow line from the lower to the upper face of `B_i`
or `X_i` runs forward for odd `i` and backward for even `i`. So `Bhandles i`, `Xhandles i`
ARE the structures Freedman turns upside-down when `i` is even. -/
def EvenConvention {E : Section10SkeletonR2.ImprovedEndsR2 R} (Bc : BlueprintCore E)
    (Φ : ThreadingContract.LocalMorseFlow R) : Prop :=
  ∀ i, (∀ x ∈ (Bc.raw.B i).lower, ∀ t, (t,x) ∈ Φ.domain → Φ.map t x ∈ (Bc.raw.B i).upper →
      0 < dir i * t) ∧
    (∀ x ∈ (Bc.raw.X i).lower, ∀ t, (t,x) ∈ Φ.domain → Φ.map t x ∈ (Bc.raw.X i).upper →
      0 < dir i * t)

end Flow

/-! ## Oriented augmented system (R2), generic -/
section Augmented
variable {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ}
  {S S₂ : Set (W U)}

/-- R2. Orientation data of the augmented D/A system, in ONE oriented ambient of the
larger level `S₂` (so that the passed spheres can be compared later). Honest spheres
are oriented everywhere; a `K` component on its main section, which is connected. -/
structure AugmentedOrientation (F : Section10SkeletonR2.XSystemR2 Q K i S) (h : S ⊆ S₂) where
  ambient : IntersectionAmbient S₂
  D : ∀ k, ImmersedSurface ambient ((inc S S₂ h).comp (F.descending k))
  A : ∀ α, ImmersedSurface ambient ((inc S S₂ h).comp (F.ascending α))
  D_regular : ∀ k x, x ∈ (D k).source.regular
  A_regular : ∀ α y, y ∈ F.mainSection α → y ∈ (A α).source.regular
  main_connected : ∀ α, IsPreconnected (F.mainSection α)

/-- R2. The recorded signs ARE the oriented local intersection numbers. -/
def AugmentedOrientation.Agrees {F : Section10SkeletonR2.XSystemR2 Q K i S} {h : S ⊆ S₂}
    (o : AugmentedOrientation F h) (q : Section10SkeletonR2.SignedIntersectionsR2 F) : Prop :=
  ∀ k α (x : Sphere2) (y : F.domain α), y ∈ F.mainSection α →
    F.descending k x = F.ascending α y →
    TransverseAt (o.D k) (o.A α) x y ∧
      q.sign k α (F.descending k x) = intersectionSign (o.D k) (o.A α) x y

end Augmented

/-! ## H3a, revision 2 -/
section Middle
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- R6. Slab containments with pairwise DISTINCT slab indices: `slab 0, slab 1` for
`N¹_i`; `slab 2` (index `i`) and `slab 3` (index `i+1`) for `M¹_i`; `slab 4` (indices
`i` and `i+1`) in addition for `M²_i`. Probable reading `S¹,S²,S⁴,S³,S⁵`. -/
structure SlabLevelsR2 (T : RawMiddle Bc) where
  slab : Fin 5 → Fin Bc.raw.slabCount
  slab_injective : Injective slab
  N_in : ∀ i, T.N i 7 ⊆ (Bc.raw.B i).carrier ∪ (Bc.raw.slabs i (slab 0)).carrier ∪
    (Bc.raw.slabs i (slab 1)).carrier
  N_middle : ∀ i, T.N i 7 ∩ (Bc.raw.B i).carrier = (Bc.raw.Bhandles i).middle
  M1_in : ∀ i, T.M1 i ⊆ (Bc.raw.X i).carrier ∪ (Bc.raw.slabs i (slab 2)).carrier ∪
    (Bc.raw.slabs (i+1) (slab 3)).carrier
  M1_middle : ∀ i, T.M1 i ∩ (Bc.raw.X i).carrier = (Bc.raw.Xhandles i).middle
  M2_in : ∀ i, T.M2 i ⊆ (Bc.raw.X i).carrier ∪ (Bc.raw.slabs i (slab 2)).carrier ∪
    (Bc.raw.slabs (i+1) (slab 3)).carrier ∪ (Bc.raw.slabs i (slab 4)).carrier ∪
    (Bc.raw.slabs (i+1) (slab 4)).carrier

/-- The B system of chunk `i`, revision 2 (Freedman 3768–3781).
R6 `casson_support`; R2 `ambient`, `sheets` (derived signs); R3 `towers_off_sheets`. -/
structure BSystemR2 (T : RawMiddle Bc) (L : SlabLevelsR2 T) (i : ℕ) where
  casson : Section10SkeletonR2.AmbientIsotopyR2 U
  casson_level : ∀ t, casson.map t '' (T.N i 1) = T.N i 1
  casson_boundary : ∀ t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 1) →
    casson.map t x = x
  casson_support : casson.support ⊆ (Bc.raw.B i).carrier ∪
    (Bc.raw.slabs i (L.slab 0)).carrier ∪ (Bc.raw.slabs i (L.slab 1)).carrier
  d : Fin (Bc.raw.Bhandles i).three → C(Sphere2, T.N i 7)
  a : Fin (Bc.raw.Bhandles i).two → C(Sphere2, T.N i 7)
  d_eq : ∀ k s, (d k s).val = casson.map 1 ((Bc.raw.Bhandles i).descending k s).val
  a_eq : ∀ j s, (a j s).val = ((Bc.raw.Bhandles i).ascending j s).val
  d_first : ∀ k s, (d k s).val ∈ T.N i 1
  ambient : IntersectionAmbient (T.N i 7)
  sheets : OrientedSheets ambient d a
  cover : TowerCoverage sheets.signed (T.Bconstructed i)
  towers_off_sheets : ∀ t x, ((T.Bconstructed i).tower t).e x ∉ sheetUnion d a
  negligible : Pi1Negligible (X := T.N i 7)
    (sheetUnion d a ∪ ⋃ t, range ((T.Bconstructed i).tower t).e)

/-- The tubes of the post-Casson descending spheres, and of the ascending spheres. -/
def BSystemR2.dTubes {T : RawMiddle Bc} {L : SlabLevelsR2 T} {i : ℕ} (b : BSystemR2 T L i) :
    Set (W U) :=
  ⋃ k, b.casson.map 1 '' (Subtype.val '' range ((Bc.raw.Bhandles i).descending_tube k))
def BSystemR2.aTubes {T : RawMiddle Bc} {L : SlabLevelsR2 T} {i : ℕ} (_b : BSystemR2 T L i) :
    Set (W U) :=
  ⋃ j, Subtype.val '' range ((Bc.raw.Bhandles i).ascending_tube j)

/-- R1. Where `K⁺_i`, `K⁻_i` come from: the surgered complexes inside `N¹_i` and their
identification with the bare subsets of `KFamilyR2`. Data only; see `KIsSurgery`, `KFlow`. -/
structure KSourceR2 {T : RawMiddle Bc} {L : SlabLevelsR2 T} {i : ℕ} (b : BSystemR2 T L i) where
  plusIndex : ConnectedComponents (T.K.plus i) ≃ Fin (Bc.raw.Bhandles i).two
  minusIndex : ConnectedComponents (T.K.minus i) ≃ Fin (Bc.raw.Bhandles i).three
  plusCore : Set (W U)
  minusCore : Set (W U)
  plusIso : plusCore ≃ₜ T.K.plus i
  minusIso : minusCore ≃ₜ T.K.minus i

/-- R1 (`KIsSurgery`). `plusCore` is `K` surgered on `{d}`: inside `N¹_i`, off every `d`,
containing every `a_j` outside the tubes of the `d`'s and meeting every tower; the
component through `a_j` has label `j`; the main section of a component is its `a_j`
part. Dually for `minusCore` (Freedman 3821–3823, 3834–3840). NECESSARY ONLY: the
tubes and the spines are not described. -/
structure KIsSurgery {T : RawMiddle Bc} {L : SlabLevelsR2 T} {i : ℕ} {b : BSystemR2 T L i}
    (k : KSourceR2 b) : Prop where
  plus_in : k.plusCore ⊆ T.N i 7
  minus_in : k.minusCore ⊆ T.N i 7
  plus_off_d : ∀ kk s, (b.d kk s).val ∉ k.plusCore
  minus_off_a : ∀ j s, (b.a j s).val ∉ k.minusCore
  plus_keeps_a : ∀ j s, (b.a j s).val ∉ b.dTubes → (b.a j s).val ∈ k.plusCore
  minus_keeps_d : ∀ kk s, (b.d kk s).val ∉ b.aTubes → (b.d kk s).val ∈ k.minusCore
  plus_spine : ∀ t, (k.plusCore ∩ Subtype.val '' range ((T.Bconstructed i).tower t).e).Nonempty
  minus_spine : ∀ t, (k.minusCore ∩ Subtype.val '' range ((T.Bconstructed i).tower t).e).Nonempty
  plus_label : ∀ j s (h : (b.a j s).val ∈ k.plusCore),
    k.plusIndex (ConnectedComponents.mk (k.plusIso ⟨_, h⟩)) = j
  minus_label : ∀ kk s (h : (b.d kk s).val ∈ k.minusCore),
    k.minusIndex (ConnectedComponents.mk (k.minusIso ⟨_, h⟩)) = kk
  plus_main : ∀ c (x : Section10SkeletonR2.ComponentDomain (T.K.plus i) c),
    x ∈ T.K.mainPlus i c ↔
      ∃ j s, (b.a j s).val ∉ b.dTubes ∧ ((k.plusIso.symm x.val).val : W U) = (b.a j s).val
  minus_main : ∀ c (x : Section10SkeletonR2.ComponentDomain (T.K.minus i) c),
    x ∈ T.K.mainMinus i c ↔
      ∃ kk s, (b.d kk s).val ∉ b.aTubes ∧ ((k.minusIso.symm x.val).val : W U) = (b.d kk s).val

/-- R1, R5 (`PushIsFlow`, B side). `K⁺_i` is the flow image of `plusCore` in the own
upward direction of `B_i`, `K⁻_i` of `minusCore` in the own downward direction. -/
structure KFlow (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
    {L : SlabLevelsR2 T} {i : ℕ} {b : BSystemR2 T L i} (k : KSourceR2 b) where
  plus : AlongFlow Φ (fun x : k.plusCore => x.val) (fun x => (k.plusIso x).val)
  plus_dir : ∀ x, 0 < dir i * plus.time x
  minus : AlongFlow Φ (fun x : k.minusCore => x.val) (fun x => (k.minusIso x).val)
  minus_dir : ∀ x, dir i * minus.time x < 0

/-- R4. The `K⁻_{i+1}` copies: for every tower `j` of `B_{i+1}` a copy in `M¹_i`. -/
structure MinusThreads (T : RawMiddle Bc) where
  thread : ∀ i (j : Fin (T.Bconstructed (i+1)).count),
    TowerIn (T.M1 i) ((T.Bconstructed (i+1)).tree j) 5

/-- The augmented D/A system in `M¹_i`, revision 2 (Freedman 3824–3840).
R2 `orient`; R3/R4 `copies_disjoint`, `plus_off_D`, `minus_off_D`. The revision-1 field
`thread_in_plus` is DROPPED: a tower copy is four-dimensional and is not inside the
two-complex `K⁺`; it is the flow image of the tower (`XFlow`). -/
structure XCertificateR2 (T : RawMiddle Bc) (m : MinusThreads T) (i : ℕ) where
  orient : AugmentedOrientation (T.Xsystem i) (T.M1inM2 i)
  transverse : ∀ k a p, p ∈ (T.unverifiedCoefficients i).hits k a →
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M1 i)
      (Subtype.val '' (T.Xsystem i).ascendingCarrier a)
      (Subtype.val '' range ((T.Xsystem i).descending k)) p.val)
  honest_block : ∀ (v : Fin (Bc.raw.Xhandles i).three → ℤ) (j : Fin (Bc.raw.Xhandles i).two),
    (T.unverifiedCoefficients i).intersectionMap v (Sum.inl j) = (Bc.raw.Xhandles i).boundary v j
  A_negligible : Pi1Negligible (X := T.M1 i) (⋃ a, (T.Xsystem i).ascendingCarrier a)
  D_negligible : Pi1Negligible (X := T.M1 i) (⋃ k, range ((T.Xsystem i).descending k))
  pushPlus_embedding : IsEmbedding (T.Xsystem i).pushPlus
  pushMinus_embedding : IsEmbedding (T.Xsystem i).pushMinus
  push_disjoint : Disjoint (range (T.Xsystem i).pushPlus) (range (T.Xsystem i).pushMinus)
  honest_disjoint : ∀ j : Fin (Bc.raw.Xhandles i).two,
    Disjoint (range ((T.Xsystem i).ascending (Sum.inl j)))
      (range (T.Xsystem i).pushPlus ∪ range (T.Xsystem i).pushMinus)
  thread_level : T.BthreadLevel i = T.M1 i
  copies_disjoint : ∀ j j', Disjoint (Subtype.val '' range (m.thread i j).e)
    (Subtype.val '' range (T.Bthread i j').e)
  plus_off_D : ∀ j k, Disjoint (Subtype.val '' range (T.Bthread i j).e)
    (Subtype.val '' range ((T.Xsystem i).descending k))
  minus_off_D : ∀ j k, Disjoint (Subtype.val '' range (m.thread i j).e)
    (Subtype.val '' range ((T.Xsystem i).descending k))

/-- R1, R4, R5 (`PushIsFlow`, `ThreadIsPush`, X side). The pushes into `M¹_i` and BOTH
tower copies are restrictions of the flow: `Bthread i j` is the push of tower `j` of
`B_i`, `m.thread i j` the push of tower `j` of `B_{i+1}` (same parametrisation). -/
structure XFlow (Φ : ThreadingContract.LocalMorseFlow R) (T : RawMiddle Bc)
    (m : MinusThreads T) (i : ℕ) where
  pushPlus : AlongFlow Φ (fun x : T.K.plus i => x.val)
    (fun x => ((T.Xsystem i).pushPlus x).val)
  pushPlus_dir : ∀ x, 0 < dir i * pushPlus.time x
  pushMinus : AlongFlow Φ (fun x : T.K.minus (i+1) => x.val)
    (fun x => ((T.Xsystem i).pushMinus x).val)
  pushMinus_dir : ∀ x, dir (i+1) * pushMinus.time x < 0
  threadPlus : ∀ j, AlongFlow Φ (fun x => (((T.Bconstructed i).tower j).e x).val)
    (fun x => ((T.Bthread i j).e x).val)
  threadPlus_dir : ∀ j x, 0 < dir i * (threadPlus j).time x
  threadMinus : ∀ j, AlongFlow Φ (fun x => (((T.Bconstructed (i+1)).tower j).e x).val)
    (fun x => ((m.thread i j).e x).val)
  threadMinus_dir : ∀ j x, dir (i+1) * (threadMinus j).time x < 0

/-- H3a certificate, revision 2. -/
structure H3aCertificateR2 (T : RawMiddle Bc) where
  slabs : SlabLevelsR2 T
  flow : ThreadingContract.LocalMorseFlow R
  bsys : ∀ i, BSystemR2 T slabs i
  ksrc : ∀ i, KSourceR2 (bsys i)
  minus : MinusThreads T
  xsys : ∀ i, XCertificateR2 T minus i

/-- R1. THE frozen provenance of a certified middle phase. It does not mention
nonsingularity, passes or the existence of towers. -/
def G0middle (T : RawMiddle Bc) (a : H3aCertificateR2 T) : Prop :=
  EvenConvention Bc a.flow ∧
  (∀ i, KIsSurgery (a.ksrc i)) ∧
  (∀ i, Nonempty (KFlow a.flow (a.ksrc i))) ∧
  (∀ i, Nonempty (XFlow a.flow T a.minus i)) ∧
  ∀ i, (a.xsys i).orient.Agrees (T.unverifiedCoefficients i)

/-! ## H3c, revision 2 -/

/-- H3c certificate, revision 2: revision 1 plus oriented immersion data of the passed
spheres in the SAME oriented ambient of `M²_i` (R2). -/
structure HandlePassCertificateR2 {T : RawMiddle Bc} (a : H3aCertificateR2 T)
    (N : PassNormalization T) (C : PostPassConfiguration N)
    extends HandlePassCertificate N C where
  passedD : ∀ i k, ImmersedSurface (a.xsys i).orient.ambient (N.descending i k)
  passedD_regular : ∀ i k x, x ∈ (passedD i k).source.regular

/-- R1. THE frozen provenance of a pass: the post-pass signs are the oriented local
intersection numbers of the passed spheres with the augmented `A`. -/
def G0pass {T : RawMiddle Bc} (a : H3aCertificateR2 T) (N : PassNormalization T)
    (C : PostPassConfiguration N) (c : HandlePassCertificateR2 a N C) : Prop :=
  ∀ i k α (p : SheetIntersection N i k α),
    TransverseAt (c.passedD i k) ((a.xsys i).orient.A α) p.d p.ap ∧
      C.sign i k α p = intersectionSign (c.passedD i k) ((a.xsys i).orient.A α) p.d p.ap

/-! ## H3d, revision 2 -/

/-- R4. The flow image of the open collar (`s < 1`) of an attachment: the tower copy
is attached to the pushed Whitney circle. -/
structure PushedCollar (Φ : ThreadingContract.LocalMorseFlow R) {S S' : Set (W U)}
    {κ ι : Type} {d : κ → C(Sphere2,S)} {a : ι → C(Sphere2,S)} {σ : SignedSheets d a}
    {p : SheetPair σ} {Q : LevelTree} {F : ThreadingContract.ActualFramedTower R S Q}
    (att : SheetAttachment p F) (copy : TowerIn S' Q 5) where
  collar : C({st : unitInterval × unitInterval // st.1.val < 1}, S')
  collar_root : ∀ t : unitInterval, collar ⟨(0,t), by simp⟩ =
    copy.e (ThreadingContract.rootOpenIn Q (att.root t))
  along : AlongFlow Φ (fun st : {st : unitInterval × unitInterval // st.1.val < 1} =>
    (att.shadow st.val).val) (fun st => (collar st).val)

/-- H3d certificate, revision 2 (Freedman 3846–3853, 3875–3883).
* R3 `Battachment`, `Bshadows_disjoint`, `X_off_*`, `Xshadow_*`, `Xshadows_disjoint`.
* `B_flow`, `X_flow`, `minus_flow`: every request slides along the ONE flow of the
  certificate (Freedman 3878–3880).
* R4 `minusRequest`, `minus_source`, `minus_target`, `minus_attachment`, `minus_pushed`,
  `plus_pushed`, `X_off_plus`, `X_off_minus`. -/
structure H3dCertificateR2 {T : RawMiddle Bc} (A : H3aCertificateR2 T)
    {N : PassNormalization T} {C : PostPassConfiguration N} (X : PostPassTowers N C)
    (J : RequestFamily N C X) where
  not_moved : ∀ i j, X.sourceFrame i j = X.targetFrame i j
  same_height : ∀ i j, (J.Xmorse i j).sourceHeight = (J.Xmorse i j).targetHeight
  negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range (N.descending i k)) ∨ (∃ a, x ∈ range (ascending T i a)) ∨
      ∃ t, x ∈ range ((X.XT i).tower t).e}
  Battachment : ∀ i j, CleanAttachment ((A.bsys i).cover.pair j) (J.BtargetFrame i j)
    (T.Bconstructed i)
  Bshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (Battachment i j).shadow) (range (Battachment i j').shadow)
  plus_pushed : ∀ i j, PushedCollar A.flow (Battachment i j).toSheetAttachment (T.Bthread i j)
  minusRequest : ∀ i (j : Fin (T.Bconstructed (i+1)).count),
    ThreadingRequestR3 R (T.M1 i) (T.N (i+1) 7) ((T.Bconstructed (i+1)).tree j)
  minus_source : ∀ i j, (minusRequest i j).sourceFrame.framed.tower = A.minus.thread i j
  minus_target : ∀ i j,
    (minusRequest i j).targetFrame.framed.tower = (T.Bconstructed (i+1)).tower j
  minus_attachment : ∀ i j, CleanAttachment ((A.bsys (i+1)).cover.pair j)
    (minusRequest i j).targetFrame (T.Bconstructed (i+1))
  minus_pushed : ∀ i j,
    PushedCollar A.flow (minus_attachment i j).toSheetAttachment (A.minus.thread i j)
  minus_shadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (minus_attachment i j).shadow) (range (minus_attachment i j').shadow)
  B_flow : ∀ i j, (J.Bmorse i j).flow = A.flow
  X_flow : ∀ i j, (J.Xmorse i j).flow = A.flow
  minus_flow : ∀ i j, (minusRequest i j).flow = A.flow
  X_off_D : ∀ i t x k, ((X.XT i).tower t).e x ∉ range (N.descending i k)
  X_off_A : ∀ i t x α, ((X.XT i).tower t).e x ∉ range (ascending T i α)
  X_off_plus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (T.Bthread i j).e)
  X_off_minus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (A.minus.thread i j).e)
  Xshadow_injective : ∀ i j,
    Set.InjOn (X.attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1}
  Xshadow_off_sheets : ∀ i j (s t : unitInterval), s.val < 1 →
    (∀ k, (X.attachment i j).shadow (s,t) ∉ range (N.descending i k)) ∧
    ∀ α, (X.attachment i j).shadow (s,t) ∉ range (ascending T i α)
  Xshadow_off_towers : ∀ i j (s t : unitInterval), 0 < s.val →
    ∀ t', (X.attachment i j).shadow (s,t) ∉ range ((X.XT i).tower t').e
  Xshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (X.attachment i j).shadow) (range (X.attachment i j').shadow)
  Xshadow_off_copies : ∀ i j (s t : unitInterval),
    (∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (T.Bthread i j').e) ∧
    ∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (A.minus.thread i j').e

/-- R4. The returned charts of the `K⁻` requests (H4 owes them like the others). -/
structure MinusReturned {T : RawMiddle Bc} {A : H3aCertificateR2 T} {N : PassNormalization T}
    {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
    (D : H3dCertificateR2 A X J) where
  chosen : ∀ i j, ReturnedChartR3 (D.minusRequest i j)

/-- R4 (and review D2). The support statement PROPOSED to H5 in place of
`WhitneyActionR3.Bsupport`: the B motion of chunk `i+1` is supported in the tubes of
its `K⁺` requests, the tubes of its `K⁻` requests (which reach `M¹_i`) and the Casson
support. `WhitneyActionR3.delta` needs no change: it already moves the `K⁻_{i+1}`
columns of chunk `i` by `Bmove (i+1)`. -/
def BsupportR2 {T : RawMiddle Bc} {A : H3aCertificateR2 T} {N : PassNormalization T}
    {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
    (D : H3dCertificateR2 A X J) (H : ReturnedFamilyR3 J.toLegacy) (Hm : MinusReturned D)
    (Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) : Prop :=
  (Bmove 0).support ⊆ (⋃ j, (H.Bchosen 0 j).tube.box.target) ∪ (A.bsys 0).casson.support ∧
  ∀ i, (Bmove (i+1)).support ⊆ (⋃ j, (H.Bchosen (i+1) j).tube.box.target) ∪
    (⋃ j, (Hm.chosen i j).tube.box.target) ∪ (A.bsys (i+1)).casson.support

/-! ## R7: the chain-level supplier of H3b -/

/-- The index of the two-cells of the exchanged chunk `Z̄_i`. -/
abbrev ExchangedTwo (Bc : BlueprintCore E) (i : ℕ) :=
  Fin (Bc.raw.Xhandles i).two ⊕ (Fin (Bc.raw.Bhandles i).two ⊕ Fin (Bc.raw.Bhandles (i+1)).three)

/-- The augmented index re-labelled by handles, through the certified K bijections. -/
def aIndexEquiv {T : RawMiddle Bc} (a : H3aCertificateR2 T) (i : ℕ) :
    AIndex T i ≃ ExchangedTwo Bc i :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (a.ksrc i).plusIndex (a.ksrc (i+1)).minusIndex)

/-- R7. Candidate chain data of the exchanged decomposition: the two blocks that are
not the incidence of `X_i`. It depends on the blueprint ONLY (not on Casson moves,
towers or pushes). -/
structure ExchangedChain (Bc : BlueprintCore E) where
  plus : ∀ i, (Fin (Bc.raw.Xhandles i).three → ℤ) →ₗ[ℤ] (Fin (Bc.raw.Bhandles i).two → ℤ)
  minus : ∀ i, (Fin (Bc.raw.Xhandles i).three → ℤ) →ₗ[ℤ] (Fin (Bc.raw.Bhandles (i+1)).three → ℤ)

/-- The boundary `C₃ → C₂` of the exchanged chunk: incidence of `X_i`, then the blocks. -/
def ExchangedChain.boundary {Bc : BlueprintCore E} (Γ : ExchangedChain Bc) (i : ℕ)
    (v : Fin (Bc.raw.Xhandles i).three → ℤ) : ExchangedTwo Bc i → ℤ :=
  Sum.elim ((Bc.raw.Xhandles i).boundary v) (Sum.elim (Γ.plus i v) (Γ.minus i v))

/-- R7, conditions (1) and (3) of review Q3: for EVERY phase of the frozen provenance
the ORIENTED intersection matrix is the boundary of `Γ`, column by column; in
particular the `K⁻_{i+1}` columns equal the `minus` block. -/
def ExchangedChain.Identified {Bc : BlueprintCore E} (Γ : ExchangedChain Bc) : Prop :=
  ∀ (T : RawMiddle Bc) (a : H3aCertificateR2 T), G0middle T a →
    ∀ i (v : Fin (Bc.raw.Xhandles i).three → ℤ) (α : AIndex T i),
      (T.unverifiedCoefficients i).intersectionMap v α = Γ.boundary i v (aIndexEquiv a i α)

/-- R7, condition (2): acyclicity of every exchanged chunk (Siebenmann's excision,
Freedman 3866–3868). OPEN, and NOT YET a derivation: the cellular complex of `(W,V)`
with its chunk filtration is not an object of the environment (see `REPORT.md` §R7). -/
def ExchangedChain.Excision {Bc : BlueprintCore E} (Γ : ExchangedChain Bc) : Prop :=
  ∀ i, Bijective (Γ.boundary i)

end Middle

/-! ## Package and targets, revision 2 -/
section Targets
variable {R : OriginalRealization U} {O : H1.H1Output R}

/-- The output of H3, revision 2. `prov` is the frozen provenance (R1). -/
structure PackageR2 (B : BlueprintR21 O) where
  T : RawMiddle B.core
  a : H3aCertificateR2 T
  nonsingular : AugmentedNonsingular T
  N : PassNormalization T
  C : PostPassConfiguration N
  c : HandlePassCertificateR2 a N C
  X : PostPassTowers N C
  J : RequestFamily N C X
  d : H3dCertificateR2 a X J
  prov : G0middle T a ∧ G0pass a N C c

/-- OPEN. H3a, revision 2. -/
def H3aTargetR2 (B : BlueprintR21 O) : Prop :=
  ∃ (T : RawMiddle B.core) (a : H3aCertificateR2 T), G0middle T a

/-- OPEN. H3b, revision 2. -/
def H3bTargetR2 (B : BlueprintR21 O) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificateR2 T), G0middle T a → AugmentedNonsingular T

/-- OPEN. H3c, revision 2. -/
def H3cTargetR2 (B : BlueprintR21 O) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificateR2 T), G0middle T a → AugmentedNonsingular T →
    ∃ (N : PassNormalization T) (C : PostPassConfiguration N)
      (c : HandlePassCertificateR2 a N C), G0pass a N C c

/-- OPEN. H3d, revision 2. -/
def H3dTargetR2 (B : BlueprintR21 O) : Prop :=
  ∀ (T : RawMiddle B.core) (a : H3aCertificateR2 T) (N : PassNormalization T)
    (C : PostPassConfiguration N) (c : HandlePassCertificateR2 a N C),
    G0middle T a → G0pass a N C c →
    ∃ (X : PostPassTowers N C) (J : RequestFamily N C X), Nonempty (H3dCertificateR2 a X J)

/-- OPEN. R7: the chain-level supplier of H3b. -/
def exchangedChainTarget (B : BlueprintR21 O) : Prop :=
  ∃ Γ : ExchangedChain B.core, Γ.Identified ∧ Γ.Excision

/-- H3 for one blueprint, revision 2. OPEN. -/
def H3TargetAtR2 (B : BlueprintR21 O) : Prop := Nonempty (PackageR2 B)

/-- FROZEN H3 statement, revision 2. -/
def H3TargetR2 (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O), Hypotheses B → H3TargetAtR2 B

end Targets
end Poincare4D.H3
