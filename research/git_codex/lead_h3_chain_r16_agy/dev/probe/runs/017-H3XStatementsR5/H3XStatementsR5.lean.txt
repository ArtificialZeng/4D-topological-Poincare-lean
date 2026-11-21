import H3AssemblyR4

/-! R5 minimal repair of H3a/H3c/H3d (frozen in `lead_h3_chain_r16_agy`):
- Replaces universal `H3cTargetR4` / `H3dTargetR4` over arbitrary `(T, a, N, C, c)` by
  canonical-witness records on ONE named middle `M : CanonicalMiddleR5 B F` and pass
  `Ps : CanonicalPassR5 M`.
- Drops `JointExportR4` / `COMPARE` (aligned with `H345LeavesR3` / `H345JointR3`), while
  retaining adapters to BOTH `PackageR3 B F` and `PackageR4 B Q`.
- Closes every T1 defect (slabCount ≥ 5, constant `F.flow.height` on `N7`/`M1`/`M2`,
  B-tower frames/attachments/collars in `CanonicalMiddleR5`, collar avoidance and
  `π₁`-negligibility in `CanonicalPassR5`, and Casson `N7` confinement). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X.R5
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Poincare4D.H3
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

/-- Canonical H3a witness on ONE named raw middle `T` and flow export `F`. -/
structure CanonicalMiddleR5 (B : BlueprintR21 O) (F : FlowExportR3 B) where
  T : RawMiddle B.core
  a : H3aCertificateR3 T
  prov : G0middleR3 F.flow T a
  N7_height : ℕ → ℝ
  M1_height : ℕ → ℝ
  M2_height : ℕ → ℝ
  N7_level : ∀ i (x : T.N i 7), F.flow.height x.val = N7_height i
  M1_level : ∀ i (x : T.M1 i), F.flow.height x.val = M1_height i
  M2_level : ∀ i (x : T.M2 i), F.flow.height x.val = M2_height i
  BsourceFrame : ∀ i j, ThreadingContract.ActualFramedTower R (T.BthreadLevel i) ((T.Bconstructed i).tree j)
  BtargetFrame : ∀ i j, ThreadingContract.ActualFramedTower R (T.N i 7) ((T.Bconstructed i).tree j)
  Bsource : ∀ i j, (BsourceFrame i j).framed.tower = T.Bthread i j
  Btarget : ∀ i j, (BtargetFrame i j).framed.tower = (T.Bconstructed i).tower j
  Bprotected : ∀ i (_j : Fin (T.Bconstructed i).count), Set (W U)
  Bradius : ∀ i (_j : Fin (T.Bconstructed i).count), ℝ
  Bradius_ok : ∀ i j, 0 < Bradius i j ∧ Bradius i j < GlobalSelfPlumbing.normalRadius
  Battachment : ∀ i j, CleanAttachment ((a.bsys i).cover.pair j) (BtargetFrame i j) (T.Bconstructed i)
  Bshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (Battachment i j).shadow) (range (Battachment i j').shadow)
  plus_pushed : ∀ i j, PushedCollar F.flow (Battachment i j).toSheetAttachment (T.Bthread i j)
  minusRequest : ∀ i (j : Fin (T.Bconstructed (i+1)).count),
    ThreadingRequestR3 R (T.M1 i) (T.N (i+1) 7) ((T.Bconstructed (i+1)).tree j)
  minus_source : ∀ i j, (minusRequest i j).sourceFrame.framed.tower = a.minus.thread i j
  minus_target : ∀ i j, (minusRequest i j).targetFrame.framed.tower = (T.Bconstructed (i+1)).tower j
  minus_attachment : ∀ i j, CleanAttachment ((a.bsys (i+1)).cover.pair j)
    (minusRequest i j).targetFrame (T.Bconstructed (i+1))
  minus_pushed : ∀ i j,
    PushedCollar F.flow (minus_attachment i j).toSheetAttachment (a.minus.thread i j)
  minus_shadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (minus_attachment i j).shadow) (range (minus_attachment i j').shadow)
  minus_flow : ∀ i j, (minusRequest i j).flow = F.flow
  origD_off_plus_collar : ∀ i j st k,
    ((plus_pushed i j).collar st).val ∉ Subtype.val '' range ((T.Xsystem i).descending k)
  origD_off_minus_collar : ∀ i j st k,
    ((minus_pushed i j).collar st).val ∉ Subtype.val '' range ((T.Xsystem i).descending k)
  casson_N7_shell : ∀ i t,
    (a.bsys i).casson.map t '' (T.N i 7 \ T.N i 1) = T.N i 7 \ T.N i 1
  casson_N7_boundary : ∀ i t x,
    x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 7) \
        Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 1) →
    (a.bsys i).casson.map t x = x

/-- Canonical H3c witness on ONE named middle `M`, closing H3d-1 (collar avoidance) and H3d-4. -/
structure CanonicalPassR5 {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) where
  N : PassNormalization M.T
  C : PostPassConfiguration N
  c : HandlePassCertificateR2 (M.a.toR2 F.flow) N C
  prov : G0pass (M.a.toR2 F.flow) N C c
  pass_off_plus_collar : ∀ i j st k,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (N.descending i k)
  pass_off_minus_collar : ∀ i j st k,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (N.descending i k)
  pass_negligible : ∀ i, Pi1Negligible (X := M.T.M2 i)
    {x | (∃ k, x ∈ range (N.descending i k)) ∨ ∃ α, x ∈ range (ascending M.T i α)}

/-- Canonical H3d witness on ONE named `(M, Ps)`: genuinely post-pass X-tower data only. -/
structure CanonicalTowersR5 {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M) where
  X : PostPassTowers Ps.N Ps.C
  Xprotected : ∀ i (_j : Fin (X.XT i).count), Set (W U)
  Xradius : ∀ i (_j : Fin (X.XT i).count), ℝ
  Xradius_ok : ∀ i j, 0 < Xradius i j ∧ Xradius i j < GlobalSelfPlumbing.normalRadius
  not_moved : ∀ i j, X.sourceFrame i j = X.targetFrame i j
  negligible : ∀ i, Pi1Negligible (X := M.T.M2 i)
    {x | (∃ k, x ∈ range (Ps.N.descending i k)) ∨ (∃ α, x ∈ range (ascending M.T i α)) ∨
      ∃ t, x ∈ range ((X.XT i).tower t).e}
  X_off_D : ∀ i t x k, ((X.XT i).tower t).e x ∉ range (Ps.N.descending i k)
  X_off_A : ∀ i t x α, ((X.XT i).tower t).e x ∉ range (ascending M.T i α)
  X_off_plus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (M.T.Bthread i j).e)
  X_off_minus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (M.a.minus.thread i j).e)
  Xshadow_injective : ∀ i j,
    Set.InjOn (X.attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1}
  Xshadow_off_sheets : ∀ i j (s t : unitInterval), s.val < 1 →
    (∀ k, (X.attachment i j).shadow (s,t) ∉ range (Ps.N.descending i k)) ∧
    ∀ α, (X.attachment i j).shadow (s,t) ∉ range (ascending M.T i α)
  Xshadow_off_towers : ∀ i j (s t : unitInterval), 0 < s.val →
    ∀ t', (X.attachment i j).shadow (s,t) ∉ range ((X.XT i).tower t').e
  Xshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (X.attachment i j).shadow) (range (X.attachment i j').shadow)
  Xshadow_off_copies : ∀ i j (s t : unitInterval),
    (∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (M.T.Bthread i j').e) ∧
    ∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (M.a.minus.thread i j').e
  X_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range ((X.XT i).tower t).e
  X_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range ((X.XT i).tower t).e
  Xshadow_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (X.attachment i t).shadow
  Xshadow_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (X.attachment i t).shadow

/-! ## Frozen R5 open statements (canonical-witness, non-universal) -/

def H3aTargetR5 (B : BlueprintR21 O) (F : FlowExportR3 B) : Prop :=
  Nonempty (CanonicalMiddleR5 B F)

def H3cTargetR5 {B : BlueprintR21 O} {F : FlowExportR3 B} (M : CanonicalMiddleR5 B F) : Prop :=
  AugmentedNonsingular M.T → Nonempty (CanonicalPassR5 M)

def H3dTargetR5 {B : BlueprintR21 O} {F : FlowExportR3 B} (M : CanonicalMiddleR5 B F)
    (Ps : CanonicalPassR5 M) : Prop :=
  Nonempty (CanonicalTowersR5 M Ps)

/-! ## Assembly into the EXACT frozen `PackageR3` and `PackageR4` -/

def requestFamilyOfR5 {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M) (D : CanonicalTowersR5 M Ps) :
    RequestFamily Ps.N Ps.C D.X where
  BsourceFrame := M.BsourceFrame
  BtargetFrame := M.BtargetFrame
  Bsource := M.Bsource
  Btarget := M.Btarget
  Bmorse i j :=
    { flow := F.flow
      sourceHeight := M.M1_height i
      targetHeight := M.N7_height i
      source_level := fun x => M.M1_level i ⟨x.val, (M.a.xsys i).thread_level ▸ x.property⟩
      target_level := M.N7_level i
      protectedSet := M.Bprotected i j
      radius := M.Bradius i j
      radius_ok := M.Bradius_ok i j }
  Xmorse i j :=
    { flow := F.flow
      sourceHeight := M.M2_height i
      targetHeight := M.M2_height i
      source_level := M.M2_level i
      target_level := M.M2_level i
      protectedSet := D.Xprotected i j
      radius := D.Xradius i j
      radius_ok := D.Xradius_ok i j }

def h3dCertOfR5 {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M) (D : CanonicalTowersR5 M Ps) :
    H3dCertificateR3 F.flow M.a D.X (requestFamilyOfR5 M Ps D) where
  base :=
    { not_moved := D.not_moved
      same_height := fun _ _ => rfl
      negligible := D.negligible
      Battachment := M.Battachment
      Bshadows_disjoint := M.Bshadows_disjoint
      plus_pushed := M.plus_pushed
      minusRequest := M.minusRequest
      minus_source := M.minus_source
      minus_target := M.minus_target
      minus_attachment := M.minus_attachment
      minus_pushed := M.minus_pushed
      minus_shadows_disjoint := M.minus_shadows_disjoint
      B_flow := fun _ _ => rfl
      X_flow := fun _ _ => rfl
      minus_flow := M.minus_flow
      X_off_D := D.X_off_D
      X_off_A := D.X_off_A
      X_off_plus := D.X_off_plus
      X_off_minus := D.X_off_minus
      Xshadow_injective := D.Xshadow_injective
      Xshadow_off_sheets := D.Xshadow_off_sheets
      Xshadow_off_towers := D.Xshadow_off_towers
      Xshadows_disjoint := D.Xshadows_disjoint
      Xshadow_off_copies := D.Xshadow_off_copies }
  plus_collar_off i j st :=
    ⟨Ps.pass_off_plus_collar i j st, M.origD_off_plus_collar i j st,
     D.X_off_plus_collar i j st, D.Xshadow_off_plus_collar i j st⟩
  minus_collar_off i j st :=
    ⟨Ps.pass_off_minus_collar i j st, M.origD_off_minus_collar i j st,
     D.X_off_minus_collar i j st, D.Xshadow_off_minus_collar i j st⟩

/-- Exact frozen `PackageR3` assembled on ONE canonical witness `M`, exposing `M.T` verbatim. -/
def packageR3_of_canonicalR5 {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M) (D : CanonicalTowersR5 M Ps) :
    PackageR3 B F where
  T := M.T
  a := M.a
  nonsingular := augmentedNonsingular_of_pass Ps.N
  N := Ps.N
  C := Ps.C
  c := Ps.c
  X := D.X
  J := requestFamilyOfR5 M Ps D
  d := h3dCertOfR5 M Ps D
  prov := ⟨M.prov, Ps.prov⟩

theorem packageR3_of_canonicalR5_T {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M) (D : CanonicalTowersR5 M Ps) :
    (packageR3_of_canonicalR5 M Ps D).T = M.T := rfl

def packageR4_of_canonicalR5 {B : BlueprintR21 O} (Q : JointExportR4 B)
    (M : CanonicalMiddleR5 B Q.flowExport) (Ps : CanonicalPassR5 M) (D : CanonicalTowersR5 M Ps) :
    PackageR4 B Q :=
  ⟨packageR3_of_canonicalR5 M Ps D⟩

theorem slabCount_ge_five_of_canonicalR5 {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) : 5 ≤ B.raw.slabCount := by
  have hc := Fintype.card_le_of_injective M.a.slabs.slab M.a.slabs.slab_injective
  simp only [Fintype.card_fin] at hc
  exact hc

end Poincare4D.H3X.R5
