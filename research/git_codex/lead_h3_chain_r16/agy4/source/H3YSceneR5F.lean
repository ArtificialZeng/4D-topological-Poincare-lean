import H3YFramingR5F

/-! Unified parametric R5F contract (`PackageR5F`), inhabited by both anchored R5F and MODEL. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y
open Section10Skeleton (Pi1Negligible)
open CompactTriadInterface (Sphere2)
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (OpenAttachingRegion)

structure H3SceneR5F where
  Amb : Type
  topAmb : TopologicalSpace Amb
  t2Amb : T2Space Amb
  height : Amb → ℝ
  flowMap : ℝ → Amb → Amb
  flowDom : Set (ℝ × Amb)
  critical : Set Amb
  flow_zero : ∀ w, (0, w) ∈ flowDom ∧ flowMap 0 w = w
  flow_strict : ∀ w t, (t, w) ∈ flowDom → 0 < t → w ∉ critical → height w < height (flowMap t w)
  Boffset : ℕ → ℝ
  Bscale : ℕ → ℝ
  Bscale_pos : ∀ i, 0 < Bscale i
  Bcut1 : ℕ → ℝ
  Xoffset : ℕ → ℝ
  Xscale : ℕ → ℝ
  Xscale_pos : ∀ i, 0 < Xscale i
  Xcut1 : ℕ → ℝ
  FixedCharB : ℕ → Type
  FixedCharX : ℕ → Type
  charBVal : ∀ i, FixedCharB i → Amb
  charXVal : ∀ i, FixedCharX i → Amb
  charBHeight : ∀ i, FixedCharB i → ℝ
  charXHeight : ∀ i, FixedCharX i → ℝ
  B_height : ∀ i x, height (charBVal i x) = Boffset i + H3.dir i * Bscale i * charBHeight i x
  X_height : ∀ i x, height (charXVal i x) = Xoffset i + H3.dir i * Xscale i * charXHeight i x
  slabCount : ℕ
  slabCarrier : ℕ → Fin slabCount → Set Amb
  Bcarrier : ℕ → Set Amb
  Xcarrier : ℕ → Set Amb
  Bmiddle : ℕ → Set Amb
  Xmiddle : ℕ → Set Amb
  Xlower : ℕ → Set Amb
  N1 : ℕ → Set Amb
  N7 : ℕ → Set Amb
  M1 : ℕ → Set Amb
  M2 : ℕ → Set Amb
  N1_sub_N7 : ∀ i, N1 i ⊆ N7 i
  Bmiddle_sub_N7 : ∀ i, Bmiddle i ⊆ N7 i
  M1_sub_M2 : ∀ i, M1 i ⊆ M2 i
  charB_in_Bmiddle : ∀ i x, charBVal i x ∈ Bmiddle i
  charX_in_Xmiddle : ∀ i x, charXVal i x ∈ Xmiddle i
  N1_bdry : ℕ → Set Amb
  N7_bdry : ℕ → Set Amb
  B2 : ℕ → ℕ
  B3 : ℕ → ℕ
  X2 : ℕ → ℕ
  X3 : ℕ → ℕ
  AIndex : ℕ → Type
  unverifiedMap : ∀ i, (Fin (X3 i) → ℤ) →ₗ[ℤ] (AIndex i → ℤ)
  cellularBoundary : ∀ i, (Fin (X3 i) → ℤ) →ₗ[ℤ]
    (Fin (X2 i) ⊕ (Fin (B2 i) ⊕ Fin (B3 (i + 1))) → ℤ)
  excision : ∀ i, Bijective (cellularBoundary i)
  origD : ∀ i, Fin (X3 i) → C(Sphere2, M1 i)
  augA : ∀ i, AIndex i → Set (M2 i)
  Bcount : ℕ → ℕ
  Btree : ∀ i, Fin (Bcount i) → LevelTree
  BtowerCarrier : ∀ i, Fin (Bcount i) → Set (N7 i)
  BplusCarrier : ∀ i, Fin (Bcount i) → Set (M1 i)
  BtargetRoot : ∀ i (j : Fin (Bcount i)), C(OpenAttachingRegion (Btree i j), N7 i)
  BplusRoot : ∀ i (j : Fin (Bcount i)), C(OpenAttachingRegion (Btree i j), M1 i)
  BtargetRoot_in : ∀ i j z, BtargetRoot i j z ∈ BtowerCarrier i j
  BplusRoot_in : ∀ i j z, BplusRoot i j z ∈ BplusCarrier i j

attribute [instance] H3SceneR5F.topAmb H3SceneR5F.t2Amb

section SceneStructures

variable {S : H3SceneR5F}

structure SceneSheetHit {L : Set S.Amb} {κ ι : Type}
    (d : κ → C(Sphere2, L)) (a : ι → C(Sphere2, L)) (k : κ) (j : ι) where
  x : Sphere2
  y : Sphere2
  equal : d k x = a j y

abbrev SceneSheetEvent {L : Set S.Amb} {κ ι : Type}
    (d : κ → C(Sphere2, L)) (a : ι → C(Sphere2, L)) :=
  Σ k : κ, Σ j : ι, SceneSheetHit (S := S) d a k j

structure SceneSheetPair {L : Set S.Amb} {κ ι : Type}
    (d : κ → C(Sphere2, L)) (a : ι → C(Sphere2, L)) where
  k : κ
  j : ι
  first : SceneSheetHit (S := S) d a k j
  second : SceneSheetHit (S := S) d a k j
  distinct : first ≠ second
  signFirst : ℤ
  signSecond : ℤ
  sign_unit : signFirst = 1 ∨ signFirst = -1
  opposite : signFirst = -signSecond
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

def SceneSheetPair.event {L : Set S.Amb} {κ ι : Type}
    {d : κ → C(Sphere2, L)} {a : ι → C(Sphere2, L)}
    (p : SceneSheetPair (S := S) d a) (b : Bool) : SceneSheetEvent (S := S) d a :=
  ⟨p.k, p.j, if b then p.second else p.first⟩

/-- Attaching collar frame on a level `L` with Row 10 `frame_in_tower` and `closedCut`. -/
structure SceneCollarFrame (L : Set S.Amb) (Q : LevelTree) (towerCarrier : Set L) where
  cut : ℝ
  cut_pos : 0 < cut
  cut_lt : cut < rootR Q
  frame : C(ThreadingContract.OpenCollar Q cut, L)
  frame_embedding : IsEmbedding frame
  frame_in_tower : range frame ⊆ towerCarrier
  closedCut : ℝ
  closedCut_pos : 0 < closedCut
  closedCut_lt : closedCut < cut

/-- Clean shadow annulus joining the tower's root circle (`s = 0`) to the Whitney loop (`s = 1`). -/
structure SceneCleanAttachment {i : ℕ} {d : Fin (S.B3 i) → C(Sphere2, S.N7 i)}
    {a : Fin (S.B2 i) → C(Sphere2, S.N7 i)} (p : SceneSheetPair (S := S) d a)
    (j : Fin (S.Bcount i)) where
  root : C(unitInterval, OpenAttachingRegion (S.Btree i j))
  root_closed : root 0 = root 1
  root_normal_zero : ∀ t, ((root t).2 : ℂ) = 0
  root_covers : ∀ z : OpenAttachingRegion (S.Btree i j), (z.2 : ℂ) = 0 → ∃ t, root t = z
  root_simple : InjOn root {t : unitInterval | t.val < 1}
  loop : C(unitInterval, S.N7 i)
  d_half : ∀ t : unitInterval,
    loop ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = d p.k (p.dArc t)
  a_half : ∀ t : unitInterval,
    loop ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = a p.j (p.aArc t)
  shadow : C(unitInterval × unitInterval, S.N7 i)
  shadow_root : ∀ t, shadow (0, t) = S.BtargetRoot i j (root t)
  shadow_loop : ∀ t, shadow (1, t) = loop t
  shadow_closed : ∀ s, shadow (s, 0) = shadow (s, 1)
  shadow_injective : InjOn shadow {st : unitInterval × unitInterval | st.2.val < 1}
  shadow_off_sheets : ∀ s t : unitInterval, s.val < 1 →
    (∀ k, shadow (s, t) ∉ range (d k)) ∧ ∀ j', shadow (s, t) ∉ range (a j')
  shadow_off_towers : ∀ s t : unitInterval, 0 < s.val →
    ∀ j', shadow (s, t) ∉ S.BtowerCarrier i j'

/-- Pushed collar of a B-tower shadow along the scene flow into a copy root map. -/
structure ScenePushedCollar {i i' : ℕ} {d : Fin (S.B3 i) → C(Sphere2, S.N7 i)}
    {a : Fin (S.B2 i) → C(Sphere2, S.N7 i)} {p : SceneSheetPair (S := S) d a}
    {j : Fin (S.Bcount i)} (att : SceneCleanAttachment (S := S) p j)
    (copyRoot : C(OpenAttachingRegion (S.Btree i j), S.M1 i')) where
  collar : C({st : unitInterval × unitInterval // st.1.val < 1}, S.M1 i')
  collar_root : ∀ t : unitInterval, collar ⟨(0, t), by simp⟩ = copyRoot (att.root t)
  along_time : C({st : unitInterval × unitInterval // st.1.val < 1}, ℝ)
  along_arrive : ∀ st, (collar st).val = S.flowMap (along_time st) (att.shadow st.val).val

/-- Point 2 generic Whitney framing datum (`defect = 0`, Freedman l. 3372–3379). -/
structure SceneWhitneyFramingDatum {L : Set S.Amb} {Q : LevelTree} {C : Set L}
    (F : SceneCollarFrame (S := S) L Q C) (r : ℝ)
    (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) where
  gluedDisk : C(disk (2 * rootR Q), L)
  sheetD : Set L
  sheetA : Set L
  read : GenericSourceFramingRead F.cut_lt F.frame r hr gluedDisk sheetD sheetA
  defect_zero : read.defect = 0

/-- Pinned Point 2 datum for fixed sheets `D, A` in level `L`. -/
structure ScenePinnedFramingDatum {L : Set S.Amb} {Q : LevelTree} {C : Set L}
    (F : SceneCollarFrame (S := S) L Q C) (r : ℝ)
    (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) (D A : Set L) where
  gluedDisk : C(disk (2 * rootR Q), L)
  read : GenericSourceFramingRead F.cut_lt F.frame r hr gluedDisk D A
  defect_zero : read.defect = 0

end SceneStructures

/-- Unified R5F middle phase (slabs, connectedness, Point 1 normalized heights, B/K/X seam). -/
structure MiddleR5F (S : H3SceneR5F) where
  slab : Fin 5 → Fin S.slabCount
  slab_injective : Injective slab
  N_in : ∀ i, S.N7 i ⊆ S.Bcarrier i ∪ S.slabCarrier i (slab 0) ∪ S.slabCarrier i (slab 1)
  N_middle : ∀ i, S.N7 i ∩ S.Bcarrier i = S.Bmiddle i
  M1_in : ∀ i, S.M1 i ⊆ S.Xcarrier i ∪ S.slabCarrier i (slab 2) ∪ S.slabCarrier (i + 1) (slab 3)
  M1_middle : ∀ i, S.M1 i ∩ S.Xcarrier i = S.Xmiddle i
  M2_in : ∀ i, S.M2 i ⊆ S.Xcarrier i ∪ S.slabCarrier i (slab 2) ∪ S.slabCarrier (i + 1) (slab 3) ∪
    S.slabCarrier i (slab 4) ∪ S.slabCarrier (i + 1) (slab 4)
  lower_connected : ∀ i, PathConnectedSpace (S.Xlower i)
  middle_connected : ∀ i, PathConnectedSpace (S.Xmiddle i)
  bare_ascending_closed : ∀ i, IsClosed {x : S.Xmiddle i | ∃ α, x.val ∈ Subtype.val '' S.augA i α}
  bare_ascending_complement_connected : ∀ i,
    PathConnectedSpace ({x : S.Xmiddle i | ∃ α, x.val ∈ Subtype.val '' S.augA i α}ᶜ : Set (S.Xmiddle i))
  N7_height : ℕ → ℝ
  M_height : ℕ → ℝ
  N7_level : ∀ i (x : S.N7 i), S.height x.val = N7_height i
  M2_level : ∀ i (x : S.M2 i), S.height x.val = M_height i
  N7_height_eq : ∀ i, N7_height i = S.Boffset i + H3.dir i * S.Bscale i * S.Bcut1 i
  M_height_eq : ∀ i, M_height i = S.Xoffset i + H3.dir i * S.Xscale i * S.Xcut1 i
  Bd : ∀ i, Fin (S.B3 i) → C(Sphere2, S.N7 i)
  Ba : ∀ i, Fin (S.B2 i) → C(Sphere2, S.N7 i)
  Bpair : ∀ i, Fin (S.Bcount i) → SceneSheetPair (S := S) (Bd i) (Ba i)
  Bcoverage : ∀ i, (Fin (S.Bcount i) × Bool) ≃ SceneSheetEvent (S := S) (Bd i) (Ba i)
  Bcoverage_eq : ∀ i j b, Bcoverage i (j, b) = (Bpair i j).event b
  Btowers_off_sheets : ∀ i j x, x ∈ S.BtowerCarrier i j →
    (∀ k, x ∉ range (Bd i k)) ∧ ∀ j', x ∉ range (Ba i j')
  Bnegligible : ∀ i, Pi1Negligible (X := S.N7 i)
    ({x | (∃ k, x ∈ range (Bd i k)) ∨ (∃ j, x ∈ range (Ba i j))} ∪ ⋃ j, S.BtowerCarrier i j)
  casson : ∀ _i : ℕ, unitInterval → S.Amb ≃ₜ S.Amb
  casson_N7_shell : ∀ i t, casson i t '' (S.N7 i \ S.N1 i) = S.N7 i \ S.N1 i
  casson_N7_boundary : ∀ i t x, x ∈ S.N7_bdry i \ S.N1_bdry i → casson i t x = x
  aIndexEquiv : ∀ i, S.AIndex i ≃ Fin (S.X2 i) ⊕ (Fin (S.B2 i) ⊕ Fin (S.B3 (i + 1)))
  BminusCarrier : ∀ i, Fin (S.Bcount (i + 1)) → Set (S.M1 i)
  BminusRoot : ∀ i (j : Fin (S.Bcount (i + 1))),
    C(OpenAttachingRegion (S.Btree (i + 1) j), S.M1 i)
  BminusRoot_in : ∀ i j z, BminusRoot i j z ∈ BminusCarrier i j
  BplusCollar : ∀ i j, SceneCollarFrame (S := S) (S.M1 i) (S.Btree i j) (S.BplusCarrier i j)
  BtargetCollar : ∀ i j, SceneCollarFrame (S := S) (S.N7 i) (S.Btree i j) (S.BtowerCarrier i j)
  BminusCollar : ∀ i j, SceneCollarFrame (S := S) (S.M1 i) (S.Btree (i + 1) j) (BminusCarrier i j)
  Bradius : ∀ i, Fin (S.Bcount i) → ℝ
  Bradius_ok : ∀ i j, 0 < Bradius i j ∧ Bradius i j < GlobalSelfPlumbing.normalRadius
  minusRadius : ∀ i, Fin (S.Bcount (i + 1)) → ℝ
  minusRadius_ok : ∀ i j, 0 < minusRadius i j ∧ minusRadius i j < GlobalSelfPlumbing.normalRadius
  Battachment : ∀ i j, SceneCleanAttachment (S := S) (Bpair i j) j
  Bshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (Battachment i j).shadow) (range (Battachment i j').shadow)
  plus_pushed : ∀ i j, ScenePushedCollar (S := S) (Battachment i j) (S.BplusRoot i j)
  minus_attachment : ∀ i j, SceneCleanAttachment (S := S) (Bpair (i + 1) j) j
  minus_shadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (minus_attachment i j).shadow) (range (minus_attachment i j').shadow)
  minus_pushed : ∀ i j, ScenePushedCollar (S := S) (minus_attachment i j) (BminusRoot i j)
  origD_off_plus_collar : ∀ i j st k,
    ((plus_pushed i j).collar st).val ∉ Subtype.val '' range (S.origD i k)
  origD_off_minus_collar : ∀ i j st k,
    ((minus_pushed i j).collar st).val ∉ Subtype.val '' range (S.origD i k)

def IdentOnR5F (S : H3SceneR5F) (M : MiddleR5F S) : Prop :=
  ∀ i v α, S.unverifiedMap i v α = S.cellularBoundary i v (M.aIndexEquiv i α)

structure PassR5F (S : H3SceneR5F) (M : MiddleR5F S) where
  basis : ∀ i, (Fin (S.X3 i) → ℤ) ≃ₗ[ℤ] (Fin (S.X3 i) → ℤ)
  matching : ∀ i, Fin (S.X3 i) ≃ S.AIndex i
  delta : ∀ i v α, S.unverifiedMap i (basis i v) α = v ((matching i).symm α)
  descending : ∀ i, Fin (S.X3 i) → C(Sphere2, S.M2 i)
  embedded : ∀ i k, IsClosedEmbedding (descending i k)
  pass_off_plus_collar : ∀ i j st k,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (descending i k)
  pass_off_minus_collar : ∀ i j st k,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (descending i k)
  pass_negligible : ∀ i, Pi1Negligible (X := S.M2 i)
    {x | (∃ k, x ∈ range (descending i k)) ∨ ∃ α, x ∈ S.augA i α}

structure TowersR5F (S : H3SceneR5F) (M : MiddleR5F S) (Ps : PassR5F S M) where
  Xcount : ℕ → ℕ
  Xtree : ∀ i, Fin (Xcount i) → LevelTree
  XtowerCarrier : ∀ i, Fin (Xcount i) → Set (S.M2 i)
  Xcollar : ∀ i j, SceneCollarFrame (S := S) (S.M2 i) (Xtree i j) (XtowerCarrier i j)
  Xradius : ∀ i, Fin (Xcount i) → ℝ
  Xradius_ok : ∀ i j, 0 < Xradius i j ∧ Xradius i j < GlobalSelfPlumbing.normalRadius
  negligible : ∀ i, Pi1Negligible (X := S.M2 i)
    {x | (∃ k, x ∈ range (Ps.descending i k)) ∨ (∃ α, x ∈ S.augA i α) ∨
      ∃ t, x ∈ XtowerCarrier i t}
  X_off_D : ∀ i t x k, x ∈ XtowerCarrier i t → x ∉ range (Ps.descending i k)
  X_off_A : ∀ i t x α, x ∈ XtowerCarrier i t → x ∉ S.augA i α
  X_off_plus : ∀ i t j, Disjoint (Subtype.val '' XtowerCarrier i t) (Subtype.val '' S.BplusCarrier i j)
  X_off_minus : ∀ i t j, Disjoint (Subtype.val '' XtowerCarrier i t) (Subtype.val '' M.BminusCarrier i j)
  X_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' XtowerCarrier i t
  X_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' XtowerCarrier i t
  minusSourceFraming : ∀ i j,
    SceneWhitneyFramingDatum (M.BminusCollar i j) (M.minusRadius i j) (M.minusRadius_ok i j)
  minusTargetFraming : ∀ i j,
    ScenePinnedFramingDatum (M.BtargetCollar (i + 1) j) (M.minusRadius i j) (M.minusRadius_ok i j)
      (range (M.Bd (i + 1) (M.Bpair (i + 1) j).k)) (range (M.Ba (i + 1) (M.Bpair (i + 1) j).j))
  Xframing : ∀ i j,
    SceneWhitneyFramingDatum (Xcollar i j) (Xradius i j) (Xradius_ok i j)

structure PackageR5F (S : H3SceneR5F) where
  middle : MiddleR5F S
  ident : IdentOnR5F S middle
  pass : PassR5F S middle
  towers : TowersR5F S middle pass

def ActivePackageR5F (S : H3SceneR5F) : Prop :=
  (∃ i, 0 < S.Bcount (i + 1)) ∧ Nonempty (PackageR5F S)

end Poincare4D.H3Y
