import H3XBookkeeping

/-! D2–D7, F:3851–3853 and 3875–3881. The tower supplier and the frame/flow
geometry are data on one post-pass configuration. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5Port H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers
open ThreadingContract (ActualFramedTower)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {N : PassNormalization T} {C : PostPassConfiguration N}
  {a : H3aCertificateR3 T} {F : FlowExportR3 B}

/-- D2, Theorem 10.1 input. Supply actual X towers with coverage of every actual excess. -/
structure ExcessTowerFamily (N : PassNormalization T) (C : PostPassConfiguration N) where
  XT : ∀ i, TowerFamily (T.M2 i)
  pair : ∀ i, Fin (XT i).count → WhitneyPair C i
  coverage : ∀ i, (Fin (XT i).count × Bool) ≃ {e : IntersectionEvent N i // Excess C e}
  coverage_eq : ∀ i j b, (coverage i (j,b)).val = (pair i j).event b

/-- D3X. The target frame and attachment are on the exact D2 tower and pair. -/
structure XFrames (D : ExcessTowerFamily N C) where
  target : ∀ i j, ActualFramedTower R (T.M2 i) ((D.XT i).tree j)
  tower_eq : ∀ i j, (target i j).framed.tower = (D.XT i).tower j
  attachment : ∀ i j, WhitneyAttachment (D.pair i j) (target i j)

def postPassTowers (D : ExcessTowerFamily N C) (G : XFrames D) : PostPassTowers N C where
  XT := D.XT
  pair := D.pair
  coverage := D.coverage
  coverage_eq := D.coverage_eq
  sourceFrame := G.target
  targetFrame := G.target
  source_tower := G.tower_eq
  target_tower := G.tower_eq
  attachment := G.attachment

/-- D3B. Frames for the literal B tower and the literal plus copy. -/
structure BFrames (T : RawMiddle B.core) where
  source : ∀ i j, ActualFramedTower R (T.BthreadLevel i) ((T.Bconstructed i).tree j)
  target : ∀ i j, ActualFramedTower R (T.N i 7) ((T.Bconstructed i).tree j)
  source_eq : ∀ i j, (source i j).framed.tower = T.Bthread i j
  target_eq : ∀ i j, (target i j).framed.tower = (T.Bconstructed i).tower j

variable {X : PostPassTowers N C}

/-- D4 numerical and support choices. Clearance for this choice is consumed by Row 10. -/
structure RequestParameters where
  protectedSet : Set (W U)
  radius : ℝ
  radius_ok : 0 < radius ∧ radius < GlobalSelfPlumbing.normalRadius

private def levelHeight (F : FlowExportR3 B) (S : Set (W U)) : ℝ := by
  classical
  exact if h : Nonempty S then F.flow.height h.some.val else 0

private theorem levelHeight_eq (F : FlowExportR3 B) (S : Set (W U))
    (h : ∀ x y : S, F.flow.height x.val = F.flow.height y.val) (x : S) :
    F.flow.height x.val = levelHeight F S := by
  unfold levelHeight
  rw [dite_eq_left (show Nonempty S from ⟨x⟩)]
  exact h x _

def relativeMorseOfLevels (F : FlowExportR3 B) (S D : Set (W U)) (r : RequestParameters (U := U))
    (hs : ∀ x y : S, F.flow.height x.val = F.flow.height y.val)
    (hd : ∀ x y : D, F.flow.height x.val = F.flow.height y.val) : RelativeMorseData R S D where
  flow := F.flow
  sourceHeight := levelHeight F S
  targetHeight := levelHeight F D
  source_level := levelHeight_eq F S hs
  target_level := levelHeight_eq F D hd
  protectedSet := r.protectedSet
  radius := r.radius
  radius_ok := r.radius_ok

/-- D4. Whole-level compatibility is the exact additional design requirement
of the R4 plus/X port. The selected data must exhibit it. -/
structure RequestLevelLeaves (F : FlowExportR3 B) (T : RawMiddle B.core) (X : PostPassTowers N C) where
  Blevel : ∀ i (_j : Fin (T.Bconstructed i).count),
    (∀ x y : T.BthreadLevel i, F.flow.height x.val = F.flow.height y.val) ∧
    (∀ x y : T.N i 7, F.flow.height x.val = F.flow.height y.val)
  Xlevel : ∀ i (_j : Fin (X.XT i).count), ∀ x y : T.M2 i,
    F.flow.height x.val = F.flow.height y.val
  Bparams : ∀ i (_j : Fin (T.Bconstructed i).count), RequestParameters (U := U)
  Xparams : ∀ i (_j : Fin (X.XT i).count), RequestParameters (U := U)

def requests_of_levels (G : BFrames T) (L : RequestLevelLeaves F T X) : RequestFamily N C X where
  BsourceFrame := G.source
  BtargetFrame := G.target
  Bsource := G.source_eq
  Btarget := G.target_eq
  Bmorse i j := relativeMorseOfLevels F _ _ (L.Bparams i j) (L.Blevel i j).1 (L.Blevel i j).2
  Xmorse i j := relativeMorseOfLevels F _ _ (L.Xparams i j) (L.Xlevel i j) (L.Xlevel i j)

theorem requests_same_X_height (G : BFrames T) (L : RequestLevelLeaves F T X)
    (i : ℕ) (j : Fin (X.XT i).count) :
    ((requests_of_levels G L).Xmorse i j).sourceHeight =
      ((requests_of_levels G L).Xmorse i j).targetHeight := rfl

/-- D3B/D4+, F:3875–3881. The plus attachment on the exact target frame and its
literal pushed collar in the plus copy. -/
structure PlusCollarLeaves (F : FlowExportR3 B) (a : H3aCertificateR3 T)
    (J : RequestFamily N C X) where
  attach : ∀ i j, CleanAttachment ((a.bsys i).cover.pair j) (J.BtargetFrame i j)
    (T.Bconstructed i)
  disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (attach i j).shadow) (range (attach i j').shadow)
  pushed : ∀ i j, PushedCollar F.flow (attach i j).toSheetAttachment (T.Bthread i j)
  off : ∀ i j st, CollarOff X i ((pushed i j).collar st).val

/-- D7, F:3877–3881. The separately marked minus route, not the plus request reused. -/
structure MinusCollarLeaves (F : FlowExportR3 B) (a : H3aCertificateR3 T)
    (X : PostPassTowers N C) where
  request : ∀ i (j : Fin (T.Bconstructed (i+1)).count),
    ThreadingRequestR3 R (T.M1 i) (T.N (i+1) 7) ((T.Bconstructed (i+1)).tree j)
  source : ∀ i j, (request i j).sourceFrame.framed.tower = a.minus.thread i j
  target : ∀ i j, (request i j).targetFrame.framed.tower = (T.Bconstructed (i+1)).tower j
  attach : ∀ i j, CleanAttachment ((a.bsys (i+1)).cover.pair j)
    (request i j).targetFrame (T.Bconstructed (i+1))
  pushed : ∀ i j, PushedCollar F.flow (attach i j).toSheetAttachment (a.minus.thread i j)
  disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (attach i j).shadow) (range (attach i j').shadow)
  flow : ∀ i j, (request i j).flow = F.flow
  off : ∀ i j st, CollarOff X i ((pushed i j).collar st).val

/-- D5 plus clearance needed by the literal R3 certificate. -/
structure XClearanceLeaves (a : H3aCertificateR3 T) (X : PostPassTowers N C) : Prop where
  negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range (N.descending i k)) ∨ (∃ j, x ∈ range (ascending T i j)) ∨
      ∃ t, x ∈ range ((X.XT i).tower t).e}
  off_D : ∀ i t x k, ((X.XT i).tower t).e x ∉ range (N.descending i k)
  off_A : ∀ i t x α, ((X.XT i).tower t).e x ∉ range (ascending T i α)
  off_plus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (T.Bthread i j).e)
  off_minus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (a.minus.thread i j).e)
  shadow_injective : ∀ i j,
    InjOn (X.attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1}
  shadow_off_sheets : ∀ i j (s t : unitInterval), s.val < 1 →
    (∀ k, (X.attachment i j).shadow (s,t) ∉ range (N.descending i k)) ∧
    ∀ α, (X.attachment i j).shadow (s,t) ∉ range (ascending T i α)
  shadow_off_towers : ∀ i j (s t : unitInterval), 0 < s.val →
    ∀ t', (X.attachment i j).shadow (s,t) ∉ range ((X.XT i).tower t').e
  shadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (X.attachment i j).shadow) (range (X.attachment i j').shadow)
  shadow_off_copies : ∀ i j (s t : unitInterval),
    (∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (T.Bthread i j').e) ∧
    ∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (a.minus.thread i j').e

def h3d_of_named_leaves (F : FlowExportR3 B) (a : H3aCertificateR3 T)
    (D : ExcessTowerFamily N C) (DX : XFrames D) (DB : BFrames T)
    (L : RequestLevelLeaves F T (postPassTowers D DX))
    (Pplus : PlusCollarLeaves F a (requests_of_levels DB L))
    (Pminus : MinusCollarLeaves F a (postPassTowers D DX))
    (Z : XClearanceLeaves a (postPassTowers D DX)) :
    H3dCertificateR3 F.flow a (postPassTowers D DX) (requests_of_levels DB L) where
  base :=
    { not_moved := fun _ _ => rfl
      same_height := requests_same_X_height DB L
      negligible := Z.negligible
      Battachment := Pplus.attach
      Bshadows_disjoint := Pplus.disjoint
      plus_pushed := Pplus.pushed
      minusRequest := Pminus.request
      minus_source := Pminus.source
      minus_target := Pminus.target
      minus_attachment := Pminus.attach
      minus_pushed := Pminus.pushed
      minus_shadows_disjoint := Pminus.disjoint
      B_flow := fun _ _ => rfl
      X_flow := fun _ _ => rfl
      minus_flow := Pminus.flow
      X_off_D := Z.off_D
      X_off_A := Z.off_A
      X_off_plus := Z.off_plus
      X_off_minus := Z.off_minus
      Xshadow_injective := Z.shadow_injective
      Xshadow_off_sheets := Z.shadow_off_sheets
      Xshadow_off_towers := Z.shadow_off_towers
      Xshadows_disjoint := Z.shadows_disjoint
      Xshadow_off_copies := Z.shadow_off_copies }
  plus_collar_off := Pplus.off
  minus_collar_off := Pminus.off

#print axioms requests_same_X_height
#print axioms h3d_of_named_leaves
end Poincare4D.H3X
