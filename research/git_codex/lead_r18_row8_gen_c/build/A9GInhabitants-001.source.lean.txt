import A9GDisjoint
import A9GCrossingsBased

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

open Set Topology
namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open A9X A9Y

/-! ### T1 Gate Root: `Row3GeometryR32 Q S joinSupportR2` on any tree without uniqueness hypotheses -/

def generalCollarGeometryR2 {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ : PortIndex Q 1)
    (C : OrientedCharts A9Y.FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    Row3GeometryR32 Q S joinSupportR2 where
  charts := C
  compatible := hC
  interior_covered := hcover
  base := (collarPortParams S hSeam a₀).collarCore 0
  core a := (collarPortParams S hSeam a).collarCore
  core_proper a := (collarPortParams S hSeam a).collarCore_proper
  core_off_boundary a z := (collarPortParams S hSeam a).collarCore_off_boundary z
  core_disjoint a b hab := collarCore_disjoint S hSeam a b hab
  core_track a := (collarPortParams S hSeam a).collarTrack
  core_track_proper a := (collarPortParams S hSeam a).collarTrack_proper
  core_track_zero a z := (collarPortParams S hSeam a).collarTrack_zero z
  core_track_one a z := (collarPortParams S hSeam a).collarTrack_one z
  bend_closed := joinSupportR2_closed
  core_track_fixed a m z hz := (collarPortParams S hSeam a).collarTrack_fixed m z hz
  core_immersion a := (collarPortParams S hSeam a).collarCoreImmersion C hC hcover
  core_regular _ := rfl
  crossings a := collarCore_normalCrossings_general S hSeam C hC hcover a
  core_based a := collarCore_based S hSeam a₀ a
  torus_radius := Row34R3.witnessedRadius
  torus_radius_mem := Row34R3.witnessedRadius_mem
  torus := joinedTorus
  torus_eq _ _ := rfl
  torus_immersion := joinedTorusImmersion S C hC hcover
  torus_regular _ := rfl
  single a := (collarPortParams S hSeam a).collarCore_transverseSingle C hC hcover
  other_core a b hab := joinedTorus_disjoint_collarCore S hSeam a b hab

/-! ### Universal supplier for EVERY tree `Q` possessing a level-1 port `a₀` -/

def suppliedStageR2 (Q : LevelTree) : SmoothStage Q 2 :=
  (smoothStageWithSeamRead Q 2).choose

theorem suppliedStageR2_seamRead (Q : LevelTree) : SeamRead (suppliedStageR2 Q) :=
  (smoothStageWithSeamRead Q 2).choose_spec

def suppliedAtlasR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    OrientedCharts A9Y.FourSpace (Handle Q) :=
  orientedStageInteriorAtlas (suppliedStageR2 Q)
    (stageInteriorReference_actual (suppliedStageR2 Q) a₀)

theorem suppliedAtlasR2_compatible (Q : LevelTree) (a₀ : PortIndex Q 1) :
    RootChartsCompatible (suppliedStageR2 Q) (suppliedAtlasR2 Q a₀) :=
  orientedStageInteriorAtlas_compatible _ _

theorem suppliedAtlasR2_cover (Q : LevelTree) (a₀ : PortIndex Q 1)
    (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) :
    x.val ∈ (suppliedAtlasR2 Q a₀).regular :=
  orientedStageInteriorAtlas_cover _ _ x hx

/-- Inhabitant of `Row3GeometryR32` for every tree `Q : LevelTree` with a level-1 port `a₀`. -/
def everyPortTreeGeometryR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    Row3GeometryR32 Q (suppliedStageR2 Q) joinSupportR2 :=
  generalCollarGeometryR2 (suppliedStageR2 Q) (suppliedStageR2_seamRead Q) a₀
    (suppliedAtlasR2 Q a₀) (suppliedAtlasR2_compatible Q a₀) (suppliedAtlasR2_cover Q a₀)

/-! ### T2 Gate Root: closed-term inhabitant on `multiPortTree` (opposite-sign sibling ports) -/

private def mpWidth : ℕ → ℕ :=
  fun d => Nat.rec 1 (fun d' _ => Nat.rec 1 (fun d'' _ => Nat.rec 2 (fun _ _ => 3) d'') d') d

private def mpKinkCount : (d : ℕ) → Fin (mpWidth d) → ℕ :=
  Nat.rec (motive := fun d => Fin (mpWidth d) → ℕ)
    (fun _ => 1)
    (fun d' _ => Nat.rec (motive := fun d' => Fin (mpWidth (d' + 1)) → ℕ)
      (fun _ => 2)
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (mpWidth (d'' + 2)) → ℕ)
        (fun v => if v.val = 0 then 2 else 1)
        (fun _ _ _ => 1) d'') d')

private def mpSign : (d : ℕ) → (v : Fin (mpWidth d)) → Fin (mpKinkCount d v) → Bool :=
  Nat.rec (motive := fun d => (v : Fin (mpWidth d)) → Fin (mpKinkCount d v) → Bool)
    (fun _ _ => false)
    (fun d' _ => Nat.rec (motive := fun d' => (v : Fin (mpWidth (d' + 1))) → Fin (mpKinkCount (d' + 1) v) → Bool)
      (fun _ i => decide (i.val = 1))
      (fun d'' _ => Nat.rec (motive := fun d'' => (v : Fin (mpWidth (d'' + 2))) → Fin (mpKinkCount (d'' + 2) v) → Bool)
        (fun _ i => decide (i.val = 1))
        (fun _ _ _ _ => false) d'') d')

private def mpChildren0 : Fin 1 ≃ Σ _ : Fin 1, Fin 1 where
  toFun _ := ⟨0, 0⟩
  invFun _ := 0
  left_inv x := Subsingleton.elim _ x
  right_inv p := Sigma.ext (Subsingleton.elim _ p.1) (heq_of_eq (Subsingleton.elim _ p.2))

private def mpChildren1 : Fin 2 ≃ Σ _ : Fin 1, Fin 2 where
  toFun i := ⟨0, i⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := Sigma.ext (Subsingleton.elim _ p.1) HEq.rfl

private def mpChildren2 : Fin 3 ≃ Σ v : Fin 2, Fin (if v.val = 0 then 2 else 1) where
  toFun i :=
    if h0 : i.val = 0 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    else if h1 : i.val = 1 then ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    else ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  invFun p :=
    if hv : p.1.val = 0 then
      if hp : p.2.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    else ⟨2, by decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨v, j⟩
    fin_cases v <;> fin_cases j <;> rfl

private def mpChildrenSucc (n : ℕ) : Fin n ≃ Σ _ : Fin n, Fin 1 where
  toFun v := ⟨v, 0⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ p.2))

private def mpChildren : (d : ℕ) → Fin (mpWidth (d + 1)) ≃ Σ v : Fin (mpWidth d), Fin (mpKinkCount d v) :=
  Nat.rec (motive := fun d => Fin (mpWidth (d + 1)) ≃ Σ v : Fin (mpWidth d), Fin (mpKinkCount d v))
    mpChildren0
    (fun d' _ => Nat.rec (motive := fun d' => Fin (mpWidth (d' + 2)) ≃ Σ v : Fin (mpWidth (d' + 1)), Fin (mpKinkCount (d' + 1) v))
      mpChildren1
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (mpWidth (d'' + 3)) ≃ Σ v : Fin (mpWidth (d'' + 2)), Fin (mpKinkCount (d'' + 2) v))
        mpChildren2
        (fun _ _ => mpChildrenSucc 3) d'') d')

/-- Named tree with two sibling level-1 ports of opposite kink signs (and child counts 2 and 1). -/
def multiPortTree : LevelTree where
  width := mpWidth
  width_zero := rfl
  kinkCount := mpKinkCount
  sign := mpSign
  children := mpChildren

def multiPortPos : PortIndex multiPortTree 1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def multiPortNeg : PortIndex multiPortTree 1 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

theorem multiPortPos_ne_multiPortNeg : multiPortPos ≠ multiPortNeg := by decide

theorem multiPort_same_parent : multiPortPos.1 = multiPortNeg.1 := rfl

theorem multiPort_opposite_signs :
    multiPortTree.sign 1 multiPortPos.1 multiPortPos.2 = false ∧
    multiPortTree.sign 1 multiPortNeg.1 multiPortNeg.2 = true := ⟨rfl, rfl⟩

theorem multiPort_childCounts :
    childCount multiPortTree 1 multiPortPos = 2 ∧
    childCount multiPortTree 1 multiPortNeg = 1 := ⟨rfl, rfl⟩

theorem multiPortTree_low : LowNonterminal multiPortTree 2 := by
  intro d hd v
  interval_cases d
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_succ 1
  · fin_cases v <;> decide

abbrev multiPortStageR2 : SmoothStage multiPortTree 2 := suppliedStageR2 multiPortTree

/-- **T2 gate root (CLOSED TERM)**: inhabitant of `Row3GeometryR32` on `multiPortTree`, which has
two distinct sibling ports `multiPortPos ≠ multiPortNeg` of opposite kink signs (`false` and `true`)
and child kink counts `2` and `1`. -/
def multiPortGeometryR2 :
    Row3GeometryR32 multiPortTree multiPortStageR2 joinSupportR2 :=
  everyPortTreeGeometryR2 multiPortTree multiPortPos

/-! ### Non-`LowNonterminal` witness with both a 2-kink child port and a 0-kink child port -/

private def ztWidth : ℕ → ℕ :=
  fun d => Nat.rec 1 (fun d' _ => Nat.rec 1 (fun _ _ => 2) d') d

private def ztKinkCount : (d : ℕ) → Fin (ztWidth d) → ℕ :=
  Nat.rec (motive := fun d => Fin (ztWidth d) → ℕ)
    (fun _ => 1)
    (fun d' _ => Nat.rec (motive := fun d' => Fin (ztWidth (d' + 1)) → ℕ)
      (fun _ => 2)
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (ztWidth (d'' + 2)) → ℕ)
        (fun v => if v.val = 0 then 2 else 0)
        (fun _ _ _ => 1) d'') d')

private def ztSign : (d : ℕ) → (v : Fin (ztWidth d)) → Fin (ztKinkCount d v) → Bool :=
  Nat.rec (motive := fun d => (v : Fin (ztWidth d)) → Fin (ztKinkCount d v) → Bool)
    (fun _ _ => false)
    (fun d' _ => Nat.rec (motive := fun d' => (v : Fin (ztWidth (d' + 1))) → Fin (ztKinkCount (d' + 1) v) → Bool)
      (fun _ i => decide (i.val = 1))
      (fun _ _ _ _ => false) d')

private def ztChildren2 : Fin 2 ≃ Σ v : Fin 2, Fin (if v.val = 0 then 2 else 0) where
  toFun i := ⟨⟨0, by decide⟩, ⟨i.val, by simpa using i.isLt⟩⟩
  invFun p :=
    if hv : p.1.val = 0 then ⟨p.2.val, by have h := p.2.isLt; simp [hv] at h; omega⟩
    else ⟨0, by decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨v, j⟩
    fin_cases v
    · fin_cases j <;> rfl
    · exact Fin.elim0 j

private def ztChildren : (d : ℕ) → Fin (ztWidth (d + 1)) ≃ Σ v : Fin (ztWidth d), Fin (ztKinkCount d v) :=
  Nat.rec (motive := fun d => Fin (ztWidth (d + 1)) ≃ Σ v : Fin (ztWidth d), Fin (ztKinkCount d v))
    mpChildren0
    (fun d' _ => Nat.rec (motive := fun d' => Fin (ztWidth (d' + 2)) ≃ Σ v : Fin (ztWidth (d' + 1)), Fin (ztKinkCount (d' + 1) v))
      mpChildren1
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (ztWidth (d'' + 3)) ≃ Σ v : Fin (ztWidth (d'' + 2)), Fin (ztKinkCount (d'' + 2) v))
        ztChildren2
        (fun _ _ => mpChildrenSucc 2) d'') d')

def zeroTwoChildTree : LevelTree where
  width := ztWidth
  width_zero := rfl
  kinkCount := ztKinkCount
  sign := ztSign
  children := ztChildren

def zeroTwoPos : PortIndex zeroTwoChildTree 1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def zeroTwoNeg : PortIndex zeroTwoChildTree 1 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

theorem zeroTwoPos_ne_zeroTwoNeg : zeroTwoPos ≠ zeroTwoNeg := by decide

theorem zeroTwo_counts :
    childCount zeroTwoChildTree 1 zeroTwoPos = 2 ∧
    childCount zeroTwoChildTree 1 zeroTwoNeg = 0 ∧
    ¬ LowNonterminal zeroTwoChildTree 2 := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  exact Nat.lt_irrefl 0 (h 2 le_rfl ⟨1, by decide⟩)

def zeroTwoGeometryR2 :
    Row3GeometryR32 zeroTwoChildTree (suppliedStageR2 zeroTwoChildTree) joinSupportR2 :=
  everyPortTreeGeometryR2 zeroTwoChildTree zeroTwoPos

end Poincare4D.A9G
