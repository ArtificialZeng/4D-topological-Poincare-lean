import DepthActualInputs

/-!
# CL-ACTUAL-DEPTH-DESIGN, CP0 (part 2): actual pattern paths, the forced-equality diagnostic, the corrected contract

Root dispatch `8bac9e4f6`.

* `actPath T d w` and `stdPath T d w` are the ACTUAL and the STANDARD pattern paths of a vertex `w` at depth `d`. Each
  composes, along the ORIGINAL ancestor ports `T.children`, the actual child patterns `patternAct` (MC4) or the
  standard ones `patternStd` (gauge `rL = true`, `rN = sign`). `actPath` is DEFINED from the original tree data, and
  **`nodeEmbedding_cofaceParam` PROVES** that it is what the original `nodeEmbedding` does:
  `nodeEmbedding T d w (cofaceParam _ a) = cofaceParam root (actPath T d w a)`.
* **The diagnostic** (root's correction, proved here, not taken on authority).
  - `forced_pattern_eq`: if one map carries the actual parent tube POINTWISE onto the standard one, and the actual
    child tube pointwise onto the standard one, then the actual child pattern IS the standard one.
  - `pointwiseDepthDesign_forces`: the uncorrected proposal (`PointwiseDepthDesign`, item 2 of `7730e17db`) at depth
    `d + 2` forces `patternAct = patternStd` at every port of depth `d + 1`. MC4 supplies only
    `P ∘ patternAct = patternStd` with a possibly nontrivial `P`.
* **The corrected finite-depth contract** `DepthDesign T D G`:
  - `G` fixes the outer torus pointwise;
  - every actual tube of depth `≤ D` goes SETWISE onto its standard tube;
  - each tube's parameter boundary keeps the exact original marking pointwise;
  - the deepest level `D` is pointwise.

  `DepthDesignFamily T` asks for designs at all finite depths, where every increment `G (D+1) ∘ (G D)⁻¹` is the
  identity OFF the standard depth-`D` tubes (a target-coordinate support condition).
* Nonvacuity: `depthDesign_zero` (the identity) and `depthDesign_one` (the root node pattern).

Not claimed: the full finite family (CP2), any limit, infinite convergence, diameter decay, smoothness, six-stage
control, Casson standardness, DET or Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDepthDesign

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)

/-- The standard child pattern, in the gauge realized by the gluing (`rL = true`, `rN = sign`). -/
abbrev stdPattern {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : Parameters → Parameters :=
  patternStd sign (fun _ => true) sign k

/-- **The actual pattern path** of a vertex: the actual child patterns along its ORIGINAL ancestor ports. (An explicit
`Nat.rec`, so that no compiler-only unsafe auxiliary declaration is generated.) -/
noncomputable def actPath (T : LevelTree) (d : ℕ) : Vertex T d → Parameters → Parameters :=
  Nat.rec (motive := fun d => Vertex T d → Parameters → Parameters) (fun _ => id)
    (fun d ih w => ih (T.children d w).1 ∘ patternAct (T.sign d (T.children d w).1) (T.children d w).2) d

/-- **The standard pattern path**, along the same original ports. -/
noncomputable def stdPath (T : LevelTree) (d : ℕ) : Vertex T d → Parameters → Parameters :=
  Nat.rec (motive := fun d => Vertex T d → Parameters → Parameters) (fun _ => id)
    (fun d ih w => ih (T.children d w).1 ∘ stdPattern (T.sign d (T.children d w).1) (T.children d w).2) d

theorem actPath_zero (T : LevelTree) (w : Vertex T 0) : actPath T 0 w = id := rfl

theorem stdPath_zero (T : LevelTree) (w : Vertex T 0) : stdPath T 0 w = id := rfl

theorem actPath_succ (T : LevelTree) (d : ℕ) (w : Vertex T (d + 1)) :
    actPath T (d + 1) w =
      actPath T d (T.children d w).1 ∘ patternAct (T.sign d (T.children d w).1) (T.children d w).2 := rfl

theorem stdPath_succ (T : LevelTree) (d : ℕ) (w : Vertex T (d + 1)) :
    stdPath T (d + 1) w =
      stdPath T d (T.children d w).1 ∘ stdPattern (T.sign d (T.children d w).1) (T.children d w).2 := rfl

/-- **The actual identification**: the original tree places the coattaching solid torus of every vertex as the root's
coattaching solid torus composed with the vertex's actual pattern path. -/
theorem nodeEmbedding_cofaceParam (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T d) (a : Parameters),
    CassonDesignRealization.ArbitraryTree.nodeEmbedding T d w (cofaceParam (T.kinkCount d w) a) =
      cofaceParam (T.kinkCount 0 (rootVertex T)) (actPath T d w a)
  | 0, w, a => by
    have hw := rootVertex_unique T w
    subst hw
    rfl
  | d + 1, w, a => by
    change CassonDesignRealization.ArbitraryTree.nodeEmbedding T d (T.children d w).1
        (CassonDesignRealization.ArbitraryTree.cap (T.sign d (T.children d w).1) (T.children d w).2
          (T.kinkCount (d + 1) w) (cofaceParam (T.kinkCount (d + 1) w) a)) = _
    rw [cap_cofaceParam, ← cofaceParam_patternAct, nodeEmbedding_cofaceParam T d]
    rfl

theorem continuous_actPath (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T d), Continuous (actPath T d w)
  | 0, _ => continuous_id
  | d + 1, _ => (continuous_actPath T d _).comp (continuous_patternAct _ _)

theorem injective_actPath (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T d), Injective (actPath T d w)
  | 0, _ => injective_id
  | d + 1, _ => (injective_actPath T d _).comp (injective_patternAct _ _)

theorem continuous_stdPath (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T d), Continuous (stdPath T d w)
  | 0, _ => continuous_id
  | d + 1, _ => (continuous_stdPath T d _).comp (continuous_patternStd _ _)

theorem injective_stdPath (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T d), Injective (stdPath T d w)
  | 0, _ => injective_id
  | d + 1, _ => (injective_stdPath T d _).comp (injective_patternStd _ _)

/-! ### The diagnostic -/

/-- **Forced pattern equality.** If one map `G` carries the actual parent tube POINTWISE onto the standard one AND the
actual child tube pointwise onto the standard one, then the actual child pattern is the standard child pattern. -/
theorem forced_pattern_eq {X : Type*} (G actP stdP pA pS : X → X) (hstd : Injective stdP)
    (hP : ∀ a, G (actP a) = stdP a) (hC : ∀ a, G (actP (pA a)) = stdP (pS a)) : pA = pS := by
  funext a
  apply hstd
  rw [← hP, hC]

/-- The uncorrected proposal (item 2 of `7730e17db`): ONE `G` with POINTWISE equalities at every depth `≤ D`. -/
def PointwiseDepthDesign (T : LevelTree) (D : ℕ) : Prop :=
  ∃ G : Parameters ≃ₜ Parameters, (∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → G a = a) ∧
    ∀ d ≤ D, ∀ (w : Vertex T d) (a : Parameters), G (actPath T d w a) = stdPath T d w a

/-- **The diagnostic**: the uncorrected contract at depth `d + 2` FORCES the actual pattern of every port at depth
`d + 1` to be literally the standard pattern. -/
theorem pointwiseDepthDesign_forces (T : LevelTree) (d : ℕ) (h : PointwiseDepthDesign T (d + 1 + 1))
    (w : Vertex T (d + 1 + 1)) :
    patternAct (T.sign (d + 1) (T.children (d + 1) w).1) (T.children (d + 1) w).2 =
      stdPattern (T.sign (d + 1) (T.children (d + 1) w).1) (T.children (d + 1) w).2 := by
  obtain ⟨G, -, hG⟩ := h
  exact forced_pattern_eq G (actPath T (d + 1) (T.children (d + 1) w).1)
    (stdPath T (d + 1) (T.children (d + 1) w).1) _ _ (injective_stdPath T (d + 1) _)
    (hG (d + 1) (Nat.le_succ _) _) (hG (d + 1 + 1) le_rfl w)

/-! ### The corrected finite-depth contract -/

/-- **The corrected finite-depth design** at depth `D` (BRIEF `8bac9e4f6`). -/
structure DepthDesign (T : LevelTree) (D : ℕ) (G : Parameters ≃ₜ Parameters) : Prop where
  /-- `G` fixes the outer boundary torus pointwise. -/
  outer : ∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → G a = a
  /-- Every actual tube of depth `≤ D` goes onto its standard tube, SETWISE. -/
  setwise : ∀ d ≤ D, ∀ w : Vertex T d, G '' range (actPath T d w) = range (stdPath T d w)
  /-- Each tube's parameter boundary keeps the exact original marking, pointwise. -/
  marking : ∀ d ≤ D, ∀ (w : Vertex T d) (a : Parameters), ‖(a.2 : ℂ)‖ = 2 → G (actPath T d w a) = stdPath T d w a
  /-- The deepest level keeps the whole pointwise parameter formula. -/
  deepest : ∀ (w : Vertex T D) (a : Parameters), G (actPath T D w a) = stdPath T D w a

/-- The standard tubes of depth `D`. -/
def stdTubes (T : LevelTree) (D : ℕ) : Set Parameters := ⋃ w : Vertex T D, range (stdPath T D w)

/-- **The corrected finite-depth family**: designs at every finite depth. Each relative increment
`G (D+1) ∘ (G D)⁻¹` is the identity OFF the standard depth-`D` tubes (a TARGET-coordinate support condition). -/
def DepthDesignFamily (T : LevelTree) : Prop :=
  ∃ G : ℕ → Parameters ≃ₜ Parameters, G 0 = Homeomorph.refl Parameters ∧ (∀ D, DepthDesign T D (G D)) ∧
    ∀ (D : ℕ) (y : Parameters), y ∉ stdTubes T D → G (D + 1) ((G D).symm y) = y

/-! ### Nonvacuity at depths `0` and `1` -/

theorem depthDesign_zero (T : LevelTree) : DepthDesign T 0 (Homeomorph.refl Parameters) where
  outer _ _ := rfl
  setwise d hd w := by
    obtain rfl : d = 0 := Nat.le_zero.mp hd
    rw [actPath_zero, stdPath_zero]
    exact image_id _
  marking d hd w a _ := by
    obtain rfl : d = 0 := Nat.le_zero.mp hd
    rfl
  deepest _ _ := rfl

/-- At depth one, the root node pattern of MC4 is a corrected design. -/
theorem depthDesign_one (T : LevelTree) : ∃ G : Parameters ≃ₜ Parameters, DepthDesign T 1 G := by
  obtain ⟨P, hP, hk⟩ := nodePattern (T.sign 0 (rootVertex T))
  have hroot : ∀ (v : Vertex T 0) (k : Fin (T.kinkCount 0 v)) (a : Parameters),
      P (patternAct (T.sign 0 v) k a) = stdPattern (T.sign 0 v) k a := by
    intro v
    have hv := rootVertex_unique T v
    subst hv
    exact hk
  have hdeep : ∀ (w : Vertex T 1) (a : Parameters), P (actPath T 1 w a) = stdPath T 1 w a :=
    fun w a => hroot _ _ a
  refine ⟨P, ⟨hP, fun d hd w => ?_, fun d hd w a ha => ?_, hdeep⟩⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · rw [actPath_zero, stdPath_zero, range_id]
      exact image_univ_of_surjective P.surjective
    · rw [← range_comp]
      exact congrArg range (funext (hdeep w))
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · exact hP a ha
    · exact hdeep w a

end Poincare4D.ActualDepthDesign
