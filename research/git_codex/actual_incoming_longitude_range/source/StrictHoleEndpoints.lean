import StrictHoleGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingLongitudeRange
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageMeridian ThreeStageSmoothAtlas
open ActualCassonMarkedNullityNextSpec ActualSameSeamMeridianNextSpec ActualPureMarkedCutNextSpec
variable {n : ℕ}

theorem strictHoleHomotopy_value (T : LevelTree) (v : Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (b : Bool) (p : I × loopCircle) :
    saVal T v (strictHoleHomotopy T v j b p)=
      sheetPoint T v j b ⟨strictHoleCoords (T.sign 1 v) (j,b) p,strictHoleCoords_cross _ _ p⟩ := rfl

theorem strictHoleCoords_zero (sign : Fin n → Bool) (a : Label n) (θ : loopCircle) :
    strictHoleCoords sign a (0, θ) = (portRadius • (phaseCoordinate θ : Plane),
      meridianRadius • ((phaseCoordinate θ : Plane) ^ holeExp sign a * otherField sign a (holePoint a θ))) := by
  have hs : shrunkPoint a 0 θ = holePoint a θ := by simp [shrunkPoint, holePoint]
  have hr : interiorHoleRadii a.2 ((0 : I) : ℝ) = (portRadius, meridianRadius) := by
    rw [Set.Icc.coe_zero]
    exact interiorHoleRadii_start a.2
  simp only [strictHoleCoords, hs, hr]

theorem strictHoleHomotopy_zero (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool)
    (θ : loopCircle) : saVal T v (strictHoleHomotopy T v j b (0, θ)) = (holeLoop T v (j, b) θ).val := by
  have hcross : CrossR ((holeSrc (j, b) θ : Plane) - center (j, b))
      ((fieldN (T.sign 1 v) 1 (holePoint (j, b) θ) : GlobalPlumbingPushOff.NormalDisk) : Plane) :=
    Or.inl ⟨by rw [← dist_eq_norm]; exact (dist_holePoint (j, b) θ).le,
      mem_closedBall_zero_iff.mp (fieldN (T.sign 1 v) 1 (holePoint (j, b) θ)).2⟩
  rw [strictHoleHomotopy_value]
  change sheetPoint T v j b ⟨strictHoleCoords (T.sign 1 v) (j,b) (0,θ),strictHoleCoords_cross _ _ _⟩ = blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v)
    (fieldN (T.sign 1 v) 1 (holePoint (j, b) θ)) (holeSrc (j, b) θ))
  rw [pushOff_eq_sheet T v j b _ _ (dist_holePoint (j, b) θ).le hcross]
  congr 1
  apply Subtype.ext
  change strictHoleCoords (T.sign 1 v) (j, b) (0, θ) = _
  rw [strictHoleCoords_zero]
  refine Prod.ext ?_ ?_
  · change portRadius • (phaseCoordinate θ : Plane) = holePoint (j, b) θ - center (j, b)
    rw [holePoint, add_sub_cancel_left]
  · change meridianRadius • _ = meridianRadius • fieldAt (T.sign 1 v) 1 (holePoint (j, b) θ)
    rw [fieldAt_one_split _ (j, b), unitAt_holePoint]

theorem strictHoleCoords_one (sign : Fin n → Bool) (a : Label n) (θ : loopCircle) :
    strictHoleCoords sign a (1, θ) = ((interiorHoleRadii a.2 1).1 • (phaseCoordinate θ : Plane),
      (interiorHoleRadii a.2 1).2 • (((phaseCoordinate θ ^ holeExp sign a * centrePhase sign a : Circle)) : Plane)) := by
  have hs : shrunkPoint a 1 θ = center a := by simp [shrunkPoint]
  simp only [strictHoleCoords, hs, Set.Icc.coe_one, Circle.coe_mul, Circle.coe_zpow]
  rfl

theorem strictHoleHomotopy_one (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool) :
    ∃ α β : Circle, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ θ, saVal T v (strictHoleHomotopy T v j b (1, θ)) =
      TorusNeighborhood.innerTorPoint T v j (α * phaseCoordinate θ ^ (-(epsZ (T.sign 1 v j)) * k), β * phaseCoordinate θ ^ k) := by
  set ε := epsZ (T.sign 1 v j) with hε
  set γ := centrePhase (T.sign 1 v) (j, b)
  cases b
  · refine ⟨1, γ, -ε, by rcases epsZ_cases (T.sign 1 v j) with h | h <;> simp [hε, h], fun θ => ?_⟩
    rw [strictHoleHomotopy_value]
    unfold sheetPoint TorusNeighborhood.innerTorPoint TorusNeighborhood.collarPoint
    congr 3
    apply Subtype.ext
    change strictHoleCoords (T.sign 1 v) (j, false) (1, θ) = TorusNeighborhood.collarAmbient _ TorusNeighborhood.innerCentre
    rw [strictHoleCoords_one, interiorHoleRadii_end_false]
    unfold TorusNeighborhood.collarAmbient TorusNeighborhood.innerCentre
    have hn : normalRadius = 1/8 := by norm_num [normalRadius]
    rw [hn]
    norm_num only [TorusNeighborhood.collarWidth,one_mul,zero_add,add_zero,neg_div]
    have hee : -ε * -ε = 1 := by rw [neg_mul_neg]; exact epsZ_mul_self _
    refine Prod.ext ?_ ?_
    · change (7/64 : ℝ) • (phaseCoordinate θ : Plane) = (7/64 : ℝ) • (((phaseCoordinate θ ^ (-ε * -ε) : Circle)) : Plane)
      rw [hee, zpow_one]
    · change faceRadius • ((phaseCoordinate θ ^ holeExp (T.sign 1 v) (j, false) * γ : Circle) : Plane) =
        faceRadius • ((γ * phaseCoordinate θ ^ (-ε) : Circle) : Plane)
      rw [mul_comm]
      rfl
  · refine ⟨γ ^ ε, 1, ε, epsZ_cases _, fun θ => ?_⟩
    rw [strictHoleHomotopy_value]
    unfold sheetPoint TorusNeighborhood.innerTorPoint TorusNeighborhood.collarPoint
    congr 3
    apply Subtype.ext
    change sheetAmbient (T.sign 1 v j) true (strictHoleCoords (T.sign 1 v) (j, true) (1, θ)).1
      (strictHoleCoords (T.sign 1 v) (j, true) (1, θ)).2 = TorusNeighborhood.collarAmbient _ TorusNeighborhood.innerCentre
    rw [strictHoleCoords_one, interiorHoleRadii_end_true]
    unfold TorusNeighborhood.collarAmbient TorusNeighborhood.innerCentre
    have hn : normalRadius = 1/8 := by norm_num [normalRadius]
    rw [hn]
    norm_num only [TorusNeighborhood.collarWidth,one_mul,zero_add,add_zero,neg_div]
    simp only [sheetAmbient, ↓reduceIte, KinkyPlumbing.signedSwap_apply]
    rw [planeTwist_circle, planeTwist_circle]
    refine Prod.ext ?_ ?_
    · change (7/64 : ℝ) • (((phaseCoordinate θ ^ holeExp (T.sign 1 v) (j, true) * γ) ^ ε : Circle) : Plane) =
        (7/64 : ℝ) • ((γ ^ ε * phaseCoordinate θ ^ (-ε * ε) : Circle) : Plane)
      rw [mul_zpow, ← zpow_mul, mul_comm (phaseCoordinate θ ^ _) _]
      rfl
    · change faceRadius • ((phaseCoordinate θ ^ ε : Circle) : Plane) =
        faceRadius • ((phaseCoordinate θ ^ ε : Circle) : Plane)
      rfl


end Poincare4D.ActualIncomingLongitudeRange
