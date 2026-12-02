import ActualUnaryShellRadialClamp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (PrototypeAmbient)

/-- The same actual chart inverse on a continuously read subset of its range. -/
def shellRadialInverse (T : LevelTree) (b : End T) (n : ℕ) {X : Type*} [TopologicalSpace X]
    (f : C(X,Parameters)) (h : ∀ x, f x ∈ range (unaryShellRadialChart T b n)) :
    C(X,unaryRawRadialGuard T b n) :=
  let e := (unaryShellRadialChart_openEmbedding T b n).isEmbedding.toHomeomorph
  ⟨fun x => e.symm ⟨f x,h x⟩,e.symm.continuous.comp (f.continuous.subtype_mk _)⟩

theorem shellRadialInverse_read (T : LevelTree) (b : End T) (n : ℕ)
    {X : Type*} [TopologicalSpace X] (f : C(X,Parameters))
    (h : ∀ x, f x ∈ range (unaryShellRadialChart T b n)) (x : X) :
    unaryShellRadialChart T b n (shellRadialInverse T b n f h x) = f x :=
  congrArg Subtype.val
    (((unaryShellRadialChart_openEmbedding T b n).isEmbedding.toHomeomorph).apply_symm_apply ⟨f x,h x⟩)

private def rightRawCoordinate (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(unaryShellCoverRight T b d e W,unaryRawRadialGuard T b (d+e)) :=
  shellRadialInverse T b (d+e)
    ⟨fun x => x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    (fun x => by
      obtain ⟨p,_,he⟩ := x.property
      exact ⟨p,he⟩)

private theorem rightRawCoordinate_read (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : unaryShellCoverRight T b d e W) :
    unaryShellRadialChart T b (d+e) (rightRawCoordinate T b d e W x) = x.val.val :=
  shellRadialInverse_read T b _ _ _ x

private theorem rightRawCoordinate_lt (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : unaryShellCoverRight T b d e W) :
    ‖(rightRawCoordinate T b d e W x).val.2‖ < W.upper := by
  apply (unaryShellRadialChart_mem_openDisk_iff T b _ _ _).mp
  rw [rightRawCoordinate_read]
  exact x.property

private theorem norm_rawRightClamp_le (t : unitInterval) (p : PrototypeAmbient) :
    ‖(rawRightClamp t p).2‖ ≤ ‖p.2‖ := by
  by_cases h : ‖p.2‖ ≤ 2
  · rw [rawRightClamp_fixes_child t p h]
  · have hge := (lt_of_not_ge h).le
    rw [rawRightClamp_of_ge t p hge]
    exact (rawInterpolateToRim_radius_between t p (lt_of_lt_of_le (by norm_num) hge)).2.trans
      (max_eq_left hge).le

private def rightRawPointAt (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval)
    (x : unaryShellCoverRight T b d e W) : unaryRawRadialGuard T b (d+e) :=
  ⟨rawRightClamp t (rightRawCoordinate T b d e W x).val,W.upper_inside
    ((norm_rawRightClamp_le t _).trans (rightRawCoordinate_lt T b d e W x).le)⟩

private theorem rightRawPointAt_in_total (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval)
    (x : unaryShellCoverRight T b d e W) :
    unaryShellRadialChart T b (d+e) (rightRawPointAt T b d e W t x) ∈ signedFiniteShell T b d (e+1) := by
  let p := rightRawCoordinate T b d e W x
  let q := rightRawPointAt T b d e W t x
  by_cases h : ‖p.val.2‖ ≤ 2
  · have hqp : q = p := Subtype.ext (rawRightClamp_fixes_child t p.val h)
    change unaryShellRadialChart T b (d+e) q ∈ _
    rw [hqp,rightRawCoordinate_read]
    exact x.val.property
  · apply unaryShellChart_mem_total_of_outside_lower T b d e W
    have hr := (lt_of_not_ge h).le
    change W.lower ≤ ‖(rawRightClamp t p.val).2‖
    rw [rawRightClamp_of_ge t p.val hr]
    exact W.lower_lt.le.trans ((min_eq_right hr).ge.trans
      (rawInterpolateToRim_radius_between t p.val (lt_of_lt_of_le (by norm_num) hr)).1)

private theorem rightRawPointAt_in_right (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval)
    (x : unaryShellCoverRight T b d e W) :
    unaryShellRadialChart T b (d+e) (rightRawPointAt T b d e W t x) ∈
      physicalRadialOpenDisk T b (d+e) W.upper :=
  (unaryShellRadialChart_mem_openDisk_iff T b (d+e) _ _).mpr
    ((norm_rawRightClamp_le t _).trans_lt (rightRawCoordinate_lt T b d e W x))

/-- The actual right open set retracts radially onto its whole original
later closed shell. Its old shared torus remains pointwise fixed. -/
def unaryShellRightClamp (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(unitInterval × unaryShellCoverRight T b d e W,unaryShellCoverRight T b d e W) :=
  ⟨fun p => ⟨⟨unaryShellRadialChart T b (d+e) (rightRawPointAt T b d e W p.1 p.2),
      rightRawPointAt_in_total T b d e W p.1 p.2⟩,rightRawPointAt_in_right T b d e W p.1 p.2⟩,by
    have h := continuous_rawRightClamp.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp ((rightRawCoordinate T b d e W).continuous.comp continuous_snd)))
    exact (((unaryShellRadialChart T b (d+e)).continuous.comp (h.subtype_mk _)).subtype_mk _).subtype_mk _⟩

theorem unaryShellRightClamp_zero (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : unaryShellCoverRight T b d e W) :
    unaryShellRightClamp T b d e W (0,x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change unaryShellRadialChart T b (d+e) (rightRawPointAt T b d e W 0 x) = x.val.val
  rw [show rightRawPointAt T b d e W 0 x = rightRawCoordinate T b d e W x from
    Subtype.ext (rawRightClamp_zero _),rightRawCoordinate_read]

theorem unaryShellRightClamp_fixed (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval)
    (x : unaryShellCoverRight T b d e W) (hx : x.val.val ∈ signedClosedShell T b (d+e+1)) :
    unaryShellRightClamp T b d e W (t,x) = x := by
  have h : ‖(rightRawCoordinate T b d e W x).val.2‖ ≤ 2 := by
    apply (unaryShellRadialChart_child_iff T b (d+e) W.unary _).mp
    rw [rightRawCoordinate_read]
    exact hx.1
  apply Subtype.ext
  apply Subtype.ext
  change unaryShellRadialChart T b (d+e) (rightRawPointAt T b d e W t x) = x.val.val
  rw [show rightRawPointAt T b d e W t x = rightRawCoordinate T b d e W x from
    Subtype.ext (rawRightClamp_fixes_child t _ h),rightRawCoordinate_read]

theorem unaryShellRightClamp_terminal (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : unaryShellCoverRight T b d e W) :
    (unaryShellRightClamp T b d e W (1,x)).val.val ∈ signedClosedShell T b (d+e+1) := by
  let p := rightRawCoordinate T b d e W x
  let q := rightRawPointAt T b d e W 1 x
  refine ⟨(unaryShellRadialChart_child_iff T b (d+e) W.unary q).mpr ?_,
    (unaryShellRightClamp T b d e W (1,x)).val.property.2⟩
  by_cases h : ‖p.val.2‖ ≤ 2
  · exact (norm_rawRightClamp_le 1 p.val).trans h
  · have hr := (lt_of_not_ge h).le
    change ‖(rawRightClamp 1 p.val).2‖ ≤ 2
    rw [rawRightClamp_of_ge 1 p.val hr,rawInterpolateToRim_terminal _ (lt_of_lt_of_le (by norm_num) hr)]

end Poincare4D.ActualFrontier
