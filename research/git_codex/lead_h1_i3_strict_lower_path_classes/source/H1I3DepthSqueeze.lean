import H1I3CollarRelative

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3StrictLower
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology

def squeezeAmount (r : ℝ) : ℝ := min |r| (1/4)

theorem squeezeAmount_nonneg (r : ℝ) : 0 ≤ squeezeAmount r :=
  le_min (abs_nonneg _) (by norm_num)

theorem squeezeAmount_pos {r : ℝ} (hr : r ≠ 0) : 0 < squeezeAmount r :=
  lt_min (abs_pos.mpr hr) (by norm_num)

theorem squeezeCoeff_nonneg (r : ℝ) : 0 ≤ 1-2*squeezeAmount r := by
  have h : squeezeAmount r ≤ 1/4 := min_le_right _ _
  linarith

def squeezedDepth (r a : ℝ) : ℝ := (1-2*squeezeAmount r)*a+squeezeAmount r

theorem squeezedDepth_lower (r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    squeezeAmount r ≤ squeezedDepth r a := by
  dsimp [squeezedDepth]
  linarith [mul_nonneg (squeezeCoeff_nonneg r) ha]

theorem squeezedDepth_upper (r : ℝ) {a : ℝ} (ha : a ≤ 1) :
    squeezedDepth r a ≤ 1-squeezeAmount r := by
  dsimp [squeezedDepth]
  have h := mul_le_mul_of_nonneg_left ha (squeezeCoeff_nonneg r)
  rw [mul_one] at h
  linarith

@[simp] theorem squeezedDepth_zero (a : ℝ) : squeezedDepth 0 a = a := by
  norm_num [squeezedDepth,squeezeAmount]

def squeezeInterval (r : ℝ) (a : unitInterval) : unitInterval :=
  ⟨squeezedDepth r a, (squeezeAmount_nonneg r).trans (squeezedDepth_lower r a.property.1),
    (squeezedDepth_upper r a.property.2).trans (sub_le_self _ (squeezeAmount_nonneg r))⟩

theorem squeezeInterval_strict {r : ℝ} (hr : r ≠ 0) (a : unitInterval) :
    0 < (squeezeInterval r a : ℝ) ∧ (squeezeInterval r a : ℝ) < 1 :=
  ⟨(squeezeAmount_pos hr).trans_le (squeezedDepth_lower r a.property.1),
    (squeezedDepth_upper r a.property.2).trans_lt (sub_lt_self _ (squeezeAmount_pos hr))⟩

section Cylinder
variable {P : Type*} [TopologicalSpace P] {U : Set P}

/-- The literal capped-cylinder depth squeeze keeps the base coordinate. -/
def depthSqueeze (w : ℝ × CappedCylinder U) : CappedCylinder U :=
  ⟨(w.2.val.1,squeezeInterval w.1 w.2.val.2), by
    change (squeezeInterval w.1 w.2.val.2 : ℝ) < 1 ∨ w.2.val.1 ∈ U
    by_cases h : w.1 = 0
    · change squeezedDepth w.1 w.2.val.2 < 1 ∨ w.2.val.1 ∈ U
      rw [h,squeezedDepth_zero]
      exact w.2.property
    · exact Or.inl (squeezeInterval_strict h w.2.val.2).2⟩

theorem depthSqueeze_read (r : ℝ) (w : CappedCylinder U) :
    (depthSqueeze (r,w)).val.1 = w.val.1 ∧
    ((depthSqueeze (r,w)).val.2 : ℝ) = squeezedDepth r w.val.2 :=
  ⟨rfl,rfl⟩

@[simp] theorem depthSqueeze_zero (w : CappedCylinder U) : depthSqueeze (0,w) = w := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    exact squeezedDepth_zero _

theorem depthSqueeze_depth {r : ℝ} (hr : r ≠ 0) (w : CappedCylinder U) :
    0 < ((depthSqueeze (r,w)).val.2 : ℝ) ∧ ((depthSqueeze (r,w)).val.2 : ℝ) < 1 :=
  squeezeInterval_strict hr w.val.2

theorem depthSqueeze_continuous : Continuous (depthSqueeze : ℝ × CappedCylinder U → _) := by
  have hw : Continuous (fun w : ℝ × CappedCylinder U => w.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ha : Continuous (fun w : ℝ × CappedCylinder U => (w.2.val.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp hw)
  have hd : Continuous (fun w : ℝ × CappedCylinder U => squeezeAmount w.1) :=
    (continuous_abs.comp continuous_fst).min continuous_const
  have hnew : Continuous (fun w : ℝ × CappedCylinder U => squeezedDepth w.1 w.2.val.2) :=
    ((continuous_const.sub (continuous_const.mul hd)).mul ha).add hd
  have hdepth : Continuous (fun w : ℝ × CappedCylinder U => squeezeInterval w.1 w.2.val.2) :=
    hnew.subtype_mk _
  exact ((continuous_fst.comp hw).prodMk hdepth).subtype_mk _

end Cylinder

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem interiorStratum_of_depth {w : W U} (h0 : 0 < (w.val.2 : ℝ)) (h1 : (w.val.2 : ℝ) < 1) :
    w ∈ interiorStratum U := by
  change w ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P))
  rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · exact (lt_irrefl (0:ℝ)) h0
  · exact (lt_irrefl (1:ℝ)) h1

theorem interiorStratum_disjoint_side (s : Side) :
    Disjoint (interiorStratum U) (sideSet U s) := by
  apply Set.disjoint_left.mpr
  intro w hw hs
  change w ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P)) at hw
  cases s with
  | bottom => exact hw (Or.inl hs)
  | top => exact hw (Or.inr hs)

theorem depthSqueeze_interior {r : ℝ} (hr : r ≠ 0) (w : W U) :
    depthSqueeze (r,w) ∈ interiorStratum U :=
  interiorStratum_of_depth (depthSqueeze_depth hr w).1 (depthSqueeze_depth hr w).2

end Poincare4D.H1.Handle.I3StrictLower
