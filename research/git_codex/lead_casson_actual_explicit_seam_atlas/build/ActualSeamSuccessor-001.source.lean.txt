import ActualExplicitSeamAtlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualExplicitSeam
open Set
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open PlacementContractR3 (Stage blockIn stageMap rootMark RootTorus)
open SmoothStageLead
open SSLeafCrossing SSRimCharts

variable {T : LevelTree} {n m : ℕ}

/-- The same original child address, read in a larger stage. -/
def liftIndex (h : n ≤ m) (s : SeamIndex T n) : SeamIndex T m :=
  ⟨s.d, lt_of_lt_of_le s.hd h, s.w⟩

theorem stageMap_blockIn (h : n ≤ m) (d : ℕ) (hd : d ≤ n) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    stageMap T h (blockIn T n d hd v p) = blockIn T m d (hd.trans h) v p :=
  rfl

theorem stageMap_rootMark (h : n ≤ m) (a : RootTorus T) :
    stageMap T h (rootMark T n a) = rootMark T m a :=
  rfl

theorem stageMap_childMark (h : n ≤ m) (s : SeamIndex T n)
    (a : FiniteKinkPorts.OuterTorus s.count) :
    stageMap T h (s.childMark a) = (liftIndex h s).childMark a :=
  rfl

theorem stageMap_parentMark (h : n ≤ m) (s : SeamIndex T n)
    (a : FiniteKinkPorts.OuterTorus s.count) :
    stageMap T h (s.parentMark a) = (liftIndex h s).parentMark a :=
  rfl

theorem stageMap_closedSeam (h : n ≤ m) (s : SeamIndex T n) :
    stageMap T h '' closedSeam T n s = closedSeam T m (liftIndex h s) := by
  rw [closedSeam, closedSeam, ← range_comp]
  exact congrArg range (funext (stageMap_childMark h s))

theorem liftIndex_delta (h : n ≤ m) (s : SeamIndex T n) :
    (liftIndex h s).delta = s.delta :=
  rfl

theorem collar_width_lift (h : n ≤ m) (s : SeamIndex T n) :
    (collar (liftIndex h s)).ε = (collar s).ε :=
  rfl

theorem collar_model_lift (h : n ≤ m) (s : SeamIndex T n) :
    seamModel (liftIndex h s).delta (collar (liftIndex h s)).ε = seamModel s.delta (collar s).ε :=
  rfl

/-- The two glued formulas keep their actual parent and child coordinates. -/
theorem stageMap_Γ (h : n ≤ m) (s : SeamIndex T n) (q : Ambient) :
    stageMap T h ((collar s).Γ q) = (collar (liftIndex h s)).Γ q := by
  change stageMap T h (SBA5.R2.glued s (halves s) q) =
    SBA5.R2.glued (liftIndex h s) (halves (liftIndex h s)) q
  by_cases hi : q.1.im ≤ 0
  · simp only [SBA5.R2.glued, ite_eq_left hi]
    exact stageMap_blockIn h _ _ _ _
  · simp only [SBA5.R2.glued, ite_eq_right hi]
    exact stageMap_blockIn h _ _ _ _

theorem crossingSrc_lift (h : n ≤ m) (s : SeamIndex T n) (τ : ℝ) :
    crossingSrc (collar (liftIndex h s)) τ = crossingSrc (collar s) τ :=
  rfl

theorem rimSrc_lift (h : n ≤ m) (s : SeamIndex T n) (τ θ : ℝ) :
    rimSrc (collar (liftIndex h s)) τ θ = rimSrc (collar s) τ θ :=
  rfl

theorem rimTarget_lift (h : n ≤ m) (s : SeamIndex T n) (τ θ : ℝ) :
    rimTarget (collar (liftIndex h s)) τ θ = rimTarget (collar s) τ θ :=
  rfl

theorem crossing_target_lift (h : n ≤ m) (s : SeamIndex T n) (τ : ℝ) :
    (crossingPatch (collar (liftIndex h s)) τ).half.target =
    (crossingPatch (collar s) τ).half.target := by
  ext y
  constructor
  · intro hy
    obtain ⟨q, rfl⟩ := (crossingPatch (collar (liftIndex h s)) τ).half_target_mem hy
    let p : (crossingPatch (collar s) τ).src := ⟨q.val, q.property⟩
    rw [← (crossingPatch (collar s) τ).half_apply p]
    apply (crossingPatch (collar s) τ).half.map_source
    rw [AmbientPatch.half_source]
    exact mem_range_self p
  · intro hy
    obtain ⟨q, rfl⟩ := (crossingPatch (collar s) τ).half_target_mem hy
    let p : (crossingPatch (collar (liftIndex h s)) τ).src := ⟨q.val, q.property⟩
    rw [← (crossingPatch (collar (liftIndex h s)) τ).half_apply p]
    apply (crossingPatch (collar (liftIndex h s)) τ).half.map_source
    rw [AmbientPatch.half_source]
    exact mem_range_self p

theorem crossing_inverse_lift (h : n ≤ m) (s : SeamIndex T n) (τ : ℝ) {y : H4}
    (hy : y ∈ (crossingPatch (collar s) τ).half.target) :
    stageMap T h ((crossingPatch (collar s) τ).half.symm y) =
      (crossingPatch (collar (liftIndex h s)) τ).half.symm y := by
  obtain ⟨p, rfl⟩ := (crossingPatch (collar s) τ).half_target_mem hy
  let q : (crossingPatch (collar (liftIndex h s)) τ).src := ⟨p.val, p.property⟩
  rw [(crossingPatch (collar s) τ).half_symm_apply p,
    (crossingPatch (collar (liftIndex h s)) τ).half_symm_apply q]
  exact stageMap_Γ h s p

theorem rim_inverse_lift (h : n ≤ m) (s : SeamIndex T n) (τ θ : ℝ) {y : H4}
    (hy : y ∈ (rimChart (collar s) τ θ).target) :
    stageMap T h ((rimChart (collar s) τ θ).symm y) =
      (rimChart (collar (liftIndex h s)) τ θ).symm y := by
  rw [rimChart_target] at hy
  rw [rimChart_symm_apply (collar s) τ θ y hy,
    rimChart_symm_apply (collar (liftIndex h s)) τ θ y (by rwa [rimTarget_lift])]
  exact stageMap_Γ h s (inverseModel s.delta y)

end Poincare4D.ActualExplicitSeam
