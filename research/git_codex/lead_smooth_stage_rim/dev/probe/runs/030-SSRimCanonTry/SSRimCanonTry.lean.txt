import SSRimBase
import JunctionChart
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.SSRimBase
open SmoothStageLead SSRimCharts SSRimCompat
open SSLeafCrossing
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap modelChart_val)
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

theorem child_radius_bound (C : SeamCollar B s) {q : Ambient} (hq : q ∈ seamModel s.delta C.ε) :
    q.1.im < FiniteKinkPorts.outerRadius s.count := by
  have hg : s.delta < BoundaryPeriodicLocal.gap :=
    (ExplicitFiniteGeneratorTubes.radius_lt_width (T.sign s.d s.parent) s.port).trans
      BoundaryPeriodicFamily.width_lt_local
  have hd : s.delta < 1 := by
    norm_num [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius] at hg
    linarith
  have hR : 1 ≤ FiniteKinkPorts.outerRadius s.count := by
    dsimp [FiniteKinkPorts.outerRadius]
    have hn := Nat.cast_nonneg (α := ℝ) s.count
    linarith
  exact lt_of_lt_of_le (lt_trans ((le_abs_self q.1.im).trans_lt hq.1) (C.ε_lt.trans hd)) hR

theorem crossing_phase_bound (C : SeamCollar B s) {τ : ℝ} {q : Ambient}
    (hq : q ∈ crossingSrc C τ) : |2 * Real.pi * q.1.re - 2 * Real.pi * τ| < Real.pi / 2 := by
  rw [show 2 * Real.pi * q.1.re - 2 * Real.pi * τ = 2 * Real.pi * (q.1.re - τ) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hh := mul_lt_mul_of_pos_left hq.2.2 (by positivity : 0 < 2 * Real.pi)
  linarith

theorem crossing_canon_coord (C : SeamCollar B s) {τ : ℝ} {q : Ambient}
    (hq : q ∈ crossingSrc C τ)
    (p : ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label s.count)))
    (he : C.Γ q = stageBlockMap T m (s.d + 1) s.hd s.w none p) :
    (p : Ambient) = SmoothStageLead.childCoord s.count s.twist s.delta q := by
  have hM := (crossingSrc_model C τ hq).1
  have hi : 0 < q.1.im := by
    by_contra hn
    obtain ⟨z, hz⟩ := C.parent q hM (not_lt.mp hn)
    have hh := nodeBlock_eq_of_interior T
      (ThreeStageSmoothAtlas.blockMap (T.sign (s.d + 1) s.w) none p).property
      (congrArg Subtype.val (he.symm.trans hz.symm))
    have hd := congrArg (fun z => z.1.1) hh
    dsimp at hd
    omega
  obtain ⟨h, hΓ⟩ := C.child_interior q hM hi hq.2.1
  have hp := (isOpenEmbedding_stageBlockMap T m (s.d + 1) s.hd s.w none).injective (he.symm.trans hΓ)
  exact congrArg Subtype.val hp

theorem crossing_canon_compat (C : SeamCollar B s) (τ : ℝ) :
    Compat (crossingPatch C τ).half (canonChart T m (s.d + 1) s.hd s.w none) := by
  let F : E4 → E4 := fun y => expMap (ambientEquiv
    (SmoothStageLead.childCoord s.count s.twist s.delta (ambientEquiv.symm (logMap y))))
  let G : E4 → E4 := fun y => expMap (ambientEquiv
    (ThreeStageSmoothAtlas.childInvJ s.count s.twist s.delta (2 * Real.pi * τ)
      (ambientEquiv.symm (logMap y))))
  have hδ : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  apply compat_of_extensions_at (crossingPatch C τ).half (canonChart T m (s.d + 1) s.hd s.w none) F G
  · intro x _ _
    have hl : ContDiffAt ℝ ∞ logMap ((crossingPatch C τ).half x).val :=
      contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
        ((crossingPatch C τ).half_pos _))
    exact contDiff_expMap.contDiffAt.comp _ (ambientEquiv.contDiff.contDiffAt.comp _
      ((ThreeStageSmoothAtlas.contDiff_childCoord s.count s.twist s.delta).contDiffAt.comp _
        (ambientEquiv.symm.contDiff.contDiffAt.comp _ hl)))
  · intro x hx hy
    rw [canonChart_source] at hx
    rw [crossing_source] at hy
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq, hqp⟩ := hy
    have he := crossing_canon_coord C hq p hqp
    have hdom : (p : Ambient) ∈ ThreeStageSmoothAtlas.childDomJ (2 * Real.pi * τ) := by
      rw [he]
      exact ThreeStageSmoothAtlas.childCoord_mem_domJ s.count s.twist s.delta
        (crossing_phase_bound C hq) (child_radius_bound C (crossingSrc_model C τ hq).1)
    have hv : (canonChart T m (s.d + 1) s.hd s.w none (stageBlockMap T m (s.d + 1) s.hd s.w none p)).val =
        expMap (ambientEquiv (p : Ambient)) := by rw [canonChart_apply, modelChart_val]
    rw [hv]
    have hi := (ThreeStageSmoothAtlas.contDiffOn_childInvJ s.count s.twist s.delta (2 * Real.pi * τ)).contDiffAt
      ((ThreeStageSmoothAtlas.isOpen_childDomJ _).mem_nhds hdom)
    have hl : ContDiffAt ℝ ∞ logMap (expMap (ambientEquiv (p : Ambient))) :=
      contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (by change 0 < expMap (ambientEquiv (p : Ambient)) 0; rw [ThreeStageSmoothAtlas.expMap_zero]; positivity))
    have hf : ContDiffAt ℝ ∞ (ThreeStageSmoothAtlas.childInvJ s.count s.twist s.delta (2 * Real.pi * τ))
        (ambientEquiv.symm (logMap (expMap (ambientEquiv (p : Ambient))))) := by
      rw [AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply]
      exact hi
    exact contDiff_expMap.contDiffAt.comp _ (ambientEquiv.contDiff.contDiffAt.comp _
      (hf.comp _ (f := fun y : E4 => ambientEquiv.symm (logMap y))
        (ambientEquiv.symm.contDiff.contDiffAt.comp _ hl)))
  · intro x hx hy
    rw [crossing_source] at hx
    rw [canonChart_source] at hy
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨p, hpq⟩ := hy
    have he := crossing_canon_coord C hq p hpq.symm
    have hv : (canonChart T m (s.d + 1) s.hd s.w none (C.Γ q)).val = expMap (ambientEquiv (p : Ambient)) := by
      rw [← hpq, canonChart_apply, modelChart_val]
    change (canonChart T m (s.d + 1) s.hd s.w none (C.Γ q)).val = expMap (ambientEquiv
      (SmoothStageLead.childCoord s.count s.twist s.delta (ambientEquiv.symm (logMap ((crossingPatch C τ).half (C.Γ q)).val))))
    rw [hv, crossing_apply_val C τ hq, AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply, he]
  · intro x hx hy
    rw [canonChart_source] at hx
    rw [crossing_source] at hy
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq, hqp⟩ := hy
    have he := crossing_canon_coord C hq p hqp
    have hv : (canonChart T m (s.d + 1) s.hd s.w none (stageBlockMap T m (s.d + 1) s.hd s.w none p)).val =
        expMap (ambientEquiv (p : Ambient)) := by rw [canonChart_apply, modelChart_val]
    have hwin : |2 * Real.pi * q.1.re - 2 * Real.pi * τ| < Real.pi :=
      (crossing_phase_bound C hq).trans (by linarith [Real.pi_pos])
    have hInv : ThreeStageSmoothAtlas.childInvJ s.count s.twist s.delta (2 * Real.pi * τ)
        (SmoothStageLead.childCoord s.count s.twist s.delta q) = q :=
      ThreeStageSmoothAtlas.childInvJ_childCoord s.count s.twist hδ hwin
        (child_radius_bound C (crossingSrc_model C τ hq).1)
    dsimp only [G]
    rw [hv, AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply, he, hInv,
      ← hqp, crossing_apply_val C τ hq]

end Poincare4D.SSRimBase
