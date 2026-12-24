import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Engulfing.Newman.Induction.NewmanProblem
import Submission.P4D.DifferentialGeometry.Topology.Manifold.GeneralPosition.PuncturedCellConnectivity

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Contractible-ambient enclosing core. The actual radius/half-disk construction
below is reused from CellEngulfing.exists_enclosing_core_with_connectivity.
The changed ambient step uses the existing contractible punctured-cell theorem;
no connectivity certificate or desired ambient homeomorphism is assumed. -/
noncomputable section
set_option autoImplicit false
namespace ContractibleEnclosingCore
open Set Metric DifferentialGeometry.Topology DifferentialGeometry.Topology.Engulfing
open _root_.Geometry _root_.Topology
open scoped ContinuousMap

/-- Actual complement nullhomotopy transported through the literal univ difference. -/
theorem contractible_half_disk_complement {M : Type*} [TopologicalSpace M]
    [T2Space M] [ContractibleSpace M] {n k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : Disk n → M} (he : isChartDisk e) (hkn : k+2 ≤ n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1,
      ((e '' halfDisk n)ᶜ : Set M))) : f.Nullhomotopic := by
  let u : (univ : Set M) ≃ₜ M :=
    { toEquiv :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, mem_univ x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let : ContractibleSpace (univ : Set M) := u.contractibleSpace
  let a : ((e '' halfDisk n)ᶜ : Set M) ≃ₜ (univ \ e '' halfDisk n : Set M) :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1, mem_univ x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let af : C(((e '' halfDisk n)ᶜ : Set M), (univ \ e '' halfDisk n : Set M)) :=
    ⟨a, a.continuous⟩
  let ai : C((univ \ e '' halfDisk n : Set M), ((e '' halfDisk n)ᶜ : Set M)) :=
    ⟨a.symm, a.symm.continuous⟩
  have hnull := (he.nullhomotopic_sdiff_halfDisk_of_contractible hkn
    (B := univ) (subset_univ _) (af.comp f)).comp_right ai
  have heq : ai.comp (af.comp f) = f := by ext x; rfl
  rwa [heq] at hnull

variable {M : Type*} [MetricSpace M] {n p : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

theorem exists_contractible_enclosing_core_with_connectivity (hpn : p + 3 ≤ n)
    [ContractibleSpace M]
    {j : EuclideanSpace ℝ (Fin n) → M} (hj : IsOpenEmbedding j)
    {B : Set M} (hB : IsCompact B) (hBU : B ⊆ range j) :
    ∃ C : Set M, IsCompact C ∧ B ⊆ C ∧ C ⊆ range j ∧
      NewmanConnectivity (Cᶜ : Set M) (Subtype.val ⁻¹' range j) p := by
  let oldCharts : ChartedSpace (EuclideanSpace ℝ (Fin n)) M := inferInstance
  let allCharts : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := univ
      chartAt := oldCharts.chartAt
      mem_chart_source := oldCharts.mem_chart_source
      chart_mem_atlas := fun _ => mem_univ _ }
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) M := allCharts
  have hpre : IsCompact (j ⁻¹' B) := hj.isEmbedding.isInducing.isCompact_preimage' hB hBU
  obtain ⟨R, hR, hnorm⟩ := hpre.isBounded.exists_pos_norm_le
  let r : ℝ := 2 * R
  have hr : 0 < r := by dsimp [r]; positivity
  let e : Disk n → M := fun x => j (r • x.1)
  have he : isChartDisk e := by
    refine ⟨(hj.toOpenPartialHomeomorph j).symm, 0, r, mem_univ _, hr, ?_, ?_⟩
    · change closedBall 0 r ⊆ (hj.toOpenPartialHomeomorph j).source
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact subset_univ _
    · intro x
      change j (r • x.1) = (hj.toOpenPartialHomeomorph j) (0 + r • x.1)
      simp only [zero_add, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  have heU : range e ⊆ range j := by
    rintro y ⟨x, rfl⟩
    exact ⟨r • x.1, rfl⟩
  let C := e '' halfDisk n
  have hBC : B ⊆ C := by
    intro y hy
    obtain ⟨x, rfl⟩ := hBU hy
    have hxnorm := hnorm x hy
    have hh : ‖r⁻¹ • x‖ ≤ (1 / 2 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      apply (inv_mul_le_iff₀ hr).mpr
      dsimp [r]
      linarith
    have hxD : r⁻¹ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      mem_closedBall_zero_iff.mpr (hh.trans (by norm_num))
    refine ⟨⟨r⁻¹ • x, hxD⟩, hh, ?_⟩
    change j (r • r⁻¹ • x) = j x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hCU : C ⊆ range j := (image_subset_range e _).trans heU
  have hCcompact : IsCompact C := he.isCompact_image_halfDisk
  have hnonempty : (Subtype.val ⁻¹' range j : Set (Cᶜ : Set M)).Nonempty := by
    let i : Fin n := ⟨0, by omega⟩
    let v : Disk n := ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩
    have hvnorm : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp [v]
    have hvC : e v ∉ C := by
      intro hv
      obtain ⟨w, hw, hew⟩ := hv
      have hwv : w = v := he.injective hew
      subst w
      change ‖(v : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 2 at hw
      rw [hvnorm] at hw
      norm_num at hw
    exact ⟨⟨e v, hvC⟩, heU (mem_range_self v)⟩
  let : ContractibleSpace (range j) := hj.isEmbedding.toHomeomorph.symm.contractibleSpace
  let a : (Subtype.val ⁻¹' range j : Set (Cᶜ : Set M)) ≃ₜ (range j \ C : Set M) :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨C, hCcompact, hBC, hCU, hnonempty, ?_, ?_⟩
  · intro k hk f
    exact contractible_half_disk_complement he (by omega) f
  · intro k hk f
    let af : C((Subtype.val ⁻¹' range j : Set (Cᶜ : Set M)), (range j \ C : Set M)) :=
      ⟨a, a.continuous⟩
    let ai : C((range j \ C : Set M), (Subtype.val ⁻¹' range j : Set (Cᶜ : Set M))) :=
      ⟨a.symm, a.symm.continuous⟩
    have hnull := (he.nullhomotopic_sdiff_halfDisk_of_contractible (by omega) heU
      (af.comp f)).comp_right ai
    have heq : ai.comp (af.comp f) = f := by
      ext x
      rfl
    rwa [heq] at hnull

/-- A concrete n=4, p=1 fixture with a nonempty protected unit ball. -/
theorem actual_e4_unit_ball_core :
    ∃ C : Set (EuclideanSpace ℝ (Fin 4)), IsCompact C ∧
      closedBall 0 1 ⊆ C ∧
      NewmanConnectivity (Cᶜ : Set (EuclideanSpace ℝ (Fin 4))) univ 1 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∈ C ∧ Cᶜ.Nonempty := by
  obtain ⟨C,hC,hBC,hCU,hconn⟩ :=
    exists_contractible_enclosing_core_with_connectivity (n := 4) (p := 1)
      (M := EuclideanSpace ℝ (Fin 4)) (by omega)
      (j := id) IsOpenEmbedding.id (isCompact_closedBall 0 1)
      (by intro x hx; exact ⟨x,rfl⟩)
  have hconn' : NewmanConnectivity (Cᶜ : Set (EuclideanSpace ℝ (Fin 4))) univ 1 := by
    simpa only [range_id, preimage_univ] using hconn
  obtain ⟨x,hx⟩ := hconn'.nonempty
  exact ⟨C,hC,hBC,hconn',hBC (by simp),⟨x.1,x.2⟩⟩

end ContractibleEnclosingCore
