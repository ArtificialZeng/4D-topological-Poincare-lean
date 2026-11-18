import ActualWhiteheadAnnularMarkedCrossings

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter Real

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead

def originalStraightRoom : Set ℝ := Ioo (15/128) (1/8)

def originalHookRoom : Set ℝ := Ioo (-(π/2)) (π/2)

def originalStraightPhaseRoom (u : ℝ) : Set Real.Angle :=
  (fun r => (annularStraightPhase u r : Real.Angle)) '' originalStraightRoom

def originalHookPhaseRoom : Set Real.Angle :=
  (fun w => (annularHookPhase w : Real.Angle)) '' originalHookRoom

private theorem isOpenMap_affine (a c : ℝ) (ha : a ≠ 0) :
    IsOpenMap (fun x : ℝ => a*x+c) := by
  intro s hs
  have he : (fun x : ℝ => a*x+c) '' s = (fun y : ℝ => (y-c)/a) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (a*x+c-c)/a ∈ s
      rw [show (a*x+c-c)/a = x by field_simp; ring]
      exact hx
    · intro hy
      exact ⟨(y-c)/a,hy,by field_simp; ring⟩
  rw [he]
  exact hs.preimage ((continuous_id.sub continuous_const).div_const a)

theorem isOpenMap_angleRead : IsOpenMap (fun r : ℝ => (r : Real.Angle)) :=
  QuotientAddGroup.isOpenMap_coe

theorem originalStraightPhaseRoom_open (u : ℝ) : IsOpen (originalStraightPhaseRoom u) := by
  have h : IsOpenMap (annularStraightPhase u) := by
    by_cases hu : u = 1
    · have he : annularStraightPhase u = fun r => (1/4:ℝ)*r+(3*π-3/4)/4 := by
        funext r
        simp only [annularStraightPhase,ite_eq_left hu]
        ring
      rw [he]
      exact isOpenMap_affine _ _ (by norm_num)
    · have he : annularStraightPhase u = fun r => (-(1/4):ℝ)*r+(9*π-3/4)/4 := by
        funext r
        simp only [annularStraightPhase,ite_eq_right hu]
        ring
      rw [he]
      exact isOpenMap_affine _ _ (by norm_num)
  exact (isOpenMap_angleRead.comp h) _ isOpen_Ioo

theorem originalHookPhaseRoom_open : IsOpen originalHookPhaseRoom := by
  have he : annularHookPhase = fun w => (-(1/κH):ℝ)*w+cA := by
    funext w
    unfold annularHookPhase
    ring
  have h : IsOpenMap annularHookPhase := by
    rw [he]
    exact isOpenMap_affine _ _ (by simp [κH_pos.ne'])
  exact (isOpenMap_angleRead.comp h) _ isOpen_Ioo

/-- The open base region has no other actual source phases. -/
def originalCleanCrossingBase (b : Bool) (u : ℝ) : Set (Real.Angle × ℝ) :=
  (annularProjectedCore b '' (originalStraightPhaseRoom u ∪ originalHookPhaseRoom)ᶜ)ᶜ

theorem originalCleanCrossingBase_open (b : Bool) (u : ℝ) :
    IsOpen (originalCleanCrossingBase b u) := by
  have hc : IsCompact (originalStraightPhaseRoom u ∪ originalHookPhaseRoom)ᶜ :=
    ((originalStraightPhaseRoom_open u).union originalHookPhaseRoom_open).isClosed_compl.isCompact
  have hp : Continuous (annularProjectedCore b) :=
    (continuous_annularSignedProjection b).comp (continuous_annularSignedCore b)
  exact ((hc.image hp).isClosed).isOpen_compl

theorem annularCrossPoint_mem_cleanBase (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    annularCrossPoint u ∈ originalCleanCrossingBase b u := by
  rintro ⟨s,hs,hcross⟩
  rcases (original_annular_core_exact_cross_fiber b hu s).mp hcross with rfl | rfl
  · exact hs (Or.inl ⟨_,annularCrossPhase_mem_open,rfl⟩)
  · exact hs (Or.inr ⟨_,(annular_cross_hook_argument hu).1,rfl⟩)

theorem source_phase_of_cleanCrossingBase {b : Bool} {u : ℝ} {s : Real.Angle}
    (hs : annularProjectedCore b s ∈ originalCleanCrossingBase b u) :
    (∃ r ∈ originalStraightRoom, s = (annularStraightPhase u r : Real.Angle)) ∨
    (∃ w ∈ originalHookRoom, s = (annularHookPhase w : Real.Angle)) := by
  have h : s ∈ originalStraightPhaseRoom u ∪ originalHookPhaseRoom := by
    by_contra hn
    exact hs ⟨s,hn,rfl⟩
  rcases h with ⟨r,hr,he⟩ | ⟨w,hw,he⟩
  · exact Or.inl ⟨r,hr,he.symm⟩
  · exact Or.inr ⟨w,hw,he.symm⟩

def originalStraightDepth (b : Bool) (u : ℝ) : ℝ := (if b then -u else u)/4

theorem originalStraightDepth_ne_zero (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    originalStraightDepth b u ≠ 0 := by
  rcases hu with rfl | rfl <;> cases b <;> norm_num [originalStraightDepth]

theorem originalStraightDepth_abs (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    |originalStraightDepth b u| = 1/4 := by
  rcases hu with rfl | rfl <;> cases b <;> norm_num [originalStraightDepth]

theorem original_straight_depth_all (b : Bool) {u r : ℝ} (hu : u = 1 ∨ u = -1)
    (hr : r ∈ originalStraightRoom) :
    (annularSignedCore b (annularStraightPhase u r : Real.Angle)).2.im =
      originalStraightDepth b u := by
  have hW : WI r = liq := WI_of_le (by linarith [hr.2])
  rw [original_annular_straight_source b hu hr]
  cases b <;> simp [annularSignedEdge,annularMirror,spanMap,hW,Complex.conj_im,
    liq_im_eq,originalStraightDepth,div_eq_mul_inv]

theorem original_hook_depth_all (b : Bool) {w : ℝ} (hw : w ∈ originalHookRoom) :
    (annularSignedCore b (annularHookPhase w : Real.Angle)).2.im = 0 := by
  have hW : WI (spanB+spanCap (Real.sin w)) = lq := WI_of_ge (by
    unfold spanB
    linarith [spanCap_nonneg (Real.sin w),pi_gt'])
  rw [original_annular_hook_source b hw]
  cases b <;> simp [annularSignedEdge,annularMirror,spanMap,hW,Complex.conj_im,
    lq_im_eq]

/-- With the unchanged source phase, the entire straight branch has its
signed physical depth, and the entire hook branch has depth zero. -/
theorem original_physical_branches_separated (b : Bool) {u r w : ℝ}
    (hu : u = 1 ∨ u = -1) (hr : r ∈ originalStraightRoom) (hw : w ∈ originalHookRoom) :
    |(annularSignedCore b (annularStraightPhase u r : Real.Angle)).2.im -
      (annularSignedCore b (annularHookPhase w : Real.Angle)).2.im| = 1/4 := by
  rw [original_straight_depth_all b hu hr,original_hook_depth_all b hw,sub_zero]
  exact originalStraightDepth_abs b hu

end Poincare4D.ActualDesignDatum
