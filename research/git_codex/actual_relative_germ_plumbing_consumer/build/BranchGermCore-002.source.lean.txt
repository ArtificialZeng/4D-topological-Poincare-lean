import AmbientRelativeGerm

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermPlumbing
open ManifoldRelativeImmersion ActualFinitePlumbingRooms

theorem branchCore_subset_room {ε δ ρ:ℝ} (hδ:ε<δ) (hρ:ε<ρ) :
    branchCore ε ⊆ branchRoom δ ρ := by
  intro p hp
  exact ⟨hp.1.trans_lt hδ,hp.2.trans_lt hρ⟩

/-- An arbitrary sufficiently small original source room can be selected. The
nonlinear branch map and all its original parameters are retained. -/
theorem branch_germ_extension
    (C : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞)
    (center:ℂ) (S:Set ℂ) {δ ρ:ℝ} (hδ:0<δ) (hρ:0<ρ)
    (hdom:branchRoom δ ρ⊆C.source)
    (haxis:∀ a∈ball (0:ℂ) δ,C (a,0)=(a,0))
    (hdf:fderiv ℝ C (0,0)=ContinuousLinearMap.id ℝ Ambient)
    (hsource:sourceClosedBall center δ⊆interior S) :
    Nonempty (BranchGermExtension C center S δ ρ) := by
  have hU : IsOpen (branchRoom δ ρ) := isOpen_ball.prod isOpen_ball
  have h0U : (0:Ambient)∈branchRoom δ ρ := ⟨mem_ball_self hδ,mem_ball_self hρ⟩
  have hf : ContDiffOn ℝ ∞ C (branchRoom δ ρ) := by
    intro p hp
    exact (C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds (hdom hp))).contDiffAt.contDiffWithinAt
  have hf0 : C (0:Ambient)=0 := haxis 0 (mem_ball_self hδ)
  have hfix : ∀ p∈branchRoom δ ρ,p∈zeroAxis→C p=p := by
    intro p hp hz
    have he : p=(p.1,0) := Prod.ext rfl hz
    rw [he]
    exact haxis p.1 hp.1
  obtain ⟨D,hs,hsi,hinit,hg,ha,Q,hQ,hQU,ho⟩ :=
    ambient_relative_germ hU h0U hf hf0 hdf hfix
  obtain ⟨a,ha0,hag⟩ := Metric.mem_nhds_iff.mp hg
  let ε := min (a/2) (min (δ/2) (ρ/2))
  have hε : 0<ε := lt_min (half_pos ha0) (lt_min (half_pos hδ) (half_pos hρ))
  have hεa : ε<a := (min_le_left _ _).trans_lt (half_lt_self ha0)
  have hεδ : ε<δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hερ : ε<ρ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have hm : ∀ p∈branchCore ε,D 1 p=C p := by
    intro p hp
    apply hag
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt_iff.mpr ⟨hp.1.trans_lt hεa,hp.2.trans_lt hεa⟩
  have hpres (t:ℝ) : MapsTo (D t) (branchRoom δ ρ) (branchRoom δ ρ) ∧
      MapsTo (D t).symm (branchRoom δ ρ) (branchRoom δ ρ) := by
    constructor
    · intro p hp
      by_contra hn
      have he := (ho t (D t p) (fun hq=>hn (hQU hq))).2
      have hx : p=D t p := by simpa only [Diffeomorph.symm_apply_apply] using he
      exact hn (hx ▸ hp)
    · intro p hp
      by_contra hn
      have he := (ho t ((D t).symm p) (fun hq=>hn (hQU hq))).1
      have hx : p=(D t).symm p := by simpa only [Diffeomorph.apply_symm_apply] using he
      exact hn (hx ▸ hp)
  have hfront : ∀ t z,z∈frontier S→∀ w:ℂ,
      D t (z-center,w)=(z-center,w) ∧ (D t).symm (z-center,w)=(z-center,w) := by
    intro t z hz w
    apply ho
    intro hq
    have hb := (hQU hq).1
    have hi : z∈interior S := hsource ⟨z-center,ball_subset_closedBall hb,by simp⟩
    exact Set.disjoint_left.mp disjoint_interior_frontier hi hz
  refine ⟨{
    epsilon := ε
    epsilon_pos := hε
    epsilon_delta := hεδ
    epsilon_rho := hερ
    D := D
    smooth := hs
    smooth_inv := hsi
    initial := hinit
    matching := hm
    inverse_matching := ?_
    axis := ha
    Q := Q
    compact_Q := hQ
    support_sub := hQU
    outside := ho
    preserves := hpres
    frontier_fixed := hfront }⟩
  intro p hp
  rw [← hm p hp]
  exact (D 1).symm_apply_apply p

end Poincare4D.ActualRelativeGermPlumbing
