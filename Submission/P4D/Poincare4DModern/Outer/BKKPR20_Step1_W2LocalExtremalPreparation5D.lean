import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2IncidenceReordering5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabCoreAttachment5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact local preparations for extremal cancellation: isolation from
all other critical values in a finite radial window, and exact gradient
germs in prescribed Morse neighborhoods avoiding the radial walls. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

open private not_isCriticalPt_of_mem_morse_chart_ne from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabCoreAttachment5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Every critical point lies in an open primary slab. -/
theorem w2_critical_mem_primary_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {p : CappedInterior U} (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) :
    ∃ m : ℕ, p ∈ slabO1 S.r_sm S.slabCut m := by
  exact exists_slabO1_of_no_wall S.slabCut_step (fun k => (S.δ_wall_bounds k).1)
    (S.crit_no_wall p hp)

/-- In a finite radial region all other critical points of one index have
heights strictly below some point in their open index band, and strictly
above another point. -/
theorem w2_exists_extremal_height_gaps
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (p : CappedInterior U)
    (k : Fin 6) (N : ℕ) :
    ∃ l u : ℝ, (k.1 : ℝ) - 1/4 < l ∧ l < u ∧ u < (k.1 : ℝ) + 1/4 ∧
      ∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
        S.critIdx x = k → x ≠ p → S.r_sm x.1 ≤ S.slabCut N →
        l < S.F_self x.1 ∧ S.F_self x.1 < u := by
  classical
  let A : Set (CappedInterior U) := {x | IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧
    S.r_sm x.1 ≤ S.slabCut N ∧ S.critIdx x = k ∧ x ≠ p}
  have hAfin : A.Finite := (S.crit_in_sublevel_finite N).subset fun x hx => ⟨hx.1,hx.2.1⟩
  let E : Finset (CappedInterior U) := hAfin.toFinset
  by_cases hE : E.Nonempty
  · obtain ⟨xmin,hxmin,hmin⟩ := E.exists_min_image (fun x => S.F_self x.1) hE
    obtain ⟨xmax,hxmax,hmax⟩ := E.exists_max_image (fun x => S.F_self x.1) hE
    have hxminA := hAfin.mem_toFinset.mp hxmin
    have hxmaxA := hAfin.mem_toFinset.mp hxmax
    have hlow := (S.self_indexed xmin hxminA.1).1
    have hupp := (S.self_indexed xmax hxmaxA.1).2
    rw [hxminA.2.2.1] at hlow
    rw [hxmaxA.2.2.1] at hupp
    let l := ((k.1 : ℝ) - 1/4 + S.F_self xmin.1)/2
    let u := ((k.1 : ℝ) + 1/4 + S.F_self xmax.1)/2
    refine ⟨l,u,by dsimp [l]; linarith,by dsimp [l,u]; linarith [hmin xmax hxmax],
      by dsimp [u]; linarith,?_⟩
    intro x hcrit hidx hne hr
    have hxE : x ∈ E := hAfin.mem_toFinset.mpr ⟨hcrit,hr,hidx,hne⟩
    exact ⟨by dsimp [l]; linarith [hmin x hxE],by dsimp [u]; linarith [hmax x hxE]⟩
  · refine ⟨(k.1 : ℝ)-1/8,(k.1 : ℝ)+1/8,by linarith,by linarith,by linarith,?_⟩
    intro x hcrit hidx hne hr
    exact False.elim (hE ⟨x,hAfin.mem_toFinset.mpr ⟨hcrit,hr,hidx,hne⟩⟩)

/-- A critical point can be put above all other critical points of its
index in any prescribed bounded radial window by a compact rearrangement
inside its five-slab neighborhood. -/
theorem w2_raise_to_local_highest
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m N : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (K : Set (CappedInterior U)),
      IsCompact K ∧ K ⊆ slabO5 S.r_sm S.slabCut m ∧
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ K, S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x → x ≠ p →
        S'.F_self x.1 = S.F_self x.1) ∧
      ∃ a : ℝ, ((S.critIdx p).1 : ℝ) - 1/4 < a ∧ a < S'.F_self p.1 ∧
        ∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x →
          S'.critIdx x = S'.critIdx p → x ≠ p → S'.r_sm x.1 ≤ S'.slabCut N → S'.F_self x.1 < a := by
  obtain ⟨l,u,hl,hlu,hu,hgap⟩ := w2_exists_extremal_height_gaps S p (S.critIdx p) N
  obtain ⟨S',C',Kf,Kx,hW,hr,hs,hδw,hi,hd',hc,hKf,hKfs,hKx,hKxs,hF,hX,hval,hother⟩ :=
    w2_move_wallTrapped_critical_within_index_band S C hd p hp m hpm
      (lo := u) (hi := ((S.critIdx p).1 : ℝ) + 1/4) (by linarith) le_rfl hu
  refine ⟨S',C',Kf∪Kx,hKf.union hKx,union_subset hKfs hKxs,hW,hr,hs,hδw,hi,hd',hc,
    fun x hx => ⟨hF x (fun h => hx (Or.inl h)),hX x (fun h => hx (Or.inr h))⟩,hother,
    u,by linarith,hval.1,?_⟩
  intro x hx hidx hne hrad
  rw [hi] at hidx
  rw [hr,hs] at hrad
  rw [hother x ((hc x).mp hx) hne]
  exact (hgap x ((hc x).mp hx) hidx hne hrad).2

/-- A downward move can place a chosen critical below all other points of
its index in a bounded radial window, while preserving its old strict
lower sublevel inclusion and its lower-height identity. -/
theorem w2_lower_to_local_lowest
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (q : CappedInterior U) (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (m N : ℕ) (hqm : q ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (K : Set (CappedInterior U)),
      IsCompact K ∧ K ⊆ slabO5 S.r_sm S.slabCut m ∧
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ K, S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x → x ≠ q →
        S'.F_self x.1 = S.F_self x.1) ∧
      (∀ z : CappedCylinder U, S'.F_self z < S'.F_self q.1 → S.F_self z < S.F_self q.1) ∧
      (∀ x : CappedInterior U, S'.F_self x.1 ≤ ((S.critIdx q).1 : ℝ)-1/4 →
        S'.F_self x.1 = S.F_self x.1) ∧
      ((S'.F_self ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 q] fun x =>
        S.F_self x.1 + (S'.F_self q.1-S.F_self q.1)) ∧
      ∃ b : ℝ, b < ((S.critIdx q).1 : ℝ) + 1/4 ∧ S'.F_self q.1 < b ∧
        ∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x →
          S'.critIdx x = S'.critIdx q → x ≠ q → S'.r_sm x.1 ≤ S'.slabCut N → b < S'.F_self x.1 := by
  obtain ⟨l,u,hl,hlu,hu,hgap⟩ := w2_exists_extremal_height_gaps S q (S.critIdx q) N
  obtain ⟨S',C',Kf,Kx,hW,hr,hs,hδw,hi,hd',hc,hKf,hKfs,hKx,hKxs,hF,hX,hval,hother,hsub,hlow,hgerm⟩ :=
    w2_lower_wallTrapped_critical_preserve_incidence S C hd q hq m hqm
      (lo := ((S.critIdx q).1 : ℝ)-1/4) (hi := l) le_rfl (by linarith) hl (S.self_indexed q hq).1
  refine ⟨S',C',Kf∪Kx,hKf.union hKx,union_subset hKfs hKxs,hW,hr,hs,hδw,hi,hd',hc,
    fun x hx => ⟨hF x (fun h => hx (Or.inl h)),hX x (fun h => hx (Or.inr h))⟩,hother,
    hsub,hlow,hgerm,l,by linarith,hval.2,?_⟩
  intro x hx hidx hne hrad
  rw [hi] at hidx
  rw [hr,hs] at hrad
  rw [hother x ((hc x).mp hx) hne]
  exact (hgap x ((hc x).mp hx) hidx hne hrad).1

/-- The open region strictly outside all thick radial wall bands. -/
def w2WallFree (S : WallTrappedSelfIndexedStructure hU D eU δ) : Set (CappedInterior U) :=
  {x | ∀ j : ℕ, S.δ_wall j < |S.r_sm x.1-S.slabCut j|}

theorem isOpen_w2WallFree (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    IsOpen (w2WallFree S) := by
  let Z : ℕ → Set (CappedInterior U) := fun j =>
    {x | |S.r_sm x.1-S.slabCut j| ≤ S.δ_wall j}
  have hcl (j : ℕ) : IsClosed (Z j) :=
    isClosed_le (((S.r_sm_continuous.comp continuous_subtype_val).sub continuous_const).abs) continuous_const
  have hlf : LocallyFinite Z := by
    intro x
    let V : Set (CappedInterior U) := {w | S.r_sm w.1 < S.r_sm x.1+1}
    have hV : IsOpen V := isOpen_lt (S.r_sm_continuous.comp continuous_subtype_val) continuous_const
    obtain ⟨N,hN⟩ := exists_nat_gt (S.r_sm x.1+2)
    refine ⟨V,hV.mem_nhds (by change S.r_sm x.1 < S.r_sm x.1+1; linarith),
      (Set.finite_Iic N).subset ?_⟩
    intro j hj
    obtain ⟨w,hwZ,hwV⟩ := hj
    change |S.r_sm w.1-S.slabCut j| ≤ S.δ_wall j at hwZ
    have hW := (abs_le.mp hwZ).1
    have hcut := (S.slabCut_Ioo j).1
    have hd := (S.δ_wall_bounds j).2
    change S.r_sm w.1 < S.r_sm x.1+1 at hwV
    change j ≤ N
    exact_mod_cast (show (j:ℝ) ≤ (N:ℝ) by linarith)
  have hEq : w2WallFree S = (⋃ j,Z j)ᶜ := by
    ext x
    simp only [w2WallFree,Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_iUnion,not_exists,Z,not_le]
  rw [hEq]
  exact (hlf.isClosed_iUnion hcl).isOpen_compl

/-- Adapt one prescribed exact chart on an arbitrarily small wall-free
neighborhood, retaining the height and the entire wall sign system. The
support is compact and every other vector field value is unchanged. -/
theorem w2_align_local_wallTrapped_chart
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    {p : CappedInterior U} (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    {φ : OpenPartialHomeomorph (CappedInterior U) Euc5}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U))
    (hps : p ∈ φ.source) (hp0 : φ p = 0)
    (hquad : ∀ y ∈ φ.target, S.F_self (φ.symm y).1 =
      S.F_self p.1 + morseQuad (S.critIdx p).1 5 y)
    {V : Set (CappedInterior U)} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (r : ℝ),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.F_self = S.F_self ∧ S'.critIdx = S.critIdx ∧
      0 < r ∧ Metric.closedBall (0:Euc5) r ⊆ φ.target ∧
      IsCompact (φ.symm '' Metric.closedBall (0:Euc5) r) ∧
      φ.symm '' Metric.closedBall (0:Euc5) r ⊆ V ∩ w2WallFree S ∧
      (∀ x ∉ φ.symm '' Metric.closedBall (0:Euc5) r, S'.X_self.toFun x = S.X_self.toFun x) ∧
      ∀ y ∈ Metric.closedBall (0:Euc5) (r/2),
        chartVec φ S'.X_self.toFun y = morseGrad2 (S.critIdx p).1 y := by
  have hφsm := contMDiffOn_of_mem_maximalAtlas hφ
  have hφs := contMDiffOn_symm_of_mem_maximalAtlas hφ
  have h0t : (0:Euc5) ∈ φ.target := hp0 ▸ φ.map_source hps
  have hsymm0 : φ.symm 0 = p := by rw [←hp0,φ.left_inv hps]
  let O := φ.target ∩ φ.symm ⁻¹' (V ∩ w2WallFree S)
  have hO : IsOpen O := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target
    (hV.inter (isOpen_w2WallFree S))
  have h0O : (0:Euc5) ∈ O := ⟨h0t,by
    change φ.symm 0 ∈ V ∩ w2WallFree S
    rw [hsymm0]
    exact ⟨hpV,S.crit_no_wall p hp⟩⟩
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO 0 h0O
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hball := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hbt : Metric.closedBall (0:Euc5) r ⊆ φ.target := hball.trans Set.inter_subset_left
  let K := φ.symm '' Metric.closedBall (0:Euc5) r
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hbt)
  have hKs : K ⊆ V ∩ w2WallFree S := fun x ⟨y,hy,he⟩ => he ▸ (hball hy).2
  have hnotcrit (y : Euc5) (hy : y ∈ Metric.closedBall (0:Euc5) r) (hne : y ≠ 0) :
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) (φ.symm y) := by
    refine not_isCriticalPt_of_mem_morse_chart_ne S hps hp0 hφsm hφs hquad (φ.map_target (hbt hy)) ?_
    intro he
    have h := congrArg φ he
    rw [φ.right_inv (hbt hy),hp0] at h
    exact hne h
  obtain ⟨X,hX,hmodel,hpos,hzero⟩ := exists_align_vf_to_morseGrad2_5d
    S.F_self_smooth_int hr hφ hps hp0 hbt (fun y hy => hquad y (hbt hy))
    (fun y hy hn => (S.X_self_pos _).mpr (hnotcrit y hy hn))
  have hcritlie (x : CappedInterior U) (hx : IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) :
      X.lieDeriv (S.F_self ∘ Subtype.val) x = 0 := by
    unfold SmoothVectorField.lieDeriv mfderivReal
    rw [show mfderiv (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) (S.F_self ∘ Subtype.val) x = 0 from hx]
    simp
  have hpos' (x : CappedInterior U) :
      0 < X.lieDeriv (S.F_self ∘ Subtype.val) x ↔ ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x := by
    constructor
    · intro hx hcx
      rw [hcritlie x hcx] at hx
      exact lt_irrefl _ hx
    · intro hx
      exact hpos x (fun he => hx (he.symm ▸ hp)) ((S.X_self_pos x).mpr hx)
  have hnn (x : CappedInterior U) : 0 ≤ X.lieDeriv (S.F_self ∘ Subtype.val) x := by
    by_cases hx : IsCriticalPt 5 (S.F_self ∘ Subtype.val) x
    · rw [hcritlie x hx]
    · exact ((hpos' x).mpr hx).le
  have hwall_eq (j : ℕ) (x : CappedInterior U)
      (hx : |S.r_sm x.1-S.slabCut j| ≤ S.δ_wall j) :
      X.lieDeriv (S.r_sm ∘ Subtype.val) x = S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) x := by
    have hxK : x ∉ K := fun hm => not_lt_of_ge hx ((hKs hm).2 j)
    unfold SmoothVectorField.lieDeriv
    rw [hX x hxK]
  have hWall : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X := by
    refine ⟨fun j x hx => ?_,fun j x hx => ?_⟩
    · change 0 < X.lieDeriv (S.r_sm ∘ Subtype.val) x
      rw [hwall_eq _ _ hx]
      exact S.X_self_walls.1 j x hx
    · change X.lieDeriv (S.r_sm ∘ Subtype.val) x < 0
      rw [hwall_eq _ _ hx]
      exact S.X_self_walls.2 j x hx
  obtain ⟨htrapIcc,htrapIic⟩ := wall_trapping_3slab_of_alternatingSigns
    S.r_sm_smooth_int S.slabCut_strictMono (fun j => (S.δ_wall_bounds j).1) hWall
  let S' : WallTrappedSelfIndexedStructure hU D eU δ := {
    S with
    X_self := X
    X_self_nn := hnn
    X_self_pos := hpos'
    X_self_walls := hWall
    X_self_trapping_Icc := htrapIcc
    X_self_trapping_Iic := htrapIic }
  let C' : CappedBoundaryCollarData5D S' := {
    V₀ := C.V₀, V₁ := C.V₁, β := C.β, hV₀_open := C.hV₀_open, hV₁_open := C.hV₁_open,
    hV₀₁_disj := C.hV₀₁_disj, hM₀_V₀ := C.hM₀_V₀, hM₁_V₁ := C.hM₁_V₁, hV₁_sub := C.hV₁_sub,
    hβ_sm := C.hβ_sm, hβ_bound := C.hβ_bound, hF_collar := C.hF_collar,
    hr_bot_indep := C.hr_bot_indep, hr_top_indep := C.hr_top_indep,
    hr_bot_sm := C.hr_bot_sm, hr_top_sm := C.hr_top_sm }
  exact ⟨S',C',r,rfl,rfl,rfl,rfl,rfl,rfl,hr,hbt,hKc,hKs,hX,hmodel⟩

#print axioms w2_critical_mem_primary_slab
#print axioms w2_exists_extremal_height_gaps
#print axioms w2_raise_to_local_highest
#print axioms w2_lower_to_local_lowest
#print axioms isOpen_w2WallFree
#print axioms w2_align_local_wallTrapped_chart

end Poincare4DModern.Outer
