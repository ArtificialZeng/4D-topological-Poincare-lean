import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorGap5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalColoredAxes5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2GroundedChambers5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Convert a detected merging Morse core to two parameterized arms with
opposite colors on the strict critical sublevel in the actual interior.
The marked minimum's height is a lower bound on the entire color. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- The only two boundary points of the one-dimensional unit disk are
opposite. No general-position assertion is needed to orient the core. -/
private lemma w2_unitDisk_one_opposite
    (u w : unitDisk 1) (hu : ‖u.1‖ = 1) (hw : ‖w.1‖ = 1) (hne : u ≠ w) :
    w.1 = -u.1 := by
  have hn (z : Euc 1) : ‖z‖ ^ 2 = (z (0 : Fin 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_one,Real.norm_eq_abs,sq_abs]
  have hu0 : (u.1 (0:Fin 1)) ^ 2 = 1 := by rw [←hn,hu];norm_num
  have hw0 : (w.1 (0:Fin 1)) ^ 2 = 1 := by rw [←hn,hw];norm_num
  have hne0 : w.1 (0:Fin 1) ≠ u.1 (0:Fin 1) := by
    intro h
    apply hne
    apply Subtype.ext
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact h.symm
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  change w.1 0 = -(u.1 0)
  have hprod : (w.1 0-u.1 0)*(w.1 0+u.1 0)=0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h|h
  · exact (hne0 (sub_eq_zero.mp h)).elim
  · linarith

/-- The strict old sublevel provides the entire marked color and a genuine
exact descending core with opposite ends; this is a directly usable input
to the incidence-preserving move and actual gradient-axis argument. -/
theorem w2_exists_marked_strict_core
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (q : CappedInterior U) (ε : ℝ) (e : Set.Icc (-1 : ℝ) 1 → CappedInterior U),
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧ (S.critIdx q).1 = 1 ∧
      q.1 ∈ slabWindow S n R ∧ 0 < ε ∧
      Continuous e ∧ e ⟨0,by norm_num⟩ = q ∧
      (∀ t, (e t).1 ∈ slabWindow S n R ∧ S.F_self (e t).1 =
        S.F_self q.1 - ε * t.1^2) ∧
      let L : Set (CappedInterior U) := {x | x.1 ∈ slabWindow S n R ∧ S.F_self x.1 < S.F_self q.1}
      ∃ (C : Set L) (hpL : p ∈ L)
        (hp1 : e ⟨1,by norm_num⟩ ∈ L) (hn1 : e ⟨-1,by norm_num⟩ ∈ L),
        IsClopen C ∧ (⟨p,hpL⟩ : L) ∈ C ∧
        (∀ x ∈ C, S.F_self p.1 ≤ S.F_self x.1.1) ∧
        (⟨e ⟨1,by norm_num⟩,hp1⟩ : L) ∈ C ∧ (⟨e ⟨-1,by norm_num⟩,hn1⟩ : L) ∉ C := by
  obtain ⟨a,b,A,hpa,hA,hmark,honly,hbound,hbot,hmerg⟩ :=
    exists_w2_exclusive_merging_core_gap_of_min_in_grounded_slab S C_col heven hground p hp hcrit hidx
  obtain ⟨v,ε,q,c,ha,hε,hv,hq,hqi,hqv,hcenter,hemb,hcore,hgap,E,hE,hAE,hOnly,u,w,hu,hw,huc,hwc,hun,hwn⟩ := hmerg
  have hqW : q.1 ∈ slabWindow S n R := by rw [←hcenter];exact (hcore _).1
  have hlow : -(1/2:ℝ) < v - ε := (S.F_self_int_bounds p).1.trans_le (hpa.2.trans ha)
  have hvhi : v < 11/2 := hqv ▸ (S.F_self_int_bounds q).2
  obtain ⟨B,hB,hEB⟩ := w2_extend_slab_color_to_strict_height S heven hlow
    (by linarith [hε]) hvhi hgap E hE
  let L₀ : Set (CappedCylinder U) := {x | x ∈ slabWindow S n R ∧ S.F_self x < v}
  have hpL₀ : p.1 ∈ L₀ := ⟨hp,by linarith [hpa.2]⟩
  have hpE : (⟨p.1,⟨hp,hpa.2.trans ha⟩⟩ : w2SlabSublevel S n R (v-ε)) ∈ E :=
    (hAE p.1 hpa ⟨hp,hpa.2.trans ha⟩).mpr hmark
  have hpB : (⟨p.1,hpL₀⟩ : L₀) ∈ B :=
    (hEB p.1 ⟨hp,hpa.2.trans ha⟩ hpL₀).mpr hpE
  have hboundB (x : L₀) (hx : x ∈ B) : S.F_self p.1 ≤ S.F_self x.1 := by
    by_contra! hn
    have hxa : x.1 ∈ w2SlabSublevel S n R a := ⟨x.2.1,hn.le.trans hpa.2⟩
    have hxv : x.1 ∈ w2SlabSublevel S n R (v-ε) := ⟨x.2.1,hxa.2.trans ha⟩
    exact hn.not_ge (hbound ⟨x.1,hxa⟩ ((hAE _ hxa hxv).mp ((hEB _ hxv x.2).mp hx)))
  have huL₀ : (c u).1 ∈ L₀ := ⟨hu.1,by linarith [hu.2]⟩
  have hwL₀ : (c w).1 ∈ L₀ := ⟨hw.1,by linarith [hw.2]⟩
  have huB : (⟨(c u).1,huL₀⟩ : L₀) ∈ B := (hEB _ hu huL₀).mpr huc
  have hwB : (⟨(c w).1,hwL₀⟩ : L₀) ∉ B := fun h => hwc ((hEB _ hw hwL₀).mp h)
  have huw : u ≠ w := fun h => hwB (by simpa only [h] using huB)
  have hwu := w2_unitDisk_one_opposite u w hun hwn huw
  let α : Set.Icc (-1:ℝ) 1 → unitDisk 1 := fun t => ⟨t.1 • u.1,by
    change t.1 • u.1 ∈ Metric.closedBall (0:Euc 1) 1
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,hun,mul_one]
    exact abs_le.mpr t.2⟩
  have hα : Continuous α := (continuous_subtype_val.smul continuous_const).subtype_mk _
  let e : Set.Icc (-1:ℝ) 1 → CappedInterior U := c ∘ α
  have he0 : e ⟨0,by norm_num⟩ = q := by
    change c (α ⟨0,by norm_num⟩) = q
    have hα0 : α ⟨0,by norm_num⟩ = ⟨0,Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext (zero_smul ℝ u.1)
    rw [hα0,hcenter]
  have he1 : e ⟨1,by norm_num⟩ = c u := congrArg c (Subtype.ext (one_smul ℝ u.1))
  have hem1 : e ⟨-1,by norm_num⟩ = c w := congrArg c (Subtype.ext (by
    change (-1:ℝ) • u.1 = w.1
    rw [neg_one_smul,hwu]))
  have hheight (t : Set.Icc (-1:ℝ) 1) : (e t).1 ∈ slabWindow S n R ∧
      S.F_self (e t).1 = S.F_self q.1 - ε*t.1^2 := by
    change (c (α t)).1 ∈ slabWindow S n R ∧ _
    refine ⟨(hcore (α t)).1,?_⟩
    change S.F_self (c (α t)).1 = _
    rw [(hcore (α t)).2,hqv]
    change v-ε*‖t.1 • u.1‖^2 = v-ε*t.1^2
    rw [norm_smul,Real.norm_eq_abs,hun,mul_one,sq_abs]
  let L : Set (CappedInterior U) := {x | x.1 ∈ slabWindow S n R ∧ S.F_self x.1 < S.F_self q.1}
  let j : L → L₀ := fun x => ⟨x.1.1,⟨x.2.1,by change S.F_self x.1.1 < v; rw [←hqv]; exact x.2.2⟩⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let C : Set L := j ⁻¹' B
  have hpL : p ∈ L := by change p.1 ∈ slabWindow S n R ∧ S.F_self p.1 < S.F_self q.1;rw [hqv];exact hpL₀
  have hp1 : e ⟨1,by norm_num⟩ ∈ L := by rw [he1];exact ⟨hu.1,by rw [hqv];linarith [hu.2]⟩
  have hn1 : e ⟨-1,by norm_num⟩ ∈ L := by rw [hem1];exact ⟨hw.1,by rw [hqv];linarith [hw.2]⟩
  refine ⟨q,ε,e,hq,hqi,hqW,hε,hemb.continuous.comp hα,he0,hheight,C,hpL,hp1,hn1,
    hB.preimage hj,hpB,fun x hx => hboundB (j x) hx,?_,?_⟩
  · change j ⟨e ⟨1,by norm_num⟩,hp1⟩ ∈ B
    have heq : j ⟨e ⟨1,by norm_num⟩,hp1⟩ = ⟨(c u).1,huL₀⟩ := by
      apply Subtype.ext
      change (e ⟨1,by norm_num⟩).1 = (c u).1
      exact congrArg (fun z : CappedInterior U => z.1) he1
    rw [heq]
    exact huB
  · change j ⟨e ⟨-1,by norm_num⟩,hn1⟩ ∉ B
    have heq : j ⟨e ⟨-1,by norm_num⟩,hn1⟩ = ⟨(c w).1,hwL₀⟩ := by
      apply Subtype.ext
      change (e ⟨-1,by norm_num⟩).1 = (c w).1
      exact congrArg (fun z : CappedInterior U => z.1) hem1
    rw [heq]
    exact hwB

#print axioms w2_exists_marked_strict_core
end Poincare4DModern.Outer
