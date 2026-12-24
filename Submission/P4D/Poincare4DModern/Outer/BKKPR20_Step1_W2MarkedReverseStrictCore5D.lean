import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2UpperGrounded5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalColoredAxes5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2GroundedChambers5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Upper dual of the strict marked core: the reflected superlevel carries
opposite clopen colors on the two actual index-four positive Morse arms.
The marked maximum bounds every point of its color from above. -/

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

/-- A regular *half-open* height band extends clopen colors to the strict upper
sublevel, even if the upper height is critical. Coherent clopen extensions on
closed regular sublevels arise from uniqueness under the slab deformation
retractions; openness and closedness are local below each intermediate height.
This is the color used when lowering a selected one-handle past earlier
one-handles. -/
theorem w2_directed_extend_color_to_strict_height
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a v : ℝ} (ha : -(1/2:ℝ) < a) (hav : a < v) (hv : v < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ A.F_self p.1 → A.F_self p.1 < v → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) p)
    (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C) :
    let B : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ A.F_self w < v}
    ∃ E : Set B, IsClopen E ∧ W2ColorExtends C E := by
  classical
  intro B
  let J := Set.Ico a v
  have hEx (b : J) : ∃ E : Set (w2DirectedSlabSublevel S A n R b.1), IsClopen E ∧ W2ColorExtends C E :=
    w2_directed_extend_slab_color_of_regular_band S A hWalls ha b.2.1 (b.2.2.trans hv)
      (fun p hp hpa hpb => hreg p hp hpa (hpb.trans_lt b.2.2)) C hC
  choose E hE hExt using hEx
  have huniq (b : J) (F G : Set (w2DirectedSlabSublevel S A n R b.1))
      (hF : IsClopen F) (hG : IsClopen G) (hCF : W2ColorExtends C F)
      (hCG : W2ColorExtends C G) : F = G := by
    obtain ⟨H,hH0,hH1,_⟩ :=
      exists_w2_directed_regular_sublevel_retraction S A.F_self_continuous A.F_self_smooth_int
        A.F_self_bot A.F_self_top A.X_self hWalls ha b.2.1 (b.2.2.trans hv)
        (fun p hp hpa hpb => (A.X_self_pos p).mpr (hreg p hp hpa (hpb.trans_lt b.2.2)))
    exact w2_clopen_extension_unique_of_deformation H hH0 hH1 C F G hF hG hCF hCG
  have hcompat (b c : J) (hbc : b.1 ≤ c.1) (x : CappedCylinder U)
      (hxb : x ∈ w2DirectedSlabSublevel S A n R b.1) (hxc : x ∈ w2DirectedSlabSublevel S A n R c.1) :
      (⟨x,hxb⟩ : w2DirectedSlabSublevel S A n R b.1) ∈ E b ↔
        (⟨x,hxc⟩ : w2DirectedSlabSublevel S A n R c.1) ∈ E c := by
    let f : w2DirectedSlabSublevel S A n R b.1 → w2DirectedSlabSublevel S A n R c.1 :=
      fun z => ⟨z.1,w2DirectedSlabSublevel_mono S A n R hbc z.2⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hext : W2ColorExtends C (f ⁻¹' E c) := by
      intro z hza hzb
      exact hExt c z hza (w2DirectedSlabSublevel_mono S A n R hbc hzb)
    have heq := huniq b (E b) (f ⁻¹' E c) (hE b) ((hE c).preimage hf) (hExt b) hext
    rw [heq]
    rfl
  let Q : Set B := {x | ∃ (b : J) (hx : A.F_self x.1 ≤ b.1),
    (⟨x.1,⟨x.2.1,hx⟩⟩ : w2DirectedSlabSublevel S A n R b.1) ∈ E b}
  have hmem (b : J) (x : B) (hx : A.F_self x.1 ≤ b.1) :
      x ∈ Q ↔ (⟨x.1,⟨x.2.1,hx⟩⟩ : w2DirectedSlabSublevel S A n R b.1) ∈ E b := by
    constructor
    · rintro ⟨c,hxc,hEc⟩
      rcases le_total b.1 c.1 with h | h
      · exact (hcompat b c h x.1 ⟨x.2.1,hx⟩ ⟨x.2.1,hxc⟩).mpr hEc
      · exact (hcompat c b h x.1 ⟨x.2.1,hxc⟩ ⟨x.2.1,hx⟩).mp hEc
    · exact fun h => ⟨b,hx,h⟩
  let O : J → Set B := fun b => {x | A.F_self x.1 < b.1}
  have hO (b : J) : IsOpen (O b) :=
    isOpen_lt (A.F_self_continuous.comp continuous_subtype_val) continuous_const
  have hcover : (⋃ b, O b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let b₀ := (max a (A.F_self x.1) + v) / 2
    have hm : max a (A.F_self x.1) < v := max_lt hav x.2.2
    have hb₀ : b₀ ∈ J := ⟨by dsimp [b₀]; linarith [le_max_left a (A.F_self x.1)],
      by dsimp [b₀]; linarith⟩
    refine Set.mem_iUnion.mpr ⟨⟨b₀,hb₀⟩, ?_⟩
    change A.F_self x.1 < b₀
    dsimp [b₀]
    linarith [le_max_right a (A.F_self x.1)]
  have hlocal (b : J) : IsOpen (Q ∩ O b) ∧ IsOpen (Qᶜ ∩ O b) := by
    let f : O b → w2DirectedSlabSublevel S A n R b.1 :=
      fun x => ⟨x.1.1,⟨x.1.2.1,x.2.le⟩⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hpos : (Subtype.val : O b → B) '' (f ⁻¹' E b) = Q ∩ O b := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨(hmem b z.1 z.2.le).mpr hz,z.2⟩
      · rintro ⟨hx,ho⟩
        exact ⟨⟨x,ho⟩,(hmem b x ho.le).mp hx,rfl⟩
    have hneg : (Subtype.val : O b → B) '' (f ⁻¹' (E b)ᶜ) = Qᶜ ∩ O b := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨fun h => hz ((hmem b z.1 z.2.le).mp h),z.2⟩
      · rintro ⟨hx,ho⟩
        exact ⟨⟨x,ho⟩,fun h => hx ((hmem b x ho.le).mpr h),rfl⟩
    constructor
    · rw [←hpos]
      exact (hO b).isOpenMap_subtype_val _ ((hE b).2.preimage hf)
    · rw [←hneg]
      exact (hO b).isOpenMap_subtype_val _ ((hE b).1.isOpen_compl.preimage hf)
  have hQopen : IsOpen Q := by
    rw [← Set.inter_univ Q, ← hcover, Set.inter_iUnion]
    exact isOpen_iUnion fun b => (hlocal b).1
  have hQcompl_open : IsOpen Qᶜ := by
    rw [← Set.inter_univ Qᶜ, ← hcover, Set.inter_iUnion]
    exact isOpen_iUnion fun b => (hlocal b).2
  refine ⟨Q,⟨by simpa only [compl_compl] using hQcompl_open.isClosed_compl,hQopen⟩,?_⟩
  intro x hxa hxb
  let bₐ : J := ⟨a,le_rfl,hav⟩
  exact (hmem bₐ ⟨x,hxb⟩ hxa.2).trans (hExt bₐ x hxa hxa)

/-- The only two boundary points of the one-dimensional unit disk are
opposite. No general-position assertion is needed to orient the core. -/
private lemma w2_reverse_unitDisk_one_opposite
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
theorem w2_exists_marked_reverse_strict_core
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (hodd : Odd (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedTop U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 5) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (q : CappedInterior U) (ε : ℝ) (e : Set.Icc (-1 : ℝ) 1 → CappedInterior U),
      IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧ (A.critIdx q).1 = 1 ∧
      q.1 ∈ slabWindow S n R ∧ 0 < ε ∧
      Continuous e ∧ e ⟨0,by norm_num⟩ = q ∧
      (∀ t, (e t).1 ∈ slabWindow S n R ∧ A.F_self (e t).1 =
        A.F_self q.1 - ε * t.1^2) ∧
      let L : Set (CappedInterior U) := {x | x.1 ∈ slabWindow S n R ∧ A.F_self x.1 < A.F_self q.1}
      ∃ (C : Set L) (hpL : p ∈ L)
        (hp1 : e ⟨1,by norm_num⟩ ∈ L) (hn1 : e ⟨-1,by norm_num⟩ ∈ L),
        IsClopen C ∧ (⟨p,hpL⟩ : L) ∈ C ∧
        (∀ x ∈ C, A.F_self p.1 ≤ A.F_self x.1.1) ∧
        (⟨e ⟨1,by norm_num⟩,hp1⟩ : L) ∈ C ∧ (⟨e ⟨-1,by norm_num⟩,hn1⟩ : L) ∉ C := by
  intro A
  obtain ⟨a,b,C0,hpa,hA,hmark,honly,hbound,hbot,hmerg⟩ :=
    exists_w2_exclusive_merging_core_gap_of_max_in_grounded_slab S C_col hodd hground p hp hcrit hidx
  obtain ⟨v,ε,q,c,ha,hε,hv,hq,hqi,hqv,hcenter,hemb,hcore,hgap,E,hE,hAE,hOnly,u,w,hu,hw,huc,hwc,hun,hwn⟩ := hmerg
  have hqW : q.1 ∈ slabWindow S n R := by rw [←hcenter];exact (hcore _).1
  have hlow : -(1/2:ℝ) < v - ε := (A.F_self_int_bounds p).1.trans_le (hpa.2.trans ha)
  have hvhi : v < 11/2 := hqv ▸ (A.F_self_int_bounds q).2
  obtain ⟨B,hB,hEB⟩ := w2_directed_extend_color_to_strict_height S A (w2_directed_reverse_wall_signs S hodd) hlow
    (by linarith [hε]) hvhi hgap E hE
  let L₀ : Set (CappedCylinder U) := {x | x ∈ slabWindow S n R ∧ A.F_self x < v}
  have hpL₀ : p.1 ∈ L₀ := ⟨hp,by linarith [hpa.2]⟩
  have hpE : (⟨p.1,⟨hp,hpa.2.trans ha⟩⟩ : w2DirectedSlabSublevel S A n R (v-ε)) ∈ E :=
    (hAE p.1 hpa ⟨hp,hpa.2.trans ha⟩).mpr hmark
  have hpB : (⟨p.1,hpL₀⟩ : L₀) ∈ B :=
    (hEB p.1 ⟨hp,hpa.2.trans ha⟩ hpL₀).mpr hpE
  have hboundB (x : L₀) (hx : x ∈ B) : A.F_self p.1 ≤ A.F_self x.1 := by
    by_contra! hn
    have hxa : x.1 ∈ w2DirectedSlabSublevel S A n R a := ⟨x.2.1,hn.le.trans hpa.2⟩
    have hxv : x.1 ∈ w2DirectedSlabSublevel S A n R (v-ε) := ⟨x.2.1,hxa.2.trans ha⟩
    exact hn.not_ge (hbound ⟨x.1,hxa⟩ ((hAE _ hxa hxv).mp ((hEB _ hxv x.2).mp hx)))
  have huL₀ : (c u).1 ∈ L₀ := ⟨hu.1,by linarith [hu.2]⟩
  have hwL₀ : (c w).1 ∈ L₀ := ⟨hw.1,by linarith [hw.2]⟩
  have huB : (⟨(c u).1,huL₀⟩ : L₀) ∈ B := (hEB _ hu huL₀).mpr huc
  have hwB : (⟨(c w).1,hwL₀⟩ : L₀) ∉ B := fun h => hwc ((hEB _ hw hwL₀).mp h)
  have huw : u ≠ w := fun h => hwB (by simpa only [h] using huB)
  have hwu := w2_reverse_unitDisk_one_opposite u w hun hwn huw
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
      A.F_self (e t).1 = A.F_self q.1 - ε*t.1^2 := by
    change (c (α t)).1 ∈ slabWindow S n R ∧ _
    refine ⟨(hcore (α t)).1,?_⟩
    change A.F_self (c (α t)).1 = _
    rw [(hcore (α t)).2,hqv]
    change v-ε*‖t.1 • u.1‖^2 = v-ε*t.1^2
    rw [norm_smul,Real.norm_eq_abs,hun,mul_one,sq_abs]
  let L : Set (CappedInterior U) := {x | x.1 ∈ slabWindow S n R ∧ A.F_self x.1 < A.F_self q.1}
  let j : L → L₀ := fun x => ⟨x.1.1,⟨x.2.1,by
    have hqv' : A.F_self q.1=v := hqv
    change A.F_self x.1.1 < v
    rw [←hqv']
    exact x.2.2⟩⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let C : Set L := j ⁻¹' B
  have hpL : p ∈ L := by change p.1 ∈ slabWindow S n R ∧ A.F_self p.1 < A.F_self q.1;rw [hqv];exact hpL₀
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


#print axioms w2_directed_extend_color_to_strict_height
#print axioms w2_exists_marked_reverse_strict_core

end Poincare4DModern.Outer
