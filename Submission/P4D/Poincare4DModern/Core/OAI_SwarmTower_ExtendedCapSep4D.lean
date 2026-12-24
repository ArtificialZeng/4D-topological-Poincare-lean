import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_ThreeLevelActual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Signed terminal torus sectors and their compact closures. The strict
sector is the one occupied by the cap extension, not an arbitrary
neighborhood of the full old torus thickening. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

private lemma torusThickMap_inj_EC {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc2}
    (hθ₁ : ‖θ₁‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hv₁ : ‖v₁‖ ≤ 1)
    (hθ₂ : ‖θ₂‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hv₂ : ‖v₂‖ ≤ 1)
    (hEq : torusThickMap θ₁ φ₁ v₁ = torusThickMap θ₂ φ₂ v₂) :
    θ₁ = θ₂ ∧ φ₁ = φ₂ ∧ v₁ = v₂ := by
  have hprod := congrArg euc4ToEuc2Prod hEq
  simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4] at hprod
  have h1 : (1 + (1 / 4 : ℝ) * v₁ 0) • θ₁ = (1 + (1 / 4 : ℝ) * v₂ 0) • θ₂ := congrArg Prod.fst hprod
  have h2 : (1 + (1 / 4 : ℝ) * v₁ 1) • φ₁ = (1 + (1 / 4 : ℝ) * v₂ 1) • φ₂ := congrArg Prod.snd hprod
  have hv₁0 : |v₁ 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans hv₁
  have hv₁1 : |v₁ 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 1).trans hv₁
  have hv₂0 : |v₂ 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 0).trans hv₂
  have hv₂1 : |v₂ 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 1).trans hv₂
  have hc₁0 : 0 < 1 + (1 / 4 : ℝ) * v₁ 0 := by linarith [(abs_le.mp hv₁0).1]
  have hc₁1 : 0 < 1 + (1 / 4 : ℝ) * v₁ 1 := by linarith [(abs_le.mp hv₁1).1]
  have hc₂0 : 0 < 1 + (1 / 4 : ℝ) * v₂ 0 := by linarith [(abs_le.mp hv₂0).1]
  have hc₂1 : 0 < 1 + (1 / 4 : ℝ) * v₂ 1 := by linarith [(abs_le.mp hv₂1).1]
  have hn1 := congrArg norm h1
  have hn2 := congrArg norm h2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₁0, abs_of_pos hc₂0,
    hθ₁, hθ₂, mul_one, mul_one] at hn1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₁1, abs_of_pos hc₂1,
    hφ₁, hφ₂, mul_one, mul_one] at hn2
  have hv0_eq : v₁ 0 = v₂ 0 := by linarith
  have hv1_eq : v₁ 1 = v₂ 1 := by linarith
  have hv_eq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
  rw [hn1] at h1
  rw [hn2] at h2
  exact ⟨smul_right_injective Euc2 hc₂0.ne' h1, smul_right_injective Euc2 hc₂1.ne' h2, hv_eq⟩

private lemma torusBasisAMap_v0_pos_EC (p : attachingRegion) :
    0 < (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0) 0 := by
  have hw : |(p.1.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2, Real.pi_gt_three]
  simpa [rotAngle2D, torusBaseE0] using hcos

private lemma torusBasisBMap_v0_neg_EC (p : attachingRegion) :
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0) 0 < 0 := by
  have hw : |(p.1.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2, Real.pi_gt_three]
  simpa [rotAngle2D, torusAntiE0] using neg_lt_zero.mpr hcos

private lemma baseMap_disj_torusMap_far_EC
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) {y : M}
    (hy_base : y ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
    {θφ : BoundaryS1 × BoundaryS1} {v : Euc2}
    (hθφ : θφ ∈ torusPunctured2D)
    (hdist : 1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2)
    (hv : ‖v‖ ≤ 1)
    (hy_tor : y = S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) : False := by
  have hmem_tor : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
    rw [hy_tor]
    exact ⟨_, ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩, rfl⟩
  have hmem_inter : y ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    rw [← S.base_inter_torus j]
    exact ⟨hy_base, hmem_tor⟩
  rcases hmem_inter with ⟨_, ⟨p, hp_seam, rfl⟩, hy_eq⟩
  have hrad : 0 < punctureRadius S.toThickened.genus := punctureRadius_pos S.genus_pos
  let u_dir : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ • (p.1.1 - punctureCenter S.toThickened.genus j)
  have hu_norm : ‖u_dir‖ = 1 := by
    dsimp only [u_dir]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hrad, hp_seam, inv_mul_cancel₀ hrad.ne']
  let q_att : attachingRegion :=
    ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hu_norm.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hu_norm⟩
  have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j q_att = p := by
    apply Prod.ext
    · apply Subtype.ext
      change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • u_dir = p.1.1
      dsimp only [u_dir]
      rw [smul_inv_smul₀ hrad.ne', add_sub_cancel]
    · rfl
  have hseam_eq : S.baseMap (handleToEuc4 p) =
      S.torusMap j (torusThickMap
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.1
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1) := by
    rw [← hp_eq]; exact S.seam_glue j q_att
  have htor_eq : S.torusMap j (torusThickMap
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.1
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1) =
      S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) :=
    hseam_eq.symm.trans (hy_eq.trans hy_tor)
  have hmem1 : torusThickMap
      (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.1
      (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1 ∈ modelPuncturedTorus4D := by
    refine ⟨((S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2), ⟨?_, trivial⟩, rfl⟩
    have hb := (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2
    change ‖_‖ ^ 2 + ‖_‖ ^ 2 = 1 / 16 at hb
    change (1 / 16 : ℝ) ≤ ‖_‖ ^ 2 + ‖_‖ ^ 2
    linarith
  have hmem2 : torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D :=
    ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩
  have hraw := S.injOn_torus j hmem1 hmem2 htor_eq
  have hrec := torusThickMap_inj_EC
    (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.2)
    (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.2)
    (mem_closedBall_zero_iff.mp q_att.1.2.2)
    (mem_sphere_zero_iff_norm.mp θφ.1.2)
    (mem_sphere_zero_iff_norm.mp θφ.2.2)
    hv hraw
  have hb := (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2
  change ‖_‖ ^ 2 + ‖_‖ ^ 2 = 1 / 16 at hb
  rw [hrec.1, hrec.2.1] at hb
  linarith


section Sectors
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

/-- A terminal collar occupies only a signed half of a far torus fiber.
The weak inequalities provide a compact envelope, including the zero
section at the attaching circle. -/
def swarmTerminalSector (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (f : TorusFactor) (closed : Bool) : Set M :=
  {y | ∃ (q : BoundaryS1 × BoundaryS1) (v : Euc2),
    (if closed then 1 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
      else 1 < ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2) ∧
    ‖v‖ ≤ 1 ∧
    (if f == .first then (if closed then 0 ≤ v 0 else 0 < v 0)
      else (if closed then v 0 ≤ 0 else v 0 < 0)) ∧
    y = S.torusMap j (torusThickMap q.1.1 q.2.1 v)}

theorem swarm_terminalSector_sub_torus (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (f : TorusFactor) (closed : Bool) :
    swarmTerminalSector S j f closed ⊆ S.torusMap j '' modelPuncturedTorus4D := by
  rintro y ⟨q,v,hq,hv,_,rfl⟩
  refine ⟨_,⟨(q,⟨v,mem_closedBall_zero_iff.mpr hv⟩),⟨?_,trivial⟩,rfl⟩,rfl⟩
  change (1 / 16 : ℝ) ≤ _
  cases closed <;> simp_all <;> linarith

theorem swarm_terminalSector_strict_sub_closed (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (f : TorusFactor) :
    swarmTerminalSector S j f false ⊆ swarmTerminalSector S j f true := by
  rintro y ⟨q,v,hq,hv,hs,rfl⟩
  refine ⟨q,v,hq.le,hv,?_,rfl⟩
  cases f <;> simpa using hs.le

theorem swarm_terminalSector_closed_compact (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (f : TorusFactor) :
    IsCompact (swarmTerminalSector S j f true) := by
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let A : Set (BoundaryS1 × BoundaryS1) :=
    {q | 1 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
  let B : Set ClosedD2 := {v | if f == .first then 0 ≤ v.1 0 else v.1 0 ≤ 0}
  let F : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 :=
    fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hA : IsClosed A :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    (continuous_subtype_val : Continuous (Subtype.val : ClosedD2 → Euc2))
  have hB : IsClosed B := by
    cases f
    · exact isClosed_le continuous_const hp
    · exact isClosed_le hp continuous_const
  have hF : Continuous F := by
    unfold F torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have hEq : swarmTerminalSector S j f true = S.torusMap j '' (F '' (A ×ˢ B)) := by
    ext y
    constructor
    · rintro ⟨q,v,hq,hv,hs,rfl⟩
      exact ⟨_,⟨(q,⟨v,mem_closedBall_zero_iff.mpr hv⟩),⟨hq,hs⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨⟨q,v⟩,⟨hq,hv⟩,rfl⟩,rfl⟩
      exact ⟨q,v.1,hq,mem_closedBall_zero_iff.mp v.2,hv,rfl⟩
  rw [hEq]
  have hsub : F '' (A ×ˢ B) ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨q,v⟩,⟨hq,hv⟩,rfl⟩
    refine ⟨(q,v),⟨?_,trivial⟩,rfl⟩
    change (1 / 16 : ℝ) ≤ _
    change (1 : ℝ) ≤ _ at hq
    linarith
  exact ((hA.isCompact.prod hB.isCompact).image hF).image_of_continuousOn
    ((S.contMDiffOn_torusMap j).continuousOn.mono (hsub.trans (S.torus_subset_dom j)))

/-- No open sector point can lie in the weakly closed sector of the
other terminal on the same torus; different tori use actual pairwise
disjointness of torus maps. -/
theorem swarm_terminalSector_disjoint_other_closed (S : SmoothModelSurfaceStage4D b)
    (j l : Fin S.toThickened.genus) (f a : TorusFactor)
    (hne : j ≠ l ∨ f ≠ a) :
    Disjoint (swarmTerminalSector S j f false) (swarmTerminalSector S l a true) := by
  by_cases hj : j = l
  · subst l
    have hf : f ≠ a := hne.resolve_left (fun h => h rfl)
    rw [Set.disjoint_left]
    rintro _ ⟨q,v,hq,hv,hs,rfl⟩ ⟨q',v',hq',hv',hs',he⟩
    have hqM : torusThickMap q.1.1 q.2.1 v ∈ modelPuncturedTorus4D :=
      ⟨(q,⟨v,mem_closedBall_zero_iff.mpr hv⟩),⟨by change (1 / 16 : ℝ) ≤ _; simp only [Bool.false_eq_true, ↓reduceIte] at hq hq'; linarith, trivial⟩,rfl⟩
    have hqM' : torusThickMap q'.1.1 q'.2.1 v' ∈ modelPuncturedTorus4D :=
      ⟨(q',⟨v',mem_closedBall_zero_iff.mpr hv'⟩),⟨by change (1 / 16 : ℝ) ≤ _; simp only [Bool.false_eq_true, ↓reduceIte] at hq hq'; linarith, trivial⟩,rfl⟩
    have hvEq := (torusThickMap_inj_EC
      (mem_sphere_zero_iff_norm.mp q.1.2) (mem_sphere_zero_iff_norm.mp q.2.2) hv
      (mem_sphere_zero_iff_norm.mp q'.1.2) (mem_sphere_zero_iff_norm.mp q'.2.2) hv'
      (S.injOn_torus j hqM hqM' he)).2.2
    subst v'
    cases f <;> cases a <;> simp_all <;> linarith
  · exact (S.torus_pw_disjoint hj).mono
      (swarm_terminalSector_sub_torus S j f false)
      (swarm_terminalSector_sub_torus S l a true)

theorem swarm_terminalSector_disjoint_base (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (f : TorusFactor) :
    Disjoint (swarmTerminalSector S j f false)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q,v,hq,hv,_,rfl⟩ hb
  exact baseMap_disj_torusMap_far_EC S j hb (by change (1 / 16 : ℝ) ≤ _; simp only [Bool.false_eq_true, ↓reduceIte] at hq; linarith) hq hv rfl

theorem swarm_terminalSector_sub_thickening (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (f : TorusFactor) (closed : Bool) :
    swarmTerminalSector S j f closed ⊆ S.toThickened.thickening := by
  intro y hy
  rw [S.thickening_eq]
  exact Or.inr (mem_iUnion.mpr ⟨j,swarm_terminalSector_sub_torus S j f closed hy⟩)

/-- The full old attaching region belongs to the appropriate weakly
closed signed torus sector, including its normal fibers. -/
theorem swarm_basis_sub_terminalSector (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (f : TorusFactor) :
    range (match f with
      | .first => S.toThickened.basisA j
      | .second => S.toThickened.basisB j).map ⊆ swarmTerminalSector S j f true := by
  rintro _ ⟨qa,rfl⟩
  have hqa_norm_cr : 1 < ‖rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0‖ := by
    have hv0 : |qa.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le qa.1.2.1 0).trans (mem_closedBall_zero_iff.mp qa.1.2.2)
    have hlt : |(1 / 8 : ℝ) * qa.1.2.1 0| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith [Real.pi_gt_three]
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * qa.1.2.1 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    have hcoord : (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0) 0 < -1 := by
      simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero]; linarith
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at hle; linarith
  cases f
  · let q : BoundaryS1 × BoundaryS1 :=
      (⟨qa.1.1.1,qa.2⟩,⟨rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩)
    let v := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusBaseE0
    refine ⟨q,v,?_,?_,?_,S.basisA_eq j qa⟩
    · change 1 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
      have h : 1 < ‖q.2.1 - torusBaseE0‖ := hqa_norm_cr
      nlinarith [sq_nonneg ‖q.1.1 - torusBaseE0‖]
    · dsimp [v]; rw [norm_rotAngle2D,norm_torusBaseE0]
    · exact (torusBasisAMap_v0_pos_EC qa).le
  · let q : BoundaryS1 × BoundaryS1 :=
      (⟨rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩,⟨qa.1.1.1,qa.2⟩)
    let v := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusAntiE0
    refine ⟨q,v,?_,?_,?_,S.basisB_eq j qa⟩
    · change 1 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
      have h : 1 < ‖q.1.1 - torusBaseE0‖ := hqa_norm_cr
      nlinarith [sq_nonneg ‖q.2.1 - torusBaseE0‖]
    · dsimp [v]; rw [norm_rotAngle2D,norm_torusAntiE0]
    · exact (torusBasisBMap_v0_neg_EC qa).le

/-- A disk's full framing range is covered by its open-base image
and the full prescribed attaching region. -/
theorem swarm_cap_frame_sub_open_union_boundary {b' : FramedDiskBoundary M K}
    (D : CInfFramedDisc b') :
    range D.framing ⊆
      D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ range b'.map := by
  rintro _ ⟨p,rfl⟩
  by_cases h : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p,mem_ball_zero_iff.mpr h,rfl⟩
  · have he : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt h)
    exact Or.inr ⟨⟨p,mem_sphere_zero_iff_norm.mpr he⟩,(D.agrees_boundary _).symm⟩

/-- General closure-separation argument: no smallness of normal widths
is needed once each open core is classified in a signed half-sector and
the closed sector contains the original attaching boundary. -/
theorem swarm_cap_envelopes_disjoint_closure
    {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    {I₁ I₂ A₁ A₂ B₁ B₂ Body : Set M}
    (hI₁ : I₁ ⊆ D₁.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ A₁)
    (hI₂ : I₂ ⊆ D₂.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ A₂)
    (hA₁ : A₁ ⊆ B₁) (hA₂ : A₂ ⊆ B₂)
    (hB₁ : B₁ ⊆ Body) (hB₂ : B₂ ⊆ Body)
    (hB₂c : IsClosed B₂) (hbd₂ : range b₂.map ⊆ B₂)
    (hframe : Disjoint (range D₁.framing) (range D₂.framing))
    (hopen₁ : Disjoint (D₁.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Body)
    (hopen₂ : Disjoint (D₂.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Body)
    (hAB : Disjoint A₁ B₂) :
    Disjoint I₁ (closure I₂) := by
  have hI₂cl : closure I₂ ⊆ range D₂.framing ∪ B₂ :=
    closure_minimal (hI₂.trans (union_subset_union (image_subset_range _ _) hA₂))
      ((isCompact_range D₂.framing.continuous).isClosed.union hB₂c)
  refine (disjoint_union_left.mpr ⟨?_,?_⟩).mono hI₁ hI₂cl
  · exact disjoint_union_right.mpr
      ⟨hframe.mono_left (image_subset_range _ _),hopen₁.mono_right hB₂⟩
  · apply disjoint_union_right.mpr
    refine ⟨?_,hAB⟩
    exact (disjoint_union_right.mpr
      ⟨(hopen₂.mono_right (hA₁.trans hB₁)).symm,hAB.mono_right hbd₂⟩).mono_right
      (swarm_cap_frame_sub_open_union_boundary D₂)

end Sectors
#print axioms swarm_terminalSector_sub_thickening
#print axioms swarm_basis_sub_terminalSector
#print axioms swarm_cap_frame_sub_open_union_boundary
#print axioms swarm_cap_envelopes_disjoint_closure
#print axioms swarm_terminalSector_sub_torus
#print axioms swarm_terminalSector_strict_sub_closed
#print axioms swarm_terminalSector_closed_compact
#print axioms swarm_terminalSector_disjoint_other_closed
#print axioms swarm_terminalSector_disjoint_base

end Poincare4DModern.Core
