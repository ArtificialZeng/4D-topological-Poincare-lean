import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_HandleBalance4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators


/-! ## Section 4 — Balanced Asymmetric Surface-Stage Contraction (`asymmetricContractSurfaceStageA_balanced`) -/

section AsymmetricSurfaceStageBalanced

/-- Helper: `SmoothCap4D.radZoom` preserves exact zero ordered double-point sign sum. -/
private lemma SmoothCap4D.radZoom_orderedDP_sum_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a)
    (hfin : (orderedDPSet4D (discCoreMap4D C.disc)).Finite)
    (hsum : ∑ q ∈ hfin.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) q.1 q.2 = 0) :
    ∃ hfin' : (orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc)).Finite,
      ∑ q ∈ hfin'.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D (C.radZoom ha).disc) (discCoreMap4D (C.radZoom ha).disc) q.1 q.2 = 0 := by
  classical
  have hprops := C.radZoom_core_props orient ha
  have hdom : ∀ x : Euc2, ‖x‖ ≤ 1 → (a - 1) * ‖x‖ ^ 2 < a := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith
  let e : orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc) ≃ orderedDPSet4D (discCoreMap4D C.disc) :=
    { toFun := fun p => ⟨(radZoom2D a p.1.1, radZoom2D a p.1.2),
        mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha _).mpr (mem_closedBall_zero_iff.mp p.2.1)),
        mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha _).mpr (mem_closedBall_zero_iff.mp p.2.2.1)),
        fun h => p.2.2.2.1 (by have := congrArg (radZoomInv2D a) h; rwa [radZoom2D_leftInv ha, radZoom2D_leftInv ha] at this),
        by rw [← hprops.1 p.1.1, ← hprops.1 p.1.2]; exact p.2.2.2.2⟩
      invFun := fun q => ⟨(radZoomInv2D a q.1.1, radZoomInv2D a q.1.2),
        mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha _).mp
          (by rw [radZoom2D_rightInv ha (hdom q.1.1 (mem_closedBall_zero_iff.mp q.2.1))]; exact mem_closedBall_zero_iff.mp q.2.1)),
        mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha _).mp
          (by rw [radZoom2D_rightInv ha (hdom q.1.2 (mem_closedBall_zero_iff.mp q.2.2.1))]; exact mem_closedBall_zero_iff.mp q.2.2.1)),
        fun h => q.2.2.2.1 (by
          have := congrArg (radZoom2D a) h
          rwa [radZoom2D_rightInv ha (hdom q.1.1 (mem_closedBall_zero_iff.mp q.2.1)),
            radZoom2D_rightInv ha (hdom q.1.2 (mem_closedBall_zero_iff.mp q.2.2.1))] at this),
        by rw [hprops.1, hprops.1, radZoom2D_rightInv ha (hdom q.1.1 (mem_closedBall_zero_iff.mp q.2.1)),
            radZoom2D_rightInv ha (hdom q.1.2 (mem_closedBall_zero_iff.mp q.2.2.1))]; exact q.2.2.2.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (radZoom2D_leftInv ha _) (radZoom2D_leftInv ha _))
      right_inv := fun q => Subtype.ext (Prod.ext
        (radZoom2D_rightInv ha (hdom q.1.1 (mem_closedBall_zero_iff.mp q.2.1)))
        (radZoom2D_rightInv ha (hdom q.1.2 (mem_closedBall_zero_iff.mp q.2.2.1)))) }
  let _ : Fintype (orderedDPSet4D (discCoreMap4D C.disc)) := hfin.fintype
  have hfin' : (orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  let _ : Fintype (orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc)) := hfin'.fintype
  refine ⟨hfin', ?_⟩
  have hs1 : ∑ q ∈ hfin'.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D (C.radZoom ha).disc) (discCoreMap4D (C.radZoom ha).disc) q.1 q.2 =
      ∑ q : orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc),
        manifoldTransverseSign4D orient (discCoreMap4D (C.radZoom ha).disc) (discCoreMap4D (C.radZoom ha).disc) q.1.1 q.1.2 := by
    rw [← Finset.sum_coe_sort hfin'.toFinset]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun x => hfin'.mem_toFinset) (fun _ => by simp) (fun _ _ => rfl)
  have hs2 : ∑ q ∈ hfin.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) q.1 q.2 =
      ∑ q : orderedDPSet4D (discCoreMap4D C.disc),
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) q.1.1 q.1.2 := by
    rw [← Finset.sum_coe_sort hfin.toFinset]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun x => hfin.mem_toFinset) (fun _ => by simp) (fun _ _ => rfl)
  rw [hs1, ← hsum, hs2]
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have hcore_eq : (C.radZoom ha).disc.core ⟨p.1.1, p.2.1⟩ = (C.radZoom ha).disc.core ⟨p.1.2, p.2.2.1⟩ := by
    change (C.radZoom ha).disc.framing (⟨p.1.1, p.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
      (C.radZoom ha).disc.framing (⟨p.1.2, p.2.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← (C.radZoom ha).disc.extMap_eq, ← (C.radZoom ha).disc.extMap_eq]; exact p.2.2.2.2
  exact hprops.2 ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩ hcore_eq

/-- Abstract bijectivity for a labeled disjoint union of affine disk
charts.  The labels are recovered from disjoint holes, not from expanding
choice terms or proof fields of the gluing map. -/
private theorem asym_sigma_bijective
    {J : Type} {Z : Set (Euc2 × Euc2)}
    (T : J → Set (Euc2 × Euc2))
    (f g : J → Euc2 → Euc2)
    (H : J → Euc2 → Prop)
    (mapOut : (Σ j, T j) → Z)
    (hg : ∀ j u, f j (g j u) = u)
    (hval : ∀ j (p : T j), (mapOut ⟨j,p⟩).1 = (g j p.1.1, g j p.1.2))
    (hH : ∀ j (p : T j), H j (g j p.1.1))
    (huniq : ∀ j l u, H j u → H l u → j = l)
    (hcover : ∀ z : Z, ∃ (j : J) (p : T j), z.1 = (g j p.1.1, g j p.1.2)) :
    Function.Bijective mapOut := by
  constructor
  · rintro ⟨j,p⟩ ⟨l,q⟩ h
    have he := (hval j p).symm.trans ((congrArg Subtype.val h).trans (hval l q))
    have h1 : g j p.1.1 = g l q.1.1 := congrArg Prod.fst he
    have hjl : j = l := huniq j l _ (hH j p) (h1.symm ▸ hH l q)
    subst l
    have hpq : p = q := by
      apply Subtype.ext
      apply Prod.ext
      · exact (hg j _).symm.trans ((congrArg (f j) h1).trans (hg j _))
      · exact (hg j _).symm.trans ((congrArg (f j) (congrArg Prod.snd he)).trans (hg j _))
    exact congrArg (Sigma.mk j) hpq
  · intro z
    obtain ⟨j,p,hp⟩ := hcover z
    exact ⟨⟨j,p⟩,Subtype.ext ((hval j p).trans hp.symm)⟩

set_option maxHeartbeats 3200000 in
/-- **Balanced Smooth Asymmetric Surface-Stage Contraction along the A-Side
(`asymmetricContractSurfaceStageA_balanced`)**:
Upgrades `asymmetricContractSurfaceStageA` with exact algebraic balance
(`discSelfInterSignSum orient C.disc = 0`), transversality, finiteness, and triple-freeness
whenever the input `A`-caps `C_A j` are pairwise disjoint, transverse, finite, and triple-free! -/
theorem asymmetricContractSurfaceStageA_balanced
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (hCA_pw : Pairwise fun j l : Fin S.toThickened.genus =>
      Disjoint (Set.range (C_A j).disc.framing) (Set.range (C_A l).disc.framing))
    (hCA_transv : ∀ (j : Fin S.toThickened.genus) (x y : ClosedD2), x ≠ y →
      (C_A j).disc.core x = (C_A j).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (C_A j).disc) (discCoreMap4D (C_A j).disc) x.1 y.1 ≠ 0)
    (hCA_fin : ∀ j : Fin S.toThickened.genus,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_A j).disc.core p.1 = (C_A j).disc.core p.2}.Finite)
    (hCA_nt : ∀ (j : Fin S.toThickened.genus) (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (C_A j).disc.core x = (C_A j).disc.core y → (C_A j).disc.core x ≠ (C_A j).disc.core z)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        S.toThickened.thickening ∪ (⋃ j : Fin S.toThickened.genus, Set.range (C_A j).disc.framing) ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb ∧
      (∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z) ∧
      discSelfInterSignSum orient C.disc = 0 := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcomp_att : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hb_closed : IsClosed (Set.range b.map) := (isCompact_range b.isEmbedding.continuous).isClosed
  let V_nb : Set M := V_amb ∩ (Set.range b.map)ᶜ
  have hVnb_open : IsOpen V_nb := hVamb_open.inter hb_closed.isOpen_compl
  have hVnb_K : Disjoint V_nb K := hVamb_K.mono_left inter_subset_left
  have hVnb_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_nb := fun j y hy =>
    ⟨hVamb_tor j hy, Set.disjoint_left.mp (torusMap_disjoint_bdy S j) hy⟩
  -- Step 1: Separate the `g` pairwise disjoint compact handle packages `K_j` by pairwise disjoint open sets `U_sep j`!
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))
  let K_j : Fin g → Set M := fun j => (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range (C_A j).disc.framing
  have hKj_cpt : ∀ j : Fin g, IsCompact (K_j j) := fun j =>
    (htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))).union
      (isCompact_range (C_A j).disc.framing.continuous)
  have hKj_pw : Pairwise fun j l : Fin g => Disjoint (K_j j) (K_j l) := by
    intro j l hjl
    have hCA_disj_tor : ∀ (a b' : Fin g), a ≠ b' →
        Disjoint (Set.range (C_A a).disc.framing) (S.torusMap b' '' modelPuncturedTorus4D) := fun a b' hab => by
      rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyT
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp (hCA_disj a) ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
          (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨b', hyT⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A a).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Set.disjoint_left.mp (S.torus_pw_disjoint hab)
          ((S.basisA_subset_bdry a ⟨_, hmem.symm⟩).1) hyT
    exact (Disjoint.union_left (S.torus_pw_disjoint hjl) (hCA_disj_tor j l hjl)).union_right
      (Disjoint.union_left (hCA_disj_tor l j hjl.symm).symm (hCA_pw hjl))
  obtain ⟨U_sep, hUsep_open, hKj_sub_Usep, _, hUsep_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact K_j Set.univ isOpen_univ hKj_cpt (fun _ => subset_univ _) hKj_pw
  let V_j : Fin g → Set M := fun j => V_nb ∩ U_sep j
  have hVj_open : ∀ j : Fin g, IsOpen (V_j j) := fun j => hVnb_open.inter (hUsep_open j)
  have hVj_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_j j := fun j y hy =>
    ⟨hVnb_tor j hy, hKj_sub_Usep j (Or.inl hy)⟩
  have hVj_K : ∀ j : Fin g, Disjoint (V_j j) K := fun j => hVnb_K.mono_left inter_subset_left
  have hVj_pw : Pairwise fun j l : Fin g => Disjoint (V_j j) (V_j l) := fun j l hjl =>
    (hUsep_pw hjl).mono inter_subset_right inter_subset_right
  -- Step 2: Construct puncture seam boundaries `b_seam j` and balanced collar-injective handle caps `D_h j`!
  have hps_base : ∀ (j : Fin g) (p : attachingRegion),
      punctureSeamMap g hg j p ∈ puncturedDiscBase g hg := fun j p k => by
    have hdist : ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ = punctureRadius g := by
      simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    by_cases hkj : k = j
    · subst hkj; exact le_of_eq hdist.symm
    · have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hne_val : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
      have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hcoord : |(punctureCenter g k - punctureCenter g j) 0| ≤ ‖punctureCenter g k - punctureCenter g j‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
      have hsub0 : (punctureCenter g k - punctureCenter g j) 0 = ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
        simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
      rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
      have h1 : 1 / (4 * (g : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (g : ℝ)) :=
        div_le_div_of_nonneg_right hdiff_ge (by positivity)
      have h2 : 2 * punctureRadius g < 1 / (4 * (g : ℝ)) := by
        unfold punctureRadius
        rw [show (2 : ℝ) * (1 / (16 * (g : ℝ))) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have htri : ‖punctureCenter g k - punctureCenter g j‖ ≤
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g k‖ +
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ := by
        rw [show punctureCenter g k - punctureCenter g j =
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g j) -
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      linarith
  have hmk_seam : ∀ j : Fin g, ∃ b_j : FramedDiskBoundary M K,
      ∀ p : attachingRegion,
        b_j.map p = S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1)) := fun j => by
    have haff : ∀ p : attachingRegion,
        affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
          handleToEuc4 (punctureSeamMap g hg j p) := fun p => by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcont : Continuous (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) :=
      (S.contMDiffOn_baseMap).continuousOn.comp_continuous
        ((contDiff_affDisc4D _ _).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
        fun p => by rw [haff p]; exact S.base_subset_dom ⟨_, hps_base j p, rfl⟩
    have hinj : Function.Injective (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) := fun p₁ p₂ hEq => by
      dsimp only at hEq; rw [haff p₁, haff p₂] at hEq
      have h1 := S.injOn_base ⟨_, hps_base j p₁, rfl⟩ ⟨_, hps_base j p₂, rfl⟩ hEq
      have h2 := isEmbedding_handleToEuc4.injective h1
      have h3 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) h2
      have h4 := congrArg Prod.snd h2
      dsimp only [punctureSeamMap] at h3 h4
      have hu : p₁.1.1.1 = p₂.1.1.1 := smul_right_injective Euc2 (punctureRadius_pos hg).ne' (add_left_cancel h3)
      exact Subtype.ext (Prod.ext (Subtype.ext hu) h4)
    refine ⟨{ map := fun p => S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))
              isEmbedding := (hcont.isClosedEmbedding hinj).isEmbedding
              disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
                rintro _ ⟨p, rfl⟩; dsimp only; rw [haff p, S.thickening_eq]
                exact Or.inl ⟨_, ⟨_, hps_base j p, rfl⟩, rfl⟩) }, fun _ => rfl⟩
  choose b_seam hb_seam using hmk_seam
  have hcontract_j : ∀ j : Fin g, ∃ D : SmoothCap4D (b_seam j),
      Set.range D.disc.framing ⊆ (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range (C_A j).disc.framing ∪ V_j j ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∧
      (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → D.disc.framing p = D.disc.framing q → p = q) ∧
      (∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z) ∧
      (∃ hfin_ord : (orderedDPSet4D (discCoreMap4D D.disc)).Finite,
        ∑ q ∈ hfin_ord.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) q.1 q.2 = 0) := fun j => by
    obtain ⟨D₀, hD0_rng, hD0_disj, hD0_transv, hD0_fin, hD0_nt, hfin0, hsum0⟩ :=
      contractPuncturedTorusA_balanced orient S j (C_A j) (hCA_disj j) (hCA_transv j) (hCA_fin j) (hCA_nt j)
        (b_seam j) (hb_seam j) (V_j j) (hVj_open j) (hVj_tor j) (hVj_K j)
    obtain ⟨a_j, ha_j, hcol_j, htr_j, hfin_j, hnt_j⟩ := D₀.exists_collar_inj_half orient hD0_transv hD0_fin hD0_nt
    obtain ⟨hfin_ord_j, hsum_j⟩ := D₀.radZoom_orderedDP_sum_zero orient ha_j hfin0 hsum0
    refine ⟨D₀.radZoom ha_j, ?_, ?_, hcol_j, htr_j, hfin_j, hnt_j, hfin_ord_j, hsum_j⟩
    · rw [D₀.radZoom_range_eq ha_j]; exact hD0_rng
    · rw [D₀.radZoom_open_eq ha_j]; exact hD0_disj
  choose D_h hDh_rng hDh_disj hDh_col hDh_transv hDh_fin hDh_nt hDh_sum using hcontract_j
  -- Notice `Set.range (D_h j).disc.framing ⊆ U_sep j`, so all `D_h j` and `V_j j` are pairwise disjoint!
  have hDh_sub_Usep : ∀ j : Fin g, Set.range (D_h j).disc.framing ⊆ U_sep j := fun j y hy => by
    rcases hDh_rng j hy with (hT | hC) | hV
    · exact hKj_sub_Usep j (Or.inl hT)
    · exact hKj_sub_Usep j (Or.inr hC)
    · exact hV.2
  have hDh_pw : Pairwise fun j l : Fin g =>
      Disjoint (Set.range (D_h j).disc.framing) (Set.range (D_h l).disc.framing) := fun j l hjl =>
    (hUsep_pw hjl).mono (hDh_sub_Usep j) (hDh_sub_Usep l)
  have hVj_disj_other : ∀ j l : Fin g, j ≠ l → Disjoint (V_j j) (Set.range (D_h l).disc.framing) := fun j l hjl =>
    (hUsep_pw hjl).mono inter_subset_right (hDh_sub_Usep l)
  -- Step 3: Glue all `g` handle caps `D_h j` into `S.baseMap` via `glueCapsIntoPuncturedBase4D_exact`!
  have hcr_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 := fun j => by
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg j; linarith
  have hcr_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne_val : (j₁.1 : ℕ) ≠ j₂.1 := fun h => hne (Fin.ext h)
    have hdiff_ge : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hcoord : |(punctureCenter g j₁ - punctureCenter g j₂) 0| ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
    have hsub0 : (punctureCenter g j₁ - punctureCenter g j₂) 0 = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (4 * (g : ℝ)) := by
      simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
    rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
    have h1 : 1 / (4 * (g : ℝ)) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| / (4 * (g : ℝ)) :=
      div_le_div_of_nonneg_right hdiff_ge (by positivity)
    have h2 : punctureRadius g + punctureRadius g < 1 / (4 * (g : ℝ)) := by
      unfold punctureRadius
      rw [show (1 / (16 * (g : ℝ))) + 1 / (16 * (g : ℝ)) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hVj_seam : ∀ j : Fin g, Set.range (b_seam j).map ⊆ V_j j := fun j => by
    rintro _ ⟨p, rfl⟩; rw [hb_seam j p]
    have haff : affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
        handleToEuc4 (punctureSeamMap g hg j p) := by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [haff, S.seam_glue j p]
    apply hVj_tor j
    exact ⟨_, ⟨((S.seamParam j ⟨p.1.1.1, p.2⟩).1, p.1.2), ⟨le_of_eq (S.seamParam j ⟨p.1.1.1, p.2⟩).2.symm, mem_univ _⟩, rfl⟩, rfl⟩
  have hbase_K : Disjoint (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) K :=
    S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact subset_union_left)
  obtain ⟨C, ε_col, hε_pos, hε_in, hC_far, hC_rng, hC_core_ev, hC_noncore_inj⟩ :=
    glueCapsIntoPuncturedBase4D_exact (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => punctureRadius_pos hg) hcr_in hcr_disj
      S.baseMap S.baseOpenDom S.isOpen_baseOpenDom S.contMDiffOn_baseMap S.bij_fderiv_baseMap
      S.base_subset_dom S.injOn_base hbase_K S.agrees_b
      b_seam hb_seam D_h hDh_disj hDh_col
      (fun j l hjl => (hDh_pw hjl).mono_left (Set.image_subset_range _ _))
      V_j hVj_open hVj_seam hVj_K hVj_pw hVj_disj_other
  -- Step 4: Range, open interior, and outer collar properties of `C`:
  have hC_rng' : Set.range C.disc.framing ⊆
      S.toThickened.thickening ∪ (⋃ j : Fin g, Set.range (C_A j).disc.framing) ∪ V_amb := by
    intro y hy
    rcases hC_rng hy with (hB | hD) | hV
    · exact Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inl hB))
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      rcases hDh_rng j hj with (hT | hCA) | hVi
      · exact Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCA⟩))
      · exact Or.inr hVi.1.1
    · rcases mem_iUnion.mp hV with ⟨j, hj⟩; exact Or.inr hj.1.1
  have hC_open' : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.toThickened.thickening \ Set.range b.map) ∪
        (⋃ j : Fin g, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ V_amb := by
    intro y hy
    have hy_nb : y ∉ Set.range b.map := Set.disjoint_left.mp C.open_disj_bdy hy
    have hy_rng : y ∈ Set.range C.disc.framing := by rcases hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hC_rng' hy_rng with (hTh | hCA) | hV
    · exact Or.inl (Or.inl ⟨hTh, hy_nb⟩)
    · rcases mem_iUnion.mp hCA with ⟨j, ⟨p, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor j ((S.basisA_subset_bdry j ⟨_, hmem.symm⟩).1))
    · exact Or.inr hV
  let sR : Finset ℝ := Finset.univ.image fun j : Fin g => ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g
  have hsR_ne : sR.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let r_col : ℝ := sR.max' hsR_ne
  have hrcol_lt : r_col < 1 := by
    dsimp only [r_col]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hε_in j
  -- Step 5: Exact disjoint-union decomposition of `orderedDPSet4D (discCoreMap4D C.disc)` over `j : Fin g`!
  let cj := punctureCenter g
  let rj := punctureRadius g
  have hrj_pos : 0 < rj := punctureRadius_pos hg
  have hhole_uniq : ∀ (j l : Fin g) (u : Euc2), ‖u - cj j‖ < (1 / 2) * rj → ‖u - cj l‖ < (1 / 2) * rj → j = l := by
    intro j l u hj hl
    by_contra hne
    have hsep := hcr_disj hne
    have htri : ‖cj j - cj l‖ ≤ ‖u - cj j‖ + ‖u - cj l‖ := by
      rw [show cj j - cj l = (u - cj l) - (u - cj j) by abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    linarith
  have hC_core_germ : ∀ (j : Fin g) (u : Euc2), ‖u - cj j‖ < (1 / 2) * rj →
      discCoreMap4D C.disc =ᶠ[𝓝 u] fun x => discCoreMap4D (D_h j).disc (rj⁻¹ • (x - cj j)) := fun j u hu => by
    have h4 := hC_core_ev j (euc2ProdToEuc4 (u, 0))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
    have hcont : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    refine (h4.comp_tendsto hcont.continuousAt.tendsto).mono fun x hx => ?_
    simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hx
  have hDh_dp_lt_half : ∀ (j : Fin g) (p : orderedDPSet4D (discCoreMap4D (D_h j).disc)),
      ‖p.1.1‖ < 1 / 2 ∧ ‖p.1.2‖ < 1 / 2 := fun j p => by
    let q₁ : StandardHandle := (⟨p.1.1, p.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let q₂ : StandardHandle := (⟨p.1.2, p.2.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hqEq : (D_h j).disc.framing q₁ = (D_h j).disc.framing q₂ := by
      rw [← (D_h j).disc.extMap_eq, ← (D_h j).disc.extMap_eq]; exact p.2.2.2.2
    constructor
    · by_contra hge
      exact p.2.2.2.1 (congrArg (fun q : StandardHandle => (q.1 : Euc2)) (hDh_col j q₁ q₂ (not_lt.mp hge) hqEq))
    · by_contra hge
      exact p.2.2.2.1 (congrArg (fun q : StandardHandle => (q.1 : Euc2)) (hDh_col j q₂ q₁ (not_lt.mp hge) hqEq.symm)).symm
  have hC_dp_classify : ∀ (u₁ u₂ : Euc2), u₁ ∈ ClosedD2 → u₂ ∈ ClosedD2 → u₁ ≠ u₂ →
      discCoreMap4D C.disc u₁ = discCoreMap4D C.disc u₂ →
      ∃ j : Fin g, ‖u₁ - cj j‖ < (1 / 2) * rj ∧ ‖u₂ - cj j‖ < (1 / 2) * rj ∧
        (rj⁻¹ • (u₁ - cj j), rj⁻¹ • (u₂ - cj j)) ∈ orderedDPSet4D (discCoreMap4D (D_h j).disc) := by
    intro u₁ u₂ hu₁ hu₂ hne hEq
    let p₁ : StandardHandle := (⟨u₁, hu₁⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p₂ : StandardHandle := (⟨u₂, hu₂⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpEq : C.disc.framing p₁ = C.disc.framing p₂ := by
      rw [← C.disc.extMap_eq, ← C.disc.extMap_eq]; exact hEq
    have hj1_ex : ∃ j₁ : Fin g, ‖u₁ - cj j₁‖ < (1 / 2) * rj := by
      by_contra hno; push Not at hno
      exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) (hC_noncore_inj p₁ p₂ hno hpEq))
    have hj2_ex : ∃ j₂ : Fin g, ‖u₂ - cj j₂‖ < (1 / 2) * rj := by
      by_contra hno; push Not at hno
      exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) (hC_noncore_inj p₂ p₁ hno hpEq.symm)).symm
    obtain ⟨j₁, hj1⟩ := hj1_ex
    obtain ⟨j₂, hj2⟩ := hj2_ex
    have hv1 := (hC_core_germ j₁ u₁ hj1).self_of_nhds
    have hv2 := (hC_core_germ j₂ u₂ hj2).self_of_nhds
    have hn1 : ‖rj⁻¹ • (u₁ - cj j₁)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrj_pos, inv_mul_lt_iff₀ hrj_pos]; linarith
    have hn2 : ‖rj⁻¹ • (u₂ - cj j₂)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrj_pos, inv_mul_lt_iff₀ hrj_pos]; linarith
    have hj_eq : j₁ = j₂ := by
      by_contra hjl
      let q₁ : StandardHandle := (⟨rj⁻¹ • (u₁ - cj j₁), mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      let q₂ : StandardHandle := (⟨rj⁻¹ • (u₂ - cj j₂), mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hqEq : (D_h j₁).disc.framing q₁ = (D_h j₂).disc.framing q₂ := by
        rw [← (D_h j₁).disc.extMap_eq, ← (D_h j₂).disc.extMap_eq]
        exact hv1.symm.trans (hEq.trans hv2)
      exact Set.disjoint_left.mp (hDh_pw hjl) ⟨q₁, rfl⟩ ⟨q₂, hqEq.symm⟩
    subst hj_eq
    refine ⟨j₁, hj1, hj2, mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith),
      fun h => hne (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hrj_pos.ne') h)),
      hv1.symm.trans (hEq.trans hv2)⟩
  let toSum : (Σ j : Fin g, orderedDPSet4D (discCoreMap4D (D_h j).disc)) →
      orderedDPSet4D (discCoreMap4D C.disc) := fun ⟨j, p⟩ =>
    let hlt := hDh_dp_lt_half j p
    let u₁ := cj j + rj • p.1.1
    let u₂ := cj j + rj • p.1.2
    have hd1 : ‖u₁ - cj j‖ < (1 / 2) * rj := by
      dsimp only [u₁]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrj_pos]; nlinarith
    have hd2 : ‖u₂ - cj j‖ < (1 / 2) * rj := by
      dsimp only [u₂]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrj_pos]; nlinarith
    have hu1 : ‖u₁‖ < 1 := by
      calc ‖u₁‖ = ‖cj j + (u₁ - cj j)‖ := by rw [add_sub_cancel]
        _ ≤ ‖cj j‖ + ‖u₁ - cj j‖ := norm_add_le _ _
        _ < ‖cj j‖ + rj := by linarith
        _ < 1 := hcr_in j
    have hu2 : ‖u₂‖ < 1 := by
      calc ‖u₂‖ = ‖cj j + (u₂ - cj j)‖ := by rw [add_sub_cancel]
        _ ≤ ‖cj j‖ + ‖u₂ - cj j‖ := norm_add_le _ _
        _ < ‖cj j‖ + rj := by linarith
        _ < 1 := hcr_in j
    ⟨(u₁, u₂), mem_closedBall_zero_iff.mpr hu1.le, mem_closedBall_zero_iff.mpr hu2.le,
      fun h => p.2.2.2.1 (smul_right_injective Euc2 hrj_pos.ne' (add_left_cancel h)),
      by
        rw [(hC_core_germ j u₁ hd1).self_of_nhds, (hC_core_germ j u₂ hd2).self_of_nhds]
        simp only [u₁, u₂, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrj_pos.ne', one_smul]
        exact p.2.2.2.2⟩
  have htoBij : Function.Bijective toSum := by
    apply asym_sigma_bijective (fun j => orderedDPSet4D (discCoreMap4D (D_h j).disc))
      (fun j u => rj⁻¹ • (u - cj j)) (fun j u => cj j + rj • u)
      (fun j u => ‖u - cj j‖ < (1 / 2) * rj) toSum
    · intro j u
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrj_pos.ne', one_smul]
    · intro j p
      rfl
    · intro j p
      have hlt := hDh_dp_lt_half j p
      change ‖(cj j + rj • p.1.1) - cj j‖ < (1 / 2) * rj
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrj_pos]
      nlinarith
    · exact hhole_uniq
    · intro z
      obtain ⟨j,_,_,hp⟩ := hC_dp_classify z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      refine ⟨j,⟨_,hp⟩,Prod.ext ?_ ?_⟩ <;>
        change _ = cj j + rj • (rj⁻¹ • (_ - cj j)) <;>
        rw [smul_smul, mul_inv_cancel₀ hrj_pos.ne', one_smul, add_sub_cancel]
  let e_sum : (Σ j : Fin g, orderedDPSet4D (discCoreMap4D (D_h j).disc)) ≃ orderedDPSet4D (discCoreMap4D C.disc) :=
    Equiv.ofBijective toSum htoBij
  have hsign_sum : ∀ (j : Fin g) (p : orderedDPSet4D (discCoreMap4D (D_h j).disc)),
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc)
          (e_sum ⟨j, p⟩).1.1 (e_sum ⟨j, p⟩).1.2 =
        manifoldTransverseSign4D orient (discCoreMap4D (D_h j).disc) (discCoreMap4D (D_h j).disc) p.1.1 p.1.2 := by
    intro j p
    have hlt := hDh_dp_lt_half j p
    set u₁ := cj j + rj • p.1.1
    set u₂ := cj j + rj • p.1.2
    have hd1 : ‖u₁ - cj j‖ < (1 / 2) * rj := by
      dsimp only [u₁]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrj_pos]; nlinarith
    have hd2 : ‖u₂ - cj j‖ < (1 / 2) * rj := by
      dsimp only [u₂]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrj_pos]; nlinarith
    change manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u₁ u₂ = _
    rw [manifoldTransverseSign4D_congr_nhds orient (hC_core_germ j u₁ hd1) (hC_core_germ j u₂ hd2)]
    let aff : Euc2 → Euc2 := fun x => rj⁻¹ • (x - cj j)
    have haff_diff : ∀ x : Euc2, DifferentiableAt ℝ aff x := fun x =>
      ((differentiableAt_id).sub_const (cj j)).const_smul rj⁻¹
    have haff_det : ∀ x : Euc2, 0 < LinearMap.det (fderiv ℝ aff x).toLinearMap := fun x =>
      det_fderiv_affInv2D_pos (cj j) hrj_pos x
    have haff1 : aff u₁ = p.1.1 := by simp [aff, u₁, smul_smul, inv_mul_cancel₀ hrj_pos.ne']
    have haff2 : aff u₂ = p.1.2 := by simp [aff, u₂, smul_smul, inv_mul_cancel₀ hrj_pos.ne']
    have hD_diff : ∀ (m : M) (x : Euc2), discCoreMap4D (D_h j).disc x ∈ (chartAt Euc4 m).source →
        DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D (D_h j).disc) x := fun m x hm => by
      let e := chartAt Euc4 m
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D (D_h j).disc x) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt (e.open_source.mem_nhds hm)
      have hcm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (D_h j).disc) x :=
        (D_h j).disc.contMDiff_extMap.contMDiffAt.comp x
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp x hcm)).differentiableAt (by simp)
    have hEq_core : discCoreMap4D (D_h j).disc (aff u₁) = discCoreMap4D (D_h j).disc (aff u₂) := by
      rw [haff1, haff2]; exact p.2.2.2.2
    change manifoldTransverseSign4D orient (discCoreMap4D (D_h j).disc ∘ aff)
        (discCoreMap4D (D_h j).disc ∘ aff) u₁ u₂ = _
    rw [manifoldTransverseSign4D_comp_diffeo_left orient
      (hD_diff _ (aff u₁) (mem_chart_source Euc4 _)) (haff_diff u₁) (haff_det u₁).ne',
      ite_eq_left (haff_det u₁), one_mul]
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (hD_diff _ (aff u₂) (hEq_core ▸ mem_chart_source Euc4 _)) (haff_diff u₂) (haff_det u₂).ne',
      ite_eq_left (haff_det u₂), one_mul, haff1, haff2]
  have hfin_j_inst : ∀ j : Fin g, Fintype (orderedDPSet4D (discCoreMap4D (D_h j).disc)) :=
    fun j => (hDh_sum j).1.fintype
  have hfin_C_ord : (orderedDPSet4D (discCoreMap4D C.disc)).Finite := by
    let _ : ∀ j : Fin g, Fintype (orderedDPSet4D (discCoreMap4D (D_h j).disc)) := hfin_j_inst
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_sum)
  have hC_sum_zero : ∑ q ∈ hfin_C_ord.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) q.1 q.2 = 0 := by
    let _ : ∀ j : Fin g, Fintype (orderedDPSet4D (discCoreMap4D (D_h j).disc)) := hfin_j_inst
    let _ : Fintype (orderedDPSet4D (discCoreMap4D C.disc)) := hfin_C_ord.fintype
    have hsC : ∑ q ∈ hfin_C_ord.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) q.1 q.2 =
        ∑ q : orderedDPSet4D (discCoreMap4D C.disc),
          manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) q.1.1 q.1.2 := by
      rw [← Finset.sum_coe_sort hfin_C_ord.toFinset]
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun x => hfin_C_ord.mem_toFinset) (fun _ => by simp) (fun _ _ => rfl)
    rw [hsC, ← Equiv.sum_comp e_sum, Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc ∑ p : orderedDPSet4D (discCoreMap4D (D_h j).disc),
          manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc)
            (e_sum ⟨j, p⟩).1.1 (e_sum ⟨j, p⟩).1.2
        = ∑ p : orderedDPSet4D (discCoreMap4D (D_h j).disc),
          manifoldTransverseSign4D orient (discCoreMap4D (D_h j).disc) (discCoreMap4D (D_h j).disc) p.1.1 p.1.2 :=
          Finset.sum_congr rfl fun p _ => hsign_sum j p
      _ = ∑ q ∈ (hDh_sum j).1.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D (D_h j).disc) (discCoreMap4D (D_h j).disc) q.1 q.2 := by
          rw [← Finset.sum_coe_sort (hDh_sum j).1.toFinset]
          exact (Finset.sum_equiv (Equiv.subtypeEquivRight fun x => (hDh_sum j).1.mem_toFinset)
            (fun _ => by simp) (fun _ _ => rfl)).symm
      _ = 0 := (hDh_sum j).2
  refine ⟨C, r_col, hrcol_lt, fun p hp => hC_far p fun j => ?_, hC_rng', hC_open', ?_, ?_, ?_,
    discSelfInterSignSum_eq_zero_of_sum_zero orient C.disc hfin_C_ord hC_sum_zero⟩
  · have hle : ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g ≤ r_col :=
      Finset.le_max' sR _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have htri : ‖(p.1 : Euc2)‖ - ‖punctureCenter g j‖ ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ := norm_sub_norm_le _ _
    linarith
  · intro x y hxy hEq
    have hmem : (x.1, y.1) ∈ orderedDPSet4D (discCoreMap4D C.disc) := by
      refine ⟨x.2, y.2, fun h => hxy (Subtype.ext h), ?_⟩
      change C.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        C.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hEq
    obtain ⟨⟨j, p⟩, hpEq⟩ := e_sum.surjective ⟨(x.1, y.1), hmem⟩
    have hxEq : (e_sum ⟨j, p⟩).1.1 = x.1 := congrArg (fun z => z.1.1) hpEq
    have hyEq : (e_sum ⟨j, p⟩).1.2 = y.1 := congrArg (fun z => z.1.2) hpEq
    rw [← hxEq, ← hyEq, hsign_sum j p]
    refine hDh_transv j ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩ (fun h => p.2.2.2.1 (congrArg Subtype.val h)) ?_
    change (D_h j).disc.framing (⟨p.1.1, p.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
      (D_h j).disc.framing (⟨p.1.2, p.2.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← (D_h j).disc.extMap_eq, ← (D_h j).disc.extMap_eq]; exact p.2.2.2.2
  · refine hfin_C_ord.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) ?_ |>.subset ?_
    · intro p _ q _ h; exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
    · rintro ⟨x, y⟩ ⟨hxy, hEq⟩
      refine ⟨x.2, y.2, fun h => hxy (Subtype.ext h), ?_⟩
      change C.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        C.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hEq
  · intro x y z hxy hxz hyz hEq12 hEq13
    have h12_c : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by
      change C.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        C.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hEq12
    have h13_c : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc z.1 := by
      change C.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        C.disc.extMap (handleToEuc4 (z, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hEq13
    obtain ⟨j₁, hj1x, hj1y, hdp12⟩ := hC_dp_classify x.1 y.1 x.2 y.2 (fun h => hxy (Subtype.ext h)) h12_c
    obtain ⟨j₂, hj2x, hj2z, hdp13⟩ := hC_dp_classify x.1 z.1 x.2 z.2 (fun h => hxz (Subtype.ext h)) h13_c
    have hj_eq : j₂ = j₁ := hhole_uniq j₂ j₁ x.1 hj2x hj1x
    subst hj_eq
    let a : ClosedD2 := ⟨rj⁻¹ • (x.1 - cj j₂), hdp12.1⟩
    let b' : ClosedD2 := ⟨rj⁻¹ • (y.1 - cj j₂), hdp12.2.1⟩
    let c' : ClosedD2 := ⟨rj⁻¹ • (z.1 - cj j₂), hdp13.2.1⟩
    have hab : a ≠ b' := fun h => hxy (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hrj_pos.ne') (congrArg Subtype.val h))))
    have hac : a ≠ c' := fun h => hxz (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hrj_pos.ne') (congrArg Subtype.val h))))
    have hbc : b' ≠ c' := fun h => hyz (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hrj_pos.ne') (congrArg Subtype.val h))))
    have hc12 : (D_h j₂).disc.core a = (D_h j₂).disc.core b' := by
      change (D_h j₂).disc.framing (a, ⟨0, mem_closedBall_self zero_le_one⟩) =
        (D_h j₂).disc.framing (b', ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← (D_h j₂).disc.extMap_eq, ← (D_h j₂).disc.extMap_eq]; exact hdp12.2.2.2
    have hc13 : (D_h j₂).disc.core a = (D_h j₂).disc.core c' := by
      change (D_h j₂).disc.framing (a, ⟨0, mem_closedBall_self zero_le_one⟩) =
        (D_h j₂).disc.framing (c', ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← (D_h j₂).disc.extMap_eq, ← (D_h j₂).disc.extMap_eq]; exact hdp13.2.2.2
    exact hDh_nt j₂ a b' c' hab hac hbc hc12 hc13

/-- **Balanced Smooth Asymmetric Surface-Stage Contraction along the B-Side
(`asymmetricContractSurfaceStageB_balanced`)**:
Exact symmetric companion via `S.swapBasis`! -/
theorem asymmetricContractSurfaceStageB_balanced
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (hCB_pw : Pairwise fun j l : Fin S.toThickened.genus =>
      Disjoint (Set.range (C_B j).disc.framing) (Set.range (C_B l).disc.framing))
    (hCB_transv : ∀ (j : Fin S.toThickened.genus) (x y : ClosedD2), x ≠ y →
      (C_B j).disc.core x = (C_B j).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (C_B j).disc) (discCoreMap4D (C_B j).disc) x.1 y.1 ≠ 0)
    (hCB_fin : ∀ j : Fin S.toThickened.genus,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_B j).disc.core p.1 = (C_B j).disc.core p.2}.Finite)
    (hCB_nt : ∀ (j : Fin S.toThickened.genus) (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (C_B j).disc.core x = (C_B j).disc.core y → (C_B j).disc.core x ≠ (C_B j).disc.core z)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        S.toThickened.thickening ∪ (⋃ j : Fin S.toThickened.genus, Set.range (C_B j).disc.framing) ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb ∧
      (∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z) ∧
      discSelfInterSignSum orient C.disc = 0 :=
  asymmetricContractSurfaceStageA_balanced orient S.swapBasis C_B hCB_disj hCB_pw hCB_transv hCB_fin hCB_nt
    V_amb hVamb_open
    (fun j => by
      change (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorus4D ⊆ V_amb
      rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
      exact hVamb_tor j)
    hVamb_K

end AsymmetricSurfaceStageBalanced

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.asymmetricContractSurfaceStageA_balanced
#print axioms Poincare4DModern.Core.asymmetricContractSurfaceStageB_balanced
