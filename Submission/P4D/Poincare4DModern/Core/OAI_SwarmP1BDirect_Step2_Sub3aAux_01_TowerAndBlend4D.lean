import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub2Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — Sublemma 3a Aux 01: Tower Rest Support, Normal-Block Blending, and Global ExtMap Cap
(`OAI_SwarmP1BDirect_Step2_Sub3aAux_01_TowerAndBlend4D`)

Zero-overlap modular helper file for `P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist`:
1. **Tower rest support & `GoodTowerHits`**: `p1bStep2_extend_restSupport`, compactness,
   support cover, avoidance of `.second` generating circles (away from `(1, 1)`) and
   non-`.first` interior points, Stage-1 inclusion, and `p1bStep2_goodTowerHits_of_only_stage6_hits`.
2. **Annular normal-block blend to `circlePow w`**: `p1bStep2_blend_normalBlock_to_rotW`,
   unwinding `A(u)` directly to `l4Disk_complexMulCLM (circlePow w (radialDirection u))`
   via `l4Disk_smooth_isotopy_of_angleLift` on a smooth collar neighborhood.
3. **Global `extMap` → `SmoothCap4D`**: `p1bStep2_smoothCap_of_global_extMap`, scaling normal
   fibers by a small `ρ_th ∈ (0, 1]` to obtain regularity, collar embedding, `open_disj_bdy`,
   and room containment `range C.disc.framing ⊆ Ω_star`.

Zero `sorry`, zero `admit`, zero custom axioms, zero unsafe/partial, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Extended Tower Rest Support & `GoodTowerHits` -/

section TowerRestSupport

/-- Union of all non-terminal stage supports inside a tower `B`. -/
def p1bStep2_towerNonTerminalSupport : Tower → Set complexTwoSpace
  | .terminal _ => ∅
  | .attach r h => r.support ∪ ⋃ i : r.Outlet, p1bStep2_towerNonTerminalSupport (h i)

private lemma p1bStep2_towerNonTerminalSupport_isCompact (B : Tower) :
    IsCompact (p1bStep2_towerNonTerminalSupport B) := by
  induction B with
  | terminal _ => exact isCompact_empty
  | attach r h ih =>
    exact r.compact_support.union (isCompact_iUnion ih)

private lemma p1bStep2_towerNonTerminalSupport_sub_extend (B : Tower) (a : B.Terminal → Tower) :
    p1bStep2_towerNonTerminalSupport B ⊆ (B.extend a).support := by
  induction B with
  | terminal _ => exact empty_subset _
  | attach r h ih =>
    rw [p1bStep2_towerNonTerminalSupport, Tower.extend_extend]
    exact union_subset (Tower.stage _)
      (iUnion_subset fun i => (ih i (Tower.extensionAt a i)).trans
        (Tower.child_subset (Tower.extendedChild a) i))

private lemma p1bStep2_leaf_support_sub_extend (B : Tower) (a : B.Terminal → Tower)
    (s : B.Terminal) : (a s).support ⊆ (B.extend a).support := by
  induction B with
  | terminal _ => rcases s with ⟨⟩; exact Subset.rfl
  | attach r h ih =>
    rw [Tower.extend_extend]
    exact (ih s.1 (Tower.extensionAt a s.1) s.2).trans
      (Tower.child_subset (Tower.extendedChild a) s.1)

private lemma p1bStep2_extend_support_sub_nonTerm_union_leaves (B : Tower)
    (a : B.Terminal → Tower) :
    (B.extend a).support ⊆ p1bStep2_towerNonTerminalSupport B ∪ ⋃ s : B.Terminal, (a s).support := by
  induction B with
  | terminal _ =>
    rw [Tower.graft_leaf, p1bStep2_towerNonTerminalSupport, empty_union]
    exact subset_iUnion (fun s : Unit => (a s).support) ()
  | attach r h ih =>
    rw [Tower.extend_extend, Tower.support, p1bStep2_towerNonTerminalSupport]
    refine union_subset (subset_union_left.trans subset_union_left) (iUnion_subset fun i => ?_)
    refine (ih i (Tower.extensionAt a i)).trans (union_subset ?_ ?_)
    · exact (subset_iUnion (fun k => p1bStep2_towerNonTerminalSupport (h k)) i).trans
        (subset_union_right.trans subset_union_left)
    · exact iUnion_subset fun j =>
        (subset_iUnion (fun s : (Tower.attach r h).Terminal => (a s).support) ⟨i, j⟩).trans
          subset_union_right

private lemma p1bStep2_leaf_interior_sub_extend (B : Tower) (a : B.Terminal → Tower)
    (hAdm : (B.extend a).Admissible) (s : B.Terminal) :
    (a s).interiorSupport ⊆ (B.extend a).interiorSupport := by
  induction B with
  | terminal _ => rcases s with ⟨⟩; exact Subset.rfl
  | attach r h ih =>
    rw [Tower.extend_extend] at hAdm ⊢
    exact ((ih s.1 (Tower.extensionAt a s.1) (hAdm.sub s.1) s.2).trans (Tower.nostrict _)).trans
      (hAdm.inside s.1)

private lemma p1bStep2_leaf_interior_disj_nonTerm (B : Tower) (a : B.Terminal → Tower)
    (hAdm : (B.extend a).Admissible) (s : B.Terminal) :
    Disjoint (a s).interiorSupport (p1bStep2_towerNonTerminalSupport B) := by
  induction B with
  | terminal _ => exact Set.disjoint_empty _
  | attach r h ih =>
    rw [Tower.extend_extend] at hAdm
    rw [p1bStep2_towerNonTerminalSupport, disjoint_union_right, disjoint_iUnion_right]
    have hsub := p1bStep2_leaf_interior_sub_extend (h s.1) (Tower.extensionAt a s.1)
      (hAdm.sub s.1) s.2
    refine ⟨(hAdm.interior_disjoint s.1).mono_left hsub, fun k => ?_⟩
    by_cases hk : k = s.1
    · subst hk; exact ih s.1 (Tower.extensionAt a s.1) (hAdm.sub s.1) s.2
    · exact (hAdm.sibling_interior_disjoint (fun e => hk e.symm)).mono hsub
        (p1bStep2_towerNonTerminalSupport_sub_extend (h k) (Tower.extensionAt a k))

private lemma p1bStep2_leaf_interior_disj_other_leaf (B : Tower) (a : B.Terminal → Tower)
    (hAdm : (B.extend a).Admissible) {s s' : B.Terminal} (hne : s' ≠ s) :
    Disjoint (a s).interiorSupport (a s').support := by
  induction B with
  | terminal _ => rcases s with ⟨⟩; rcases s' with ⟨⟩; exact (hne rfl).elim
  | attach r h ih =>
    rw [Tower.extend_extend] at hAdm
    by_cases hk : s'.1 = s.1
    · rcases s with ⟨i, j⟩; rcases s' with ⟨i', j'⟩
      dsimp only at hk; subst i'
      exact ih i (Tower.extensionAt a i) (hAdm.sub i) (fun e => hne (congrArg (Sigma.mk i) e))
    · exact (hAdm.sibling_interior_disjoint (fun e => hk e.symm)).mono
        (p1bStep2_leaf_interior_sub_extend (h s.1) (Tower.extensionAt a s.1) (hAdm.sub s.1) s.2)
        (p1bStep2_leaf_support_sub_extend (h s'.1) (Tower.extensionAt a s'.1) s'.2)

/-- Compact support of everything in the Stage-6 extension `B.extend ch` other than the
single surface `(ch s).surface`: all non-terminal stages of `B`, all sibling Stage-6
pieces `(ch s').support` (`s' ≠ s`), and all `.first` caps `((ch s).cap q).image`. -/
def p1bStep2_extend_restSupport (B : Tower)
    (ch : B.Terminal → TowerStage .partiallyCapped) (s : B.Terminal) :
    Set complexTwoSpace :=
  p1bStep2_towerNonTerminalSupport B ∪
    (⋃ s' ∈ {s' : B.Terminal | s' ≠ s}, (ch s').support) ∪
    (⋃ q ∈ (ch s).surface.sites.sites, ((ch s).cap q).image)

lemma p1bStep2_extend_restSupport_isCompact (B : Tower)
    (ch : B.Terminal → TowerStage .partiallyCapped) (s : B.Terminal) :
    IsCompact (p1bStep2_extend_restSupport B ch s) :=
  ((p1bStep2_towerNonTerminalSupport_isCompact B).union
    ((Set.toFinite {s' : B.Terminal | s' ≠ s}).isCompact_biUnion fun s' _ =>
      (ch s').compact_support)).union
    ((ch s).surface.sites.finite.isCompact_biUnion fun q _ => ((ch s).cap q).isCompact_image)

lemma p1bStep2_extend_support_sub_surface_union_rest (B : Tower)
    (ch : B.Terminal → TowerStage .partiallyCapped) (s : B.Terminal) :
    (B.extend fun s' => Tower.attach (ch s')
      (fun i => .terminal ((ch s').outletCircle i))).support ⊆
      (ch s).surface.image ∪ p1bStep2_extend_restSupport B ch s := by
  let a : B.Terminal → Tower := fun s' => Tower.singleStage (ch s')
  refine (p1bStep2_extend_support_sub_nonTerm_union_leaves B a).trans (union_subset ?_ ?_)
  · exact (subset_union_left.trans subset_union_left).trans subset_union_right
  · refine iUnion_subset fun s' => ?_
    change (Tower.singleStage (ch s')).support ⊆ _
    rw [Tower.singleStage_W]
    by_cases hs : s' = s
    · subst hs
      rw [(ch s').support_eq_caps_union rfl]
      exact union_subset subset_union_left (subset_union_right.trans subset_union_right)
    · exact ((subset_biUnion_of_mem (u := fun t => (ch t).support) hs).trans
        (subset_union_right.trans subset_union_left)).trans subset_union_right

lemma p1bStep2_extend_restSupport_contains_root
    {m : StageType} (r : TowerStage m) (h : r.Outlet → Tower)
    (ch : (Tower.attach r h).Terminal → TowerStage .partiallyCapped)
    (s : (Tower.attach r h).Terminal) :
    r.support ⊆ p1bStep2_extend_restSupport (Tower.attach r h) ch s :=
  (subset_union_left : r.support ⊆ p1bStep2_towerNonTerminalSupport (Tower.attach r h)).trans
    (subset_union_left.trans subset_union_left)

/-- Any interior point `z` of `(ch s).surface` not lying on any `.first` generating circle
maps outside `p1bStep2_extend_restSupport B ch s`. -/
lemma p1bStep2_extend_restSupport_not_mem_interior_of_not_first
    (B : Tower) (ch : B.Terminal → TowerStage .partiallyCapped)
    (hAdm : (B.extend fun s' => Tower.attach (ch s')
      (fun i => .terminal ((ch s').outletCircle i))).Admissible)
    (s : B.Terminal) {z : (ch s).surface.sites.ambientSurface}
    (hz_int : z ∈ (ch s).surface.sites.interior)
    (hNotFirst : ∀ q ∈ (ch s).surface.sites.sites, ∀ v : unitCircle,
      z ≠ (ch s).surface.sites.generatingCircle q .first v) :
    (ch s).surface.parametrization z ∉ p1bStep2_extend_restSupport B ch s := by
  let a : B.Terminal → Tower := fun s' => Tower.singleStage (ch s')
  have hx_int : (ch s).surface.parametrization z ∈ (a s).interiorSupport := by
    change (ch s).surface.parametrization z ∈ (Tower.singleStage (ch s)).interiorSupport
    rw [Tower.singleStage_interiorSupport]
    apply (ch s).surface_interior_subset
    rw [FramedSurface.interiorImage_eq_image]
    exact mem_image_of_mem _ hz_int
  intro hx
  rcases hx with ((hx_nt | hx_sib) | hx_cap)
  · exact disjoint_left.mp (p1bStep2_leaf_interior_disj_nonTerm B a hAdm s) hx_int hx_nt
  · obtain ⟨s', hne, hx_s'⟩ := mem_iUnion₂.mp hx_sib
    have hx_as' : (ch s).surface.parametrization z ∈ (a s').support := by
      change _ ∈ (Tower.singleStage (ch s')).support
      rwa [Tower.singleStage_W]
    exact disjoint_left.mp (p1bStep2_leaf_interior_disj_other_leaf B a hAdm hne) hx_int hx_as'
  · obtain ⟨q, hq, hx_q⟩ := mem_iUnion₂.mp hx_cap
    have hx_surf : (ch s).surface.parametrization z ∈ (ch s).surface.image :=
      (ch s).surface.mapsTo_image hz_int.1
    have hx_att : (ch s).surface.parametrization z ∈ ((ch s).cap q).attachingBoundary.support := by
      rw [← (ch s).contact rfl hq]; exact ⟨hx_surf, hx_q⟩
    rw [((ch s).boundaryMatches rfl ⟨q, hq⟩).framedCircle_image_eq,
      FramedCircle.image_eq_range_circle] at hx_att
    obtain ⟨v, hv⟩ := hx_att
    rw [FramedSurface.circle_outgoingBoundary] at hv
    have hv_surf : (ch s).surface.sites.generatingCircle q .first v ∈ (ch s).surface.sites.surface :=
      ((ch s).surface.sites.axisCircles_subset_interior
        ((ch s).surface.sites.generatingCircle_axisCircles hq .first v)).1
    exact hNotFirst q hq v
      ((ch s).surface.embeddingOn_parametrization.injOn hz_int.1 hv_surf hv.symm)

/-- Every point `(1, u)` (`u ≠ 1`) on the `.second` generating circle of handle `p` at
Stage-6 site `s` avoids `p1bStep2_extend_restSupport B ch s`. -/
lemma p1bStep2_extend_restSupport_not_mem_second_circle
    (B : Tower) (ch : B.Terminal → TowerStage .partiallyCapped)
    (hAdm : (B.extend fun s' => Tower.attach (ch s')
      (fun i => .terminal ((ch s').outletCircle i))).Admissible)
    (s : B.Terminal) (p : (ch s).surface.sites.sites)
    (u : unitCircle) (hu : u ≠ 1) :
    (ch s).surface.parametrization ((ch s).surface.sites.torusInclusion p.1 (1, u)) ∉
      p1bStep2_extend_restSupport B ch s := by
  let C := (ch s).surface.sites
  have hz_eq : C.torusInclusion p.1 (1, u) = C.generatingCircle p.1 .second u := rfl
  rw [hz_eq]
  refine p1bStep2_extend_restSupport_not_mem_interior_of_not_first B ch hAdm s
    (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p.2 .second u))
    fun q hq v heq => ?_
  have ht := (C.torusInclusion_eq p.2 hq
    (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u)))
    (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first v)))
    heq).2
  exact hu (Prod.mk.inj ht).2

/-- Upgrade `P1BStep2GoodSurfaceHits` on a single Stage-6 surface `(ch s).surface` (plus
disjointness from `restSupport` and `(ch s)`'s terminal outlet circles) to full recursive
`P1BStep2GoodTowerHits` on the extended tower `B.extend ch`. -/
lemma p1bStep2_goodTowerHits_of_only_stage6_hits
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C_in : SmoothCap4D b) (Φ : complexTwoSpace → M)
    (B : Tower) (ch : B.Terminal → TowerStage .partiallyCapped) (s : B.Terminal)
    (hRest : Disjoint (range C_in.disc.core) (Φ '' p1bStep2_extend_restSupport B ch s))
    (hOut : ∀ i : (ch s).Outlet,
      Disjoint (range C_in.disc.core) (Φ '' ((ch s).outletCircle i).support))
    (hSurf : P1BStep2GoodSurfaceHits orient C_in (ch s).surface Φ) :
    P1BStep2GoodTowerHits orient C_in
      (B.extend fun s' => Tower.attach (ch s')
        (fun i => .terminal ((ch s').outletCircle i))) Φ := by
  induction B with
  | terminal _ =>
    rcases s with ⟨⟩
    rw [Tower.graft_leaf]
    refine ⟨hSurf, fun _ q hq => p1bStep2_goodSurfaceHits_of_disjoint orient
        (hRest.mono_right (image_mono
          ((subset_biUnion_of_mem (u := fun t => ((ch ()).cap t).image) hq).trans
            subset_union_right))),
      hOut⟩
  | @attach m r h ih =>
    rw [Tower.extend_extend]
    have hr_sub : r.support ⊆ p1bStep2_extend_restSupport (Tower.attach r h) ch s :=
      p1bStep2_extend_restSupport_contains_root r h ch s
    refine ⟨p1bStep2_goodSurfaceHits_of_disjoint orient
        (hRest.mono_right (image_mono (r.body.trans hr_sub))),
      fun hm q hq => p1bStep2_goodSurfaceHits_of_disjoint orient
        (hRest.mono_right (image_mono (((r.caps hm hq).trans r.nostrict).trans hr_sub))),
      fun i => ?_⟩
    by_cases hi : i = s.1
    · rcases s with ⟨i₀, j₀⟩; dsimp only at hi; subst i
      refine ih i₀ (fun j => ch ⟨i₀, j⟩) j₀ (hRest.mono_right (image_mono ?_)) hOut hSurf
      refine union_subset (union_subset ?_ ?_) subset_union_right
      · exact ((subset_iUnion (fun k => p1bStep2_towerNonTerminalSupport (h k)) i₀).trans
            subset_union_right).trans
          (subset_union_left.trans subset_union_left)
      · exact iUnion₂_subset fun j hne =>
          (subset_biUnion_of_mem (u := fun t => (ch t).support)
            (show (⟨i₀, j⟩ : (Tower.attach r h).Terminal) ≠ ⟨i₀, j₀⟩ from
              fun e => hne (eq_of_heq (Sigma.mk.inj_iff.mp e).2))).trans
            (subset_union_right.trans subset_union_left)
    · refine p1bStep2_goodTowerHits_of_disjoint orient (hRest.mono_right (image_mono ?_))
      refine (p1bStep2_extend_support_sub_nonTerm_union_leaves (h i)
        (fun j => Tower.singleStage (ch ⟨i, j⟩))).trans (union_subset ?_ ?_)
      · exact ((subset_iUnion (fun k => p1bStep2_towerNonTerminalSupport (h k)) i).trans
            subset_union_right).trans
          (subset_union_left.trans subset_union_left)
      · refine iUnion_subset fun j => ?_
        rw [Tower.singleStage_W]
        exact (subset_biUnion_of_mem (u := fun t => (ch t).support)
          (show (⟨i, j⟩ : (Tower.attach r h).Terminal) ≠ s from
            fun e => hi (congrArg Sigma.fst e))).trans
          (subset_union_right.trans subset_union_left)

end TowerRestSupport

/-! ## Section 2 — Annular Normal-Block Blend to `circlePow w` -/

section NormalBlockBlend

private lemma p1bStep2_contDiffAt_circlePow_radialDirection (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞
      (fun w : ℂ => (OAIBridge.circlePow m (radialDirection w)).val) z := by
  have hev : (fun w : ℂ => (OAIBridge.circlePow m (radialDirection w)).val) =ᶠ[𝓝 z]
      (fun w : ℂ => (‖w‖⁻¹ • w) ^ m) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [OAIBridge.circlePow_val]
    have hrad : (radialDirection w).val = ‖w‖⁻¹ • w := by
      have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      calc (radialDirection w).val
          = ‖w‖⁻¹ • (‖w‖ • (radialDirection w).val) := by rw [inv_smul_smul₀ hn]
        _ = ‖w‖⁻¹ • w := by rw [scale_radialDirection w]
    rw [hrad]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hu_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹ • w) z :=
    ((contDiffAt_id.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
  have hpow_cd : ∀ (f : ℂ → ℂ), ContDiffAt ℝ ∞ f z →
      ∀ n : ℕ, ContDiffAt ℝ ∞ (fun w : ℂ => f w ^ n) z := by
    intro f hf n; induction n with
    | zero => simpa only [pow_zero] using contDiffAt_const
    | succ k ih => simpa only [pow_succ] using ih.mul hf
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow_cd _ hu_cd n
  | negSucc n =>
    have hev_inv : (fun w : ℂ => (‖w‖⁻¹ • w) ^ Int.negSucc n) =ᶠ[𝓝 z]
        (fun w : ℂ => (Complex.conjCLE (‖w‖⁻¹ • w)) ^ (n + 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [zpow_negSucc, ← inv_pow]
      congr 1
      apply inv_eq_of_mul_eq_one_left
      rw [Complex.conjCLE_apply, Complex.conj_mul',
        norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw),
        Complex.ofReal_one, one_pow]
    exact (hpow_cd _ (Complex.conjCLE.contDiff.contDiffAt.comp z hu_cd) (n + 1)).congr_of_eventuallyEq
      hev_inv

private lemma p1bStep2_circlePow_mul_neg (m : ℤ) (c : unitCircle) :
    (OAIBridge.circlePow (-m) c).val * (OAIBridge.circlePow m c).val = 1 := by
  rw [OAIBridge.circlePow_val, OAIBridge.circlePow_val, ← zpow_add₀ (unitSphere.ne c),
    neg_add_cancel, zpow_zero]

private lemma p1bStep2_norm_complexMul_unit (c : unitCircle) (v : Euc2) :
    ‖l4Disk_complexMulCLM c.val v‖ = ‖v‖ := by
  rw [l4Disk_complexMulCLM_apply, complexToEuc2CLE_A8_norm, norm_mul,
    mem_sphere_zero_iff_norm.mp c.2, one_mul, complexToEuc2CLE_A8_symm_norm]

private lemma p1bStep2_det_complexMul_unit (c : unitCircle) :
    LinearMap.det (l4Disk_complexMulCLM c.val).toLinearMap = 1 := by
  rw [det_euc2_clm_A8]
  have hnorm : c.val.re ^ 2 + c.val.im ^ 2 = 1 := by
    have h2 := Complex.normSq_eq_norm_sq c.val
    rw [mem_sphere_zero_iff_norm.mp c.2, one_pow, Complex.normSq_apply] at h2; linarith
  simp only [l4Disk_complexMulCLM_apply, euc2BasisFun, EuclideanSpace.basisFun_apply,
    complexToEuc2CLE_A8]
  change (c.val * ⟨1, 0⟩).re * (c.val * ⟨0, 1⟩).im -
    (c.val * ⟨0, 1⟩).re * (c.val * ⟨1, 0⟩).im = 1
  simp only [Complex.mul_re, Complex.mul_im]; linarith

private lemma p1bStep2_normalBlock_comp_rot (m : ℤ) {H₀ : Euc4 → Euc4} {u : Euc2}
    (hu_ne : u ≠ 0) (hH₀_diff : DifferentiableAt ℝ H₀ (euc2ProdToEuc4 (u, 0)))
    (hH₀_zero : H₀ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) :
    let c : Euc2 → ℂ := fun x =>
      (OAIBridge.circlePow m (radialDirection (complexToEuc2CLE_A8.symm x))).val
    let rot : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, l4Disk_complexMulCLM (c (euc4ToEuc2Prod q).1)
        (euc4ToEuc2Prod q).2)
    normalBlock4D_A8 (fderiv ℝ (rot ∘ H₀) (euc2ProdToEuc4 (u, 0))) =
      (l4Disk_complexMulCLM (c u)).comp (normalBlock4D_A8 (fderiv ℝ H₀ (euc2ProdToEuc4 (u, 0)))) := by
  intro c rot
  have hcu_ne : complexToEuc2CLE_A8.symm u ≠ 0 :=
    fun h => hu_ne (complexToEuc2CLE_A8.symm.map_eq_zero_iff.mp h)
  have hc_cd : ContDiffAt ℝ ∞ c u :=
    (p1bStep2_contDiffAt_circlePow_radialDirection m hcu_ne).comp u
      complexToEuc2CLE_A8.symm.contDiff.contDiffAt
  have hrot_diff : DifferentiableAt ℝ rot (H₀ (euc2ProdToEuc4 (u, 0))) := by
    rw [hH₀_zero]
    have hp1 : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) (euc2ProdToEuc4 (u, 0)) :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hp2 : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) (euc2ProdToEuc4 (u, 0)) :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hcq : ContDiffAt ℝ ∞ (fun q : Euc4 => c (euc4ToEuc2Prod q).1) (euc2ProdToEuc4 (u, 0)) :=
      ContDiffAt.comp (g := c) (euc2ProdToEuc4 (u, 0))
        (by simpa using hc_cd) hp1
    have hmul : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        l4Disk_complexMulCLM (c (euc4ToEuc2Prod q).1) (euc4ToEuc2Prod q).2)
        (euc2ProdToEuc4 (u, 0)) :=
      complexToEuc2CLE_A8.contDiff.contDiffAt.comp _
        (hcq.mul (complexToEuc2CLE_A8.symm.contDiff.contDiffAt.comp _ hp2))
    exact (contDiff_euc2ProdToEuc4.contDiffAt.comp _ (hp1.prodMk hmul)).differentiableAt (by simp)
  let inr4 : Euc2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
  have hshift : HasFDerivAt (fun v : Euc2 => euc2ProdToEuc4 (u, v)) inr4 0 := by
    have heq : (fun v : Euc2 => euc2ProdToEuc4 (u, v)) =
        fun v => euc2ProdToEuc4 (u, 0) + inr4 v := funext fun v => by
      ext i; fin_cases i <;> simp [inr4, euc2ProdToEuc4CLE_A8, euc2ProdToEuc4]
    rw [heq]
    have h0 := (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) (0 : Euc2)).add inr4.hasFDerivAt
    rwa [zero_add] at h0
  let snd4 : Euc4 →L[ℝ] Euc2 :=
    (ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
  let fst4 : Euc4 →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
  have hLHS : HasFDerivAt (fun v : Euc2 => snd4 ((rot ∘ H₀) (euc2ProdToEuc4 (u, v))))
      (snd4.comp ((fderiv ℝ (rot ∘ H₀) (euc2ProdToEuc4 (u, 0))).comp inr4)) 0 :=
    snd4.hasFDerivAt.comp 0
      (HasFDerivAt.comp (g := rot ∘ H₀) 0 (hrot_diff.comp _ hH₀_diff).hasFDerivAt hshift)
  have hg₁ : DifferentiableAt ℝ (fun v : Euc2 => c (fst4 (H₀ (euc2ProdToEuc4 (u, v))))) 0 := by
    have hf1 : DifferentiableAt ℝ (fun v : Euc2 => fst4 (H₀ (euc2ProdToEuc4 (u, v)))) 0 :=
      (fst4.hasFDerivAt.comp 0 (hH₀_diff.hasFDerivAt.comp 0 hshift)).differentiableAt
    have hf10 : fst4 (H₀ (euc2ProdToEuc4 (u, 0))) = u := by simp [fst4, hH₀_zero]
    exact DifferentiableAt.comp (g := c) 0
      (by rw [hf10]; exact hc_cd.differentiableAt (by simp)) hf1
  have hg₁_clm : DifferentiableAt ℝ
      (fun v : Euc2 => (ContinuousLinearMap.mul ℝ ℂ) (c (fst4 (H₀ (euc2ProdToEuc4 (u, v)))))) 0 :=
    (ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp 0 hg₁
  have hg₂ : HasFDerivAt
      (fun v : Euc2 => complexToEuc2CLE_A8.symm (snd4 (H₀ (euc2ProdToEuc4 (u, v)))))
      (complexToEuc2CLE_A8.symm.toContinuousLinearMap.comp
        (snd4.comp ((fderiv ℝ H₀ (euc2ProdToEuc4 (u, 0))).comp inr4))) 0 :=
    complexToEuc2CLE_A8.symm.hasFDerivAt.comp 0
      (snd4.hasFDerivAt.comp 0 (hH₀_diff.hasFDerivAt.comp 0 hshift))
  have hprod := hg₁_clm.hasFDerivAt.clm_apply hg₂
  have hRHS := complexToEuc2CLE_A8.hasFDerivAt.comp 0 hprod
  have huniq := hLHS.unique hRHS
  apply ContinuousLinearMap.ext; intro v
  have hv := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L v) huniq
  have hf10 : fst4 (H₀ (euc2ProdToEuc4 (u, 0))) = u := by simp [fst4, hH₀_zero]
  have hf20 : snd4 (H₀ (euc2ProdToEuc4 (u, 0))) = 0 := by simp [snd4, hH₀_zero]
  have hnb_eq (T : Euc4 →L[ℝ] Euc4) : snd4 (T (inr4 v)) = normalBlock4D_A8 T v := rfl
  simp only [ContinuousLinearMap.comp_apply, hf10, hf20, map_zero, add_zero] at hv
  rw [← hnb_eq, hv, hnb_eq]
  rfl

set_option maxHeartbeats 800000 in
/-- **Annular Normal-Block Collar Blending to `circlePow w` (`p1bStep2_blend_normalBlock_to_rotW`)**:
Given `D' : SmoothCap4D b'` whose core matches a local open diffeomorphism `(U₀, V₀, Φ₀, Φ₀_inv)`
on `{d < ‖u‖ < R}`, with positive-determinant normal block `A(u)` and smooth angle lift `θ₀` for
`R_{-w}(u) (A(u) e₀)`, smoothly blends `D'.disc.extMap` (for `‖u‖ ≤ a₁`) directly into
`Φ₀ (u, R_w(u) v)` (for `a₄ ≤ ‖u‖ < R₃`) while preserving `discCoreMap4D D'.disc` on `{‖u‖ < R₃}`,
bijective `fderiv` along `v = 0` on `{‖u‖ < R₃}`, and room containment in `Ω_star` on `{‖u‖ ≤ 1}`. -/
theorem p1bStep2_blend_normalBlock_to_rotW
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b' : FramedDiskBoundary M K_obs} (D' : SmoothCap4D b')
    {U₀ : Set Euc4} {V₀ : Set M} {Φ₀ : Euc4 → M} {Φ₀_inv : M → Euc4}
    (hU₀_o : IsOpen U₀) (hV₀_o : IsOpen V₀)
    {d R ε₀ : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R) (hε₀ : 0 < ε₀)
    (hAnn_sub_U₀ : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε₀} ⊆ U₀)
    (hΦ₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀ U₀)
    (hΦ₀_bij : ∀ q ∈ U₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₀ q) ∘ Φ₀) q))
    (hΦ₀_maps : MapsTo Φ₀ U₀ V₀)
    (hΦ₀inv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀_inv V₀)
    (hΦ₀_left : ∀ q ∈ U₀, Φ₀_inv (Φ₀ q) = q)
    (hΦ₀_right : ∀ y ∈ V₀, Φ₀ (Φ₀_inv y) = y)
    (hCore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ₀ (euc2ProdToEuc4 (u, 0)))
    (hA_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      0 < LinearMap.det
        (normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (w : ℤ) (θ₀ : Euc2 → ℝ)
    (hθ₀_cd : ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R})
    (hθ₀_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      let v₀ := l4Disk_complexMulCLM
        (OAIBridge.circlePow (-w) (radialDirection (complexToEuc2CLE_A8.symm u))).val
        (normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))
          (euc2BasisFun 0))
      Real.cos (θ₀ u) = v₀ 0 / Real.sqrt ((v₀ 0) ^ 2 + (v₀ 1) ^ 2))
    (hθ₀_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      let v₀ := l4Disk_complexMulCLM
        (OAIBridge.circlePow (-w) (radialDirection (complexToEuc2CLE_A8.symm u))).val
        (normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))
          (euc2BasisFun 0))
      Real.sin (θ₀ u) = v₀ 1 / Real.sqrt ((v₀ 0) ^ 2 + (v₀ 1) ^ 2))
    {Ω_star : Set M} (hΩo : IsOpen Ω_star) (hΩ_core : range D'.disc.core ⊆ Ω_star) :
    ∃ (a₁ a₄ R₃ ε_bl : ℝ) (G_bl : Euc4 → M),
      d < a₁ ∧ a₁ < a₄ ∧ a₄ < 1 ∧ 1 < R₃ ∧ R₃ < R ∧ 0 < ε_bl ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_bl
        {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} ∧
      (∀ u : Euc2, ‖u‖ < R₃ →
        G_bl (euc2ProdToEuc4 (u, 0)) = discCoreMap4D D'.disc u) ∧
      (∀ u v : Euc2, ‖u‖ ≤ a₁ → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) = D'.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      (∀ u v : Euc2, a₄ ≤ ‖u‖ → ‖u‖ < R₃ → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) = Φ₀ (euc2ProdToEuc4 (u,
          l4Disk_complexMulCLM
            (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val v))) ∧
      (∀ u : Euc2, ‖u‖ < R₃ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl)
            (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) ∈ Ω_star) := by
  let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  let rotMap (m : ℤ) (q : Euc4) : Euc4 :=
    euc2ProdToEuc4 ((euc4ToEuc2Prod q).1,
      l4Disk_complexMulCLM
        (OAIBridge.circlePow m (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1))).val
        (euc4ToEuc2Prod q).2)
  have hrot_cancel (m : ℤ) (q : Euc4) : rotMap (-m) (rotMap m q) = q := by
    have hmul := p1bStep2_circlePow_mul_neg m
      (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1))
    dsimp only [rotMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, ← ContinuousLinearMap.comp_apply,
      l4Disk_complexMulCLM_comp, hmul, l4Disk_complexMulCLM_one, ContinuousLinearMap.id_apply,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hrot_cancel' (m : ℤ) (q : Euc4) : rotMap m (rotMap (-m) q) = q := by
    simpa only [neg_neg] using hrot_cancel (-m) q
  have hrot_cd (m : ℤ) :
      ContDiffOn ℝ ∞ (rotMap m) {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} := by
    have hp1 : ContDiff ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) :=
      contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have hp2 : ContDiff ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) :=
      contDiff_snd.comp contDiff_euc4ToEuc2Prod
    have hc_cd : ContDiffOn ℝ ∞ (fun q : Euc4 =>
        (OAIBridge.circlePow m (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1))).val)
        {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} := fun q hq => by
      have hne : complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1 ≠ 0 :=
        fun h => hq (complexToEuc2CLE_A8.symm.map_eq_zero_iff.mp h)
      exact ((p1bStep2_contDiffAt_circlePow_radialDirection m hne).comp q
        (complexToEuc2CLE_A8.symm.contDiff.comp hp1).contDiffAt).contDiffWithinAt
    exact contDiff_euc2ProdToEuc4.comp_contDiffOn
      (hp1.contDiffOn.prodMk (complexToEuc2CLE_A8.contDiff.comp_contDiffOn
        (hc_cd.mul (complexToEuc2CLE_A8.symm.contDiff.comp hp2).contDiffOn)))
  have hrot_bij (m : ℤ) {q : Euc4} (hq : (euc4ToEuc2Prod q).1 ≠ 0) :
      Function.Bijective (fderiv ℝ (rotMap m) q) := by
    have ho : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
      isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
    have hd1 : DifferentiableAt ℝ (rotMap m) q :=
      ((hrot_cd m).contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (rotMap (-m)) (rotMap m q) :=
      ((hrot_cd (-m)).contDiffAt (ho.mem_nhds (by simpa [rotMap] using hq))).differentiableAt (by simp)
    have hcomp : (fderiv ℝ (rotMap (-m)) (rotMap m q)).comp (fderiv ℝ (rotMap m) q) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hev : rotMap (-m) ∘ rotMap m = id := funext (hrot_cancel m)
      have h := (hd2.hasFDerivAt.comp q hd1.hasFDerivAt).fderiv
      rw [hev, fderiv_id] at h; exact h.symm
    have hinj : Injective (fderiv ℝ (rotMap m) q) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      exact hx.symm.trans ((congrArg _ hxy).trans hy)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Define twisted chart `Φ_w = Φ₀ ∘ rotMap w` and inverse `Φ_w_inv = rotMap (-w) ∘ Φ₀_inv`:
  let U_w : Set Euc4 := {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧
    ‖(euc4ToEuc2Prod q).1‖ < R ∧ ‖(euc4ToEuc2Prod q).2‖ < ε₀}
  have hUw_o : IsOpen U_w :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
  have hrot_maps (m : ℤ) : MapsTo (rotMap m) U_w U_w := fun q hq => by
    refine ⟨by simpa [rotMap] using hq.1, by simpa [rotMap] using hq.2.1, ?_⟩
    simpa [rotMap, p1bStep2_norm_complexMul_unit] using hq.2.2
  have hUw_ne : U_w ⊆ {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} := fun _ hq =>
    norm_pos_iff.mp (hd0.trans hq.1)
  let Φ_w : Euc4 → M := Φ₀ ∘ rotMap w
  let Φ_w_inv : M → Euc4 := rotMap (-w) ∘ Φ₀_inv
  let V_w : Set M := V₀ ∩ Φ₀_inv ⁻¹' U_w
  have hVw_o : IsOpen V_w := hΦ₀inv_cd.continuousOn.isOpen_inter_preimage hV₀_o hUw_o
  have hΦw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_w U_w :=
    hΦ₀_cd.comp ((hrot_cd w).mono hUw_ne).contMDiffOn
      (fun q hq => hAnn_sub_U₀ (hrot_maps w hq))
  have hΦw_maps : MapsTo Φ_w U_w V_w := fun q hq =>
    ⟨hΦ₀_maps (hAnn_sub_U₀ (hrot_maps w hq)), by
      change Φ₀_inv (Φ₀ (rotMap w q)) ∈ U_w
      rw [hΦ₀_left _ (hAnn_sub_U₀ (hrot_maps w hq))]; exact hrot_maps w hq⟩
  have hΦwinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_w_inv V_w :=
    ((hrot_cd (-w)).mono hUw_ne).contMDiffOn.comp (hΦ₀inv_cd.mono inter_subset_left)
      inter_subset_right
  have hΦw_left (q : Euc4) (hq : q ∈ U_w) : Φ_w_inv (Φ_w q) = q := by
    change rotMap (-w) (Φ₀_inv (Φ₀ (rotMap w q))) = q
    rw [hΦ₀_left _ (hAnn_sub_U₀ (hrot_maps w hq)), hrot_cancel w q]
  have hΦw_right (y : M) (hy : y ∈ V_w) : Φ_w (Φ_w_inv y) = y := by
    change Φ₀ (rotMap w (rotMap (-w) (Φ₀_inv y))) = y
    rw [hrot_cancel' w, hΦ₀_right y hy.1]
  have hΦw_bij (q : Euc4) (hq : q ∈ U_w) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_w q) ∘ Φ_w) q) := by
    have hq' := hAnn_sub_U₀ (hrot_maps w hq)
    have h1 : ContDiffAt ℝ ∞ (chartAt Euc4 (Φ₀ (rotMap w q)) ∘ Φ₀) (rotMap w q) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ (hΦ₀_cd.contMDiffAt (hU₀_o.mem_nhds hq')))
    have h2 : DifferentiableAt ℝ (rotMap w) q :=
      (((hrot_cd w).mono hUw_ne).contDiffAt (hUw_o.mem_nhds hq)).differentiableAt (by simp)
    have hch := (h1.differentiableAt (by simp)).hasFDerivAt.comp q h2.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ₀ (rotMap w q)) ∘ Φ₀) ∘ rotMap w) q)
    rw [hch.fderiv]
    exact (hΦ₀_bij _ hq').comp (hrot_bij w (hUw_ne hq))
  -- Build smooth isotopy `P` unwinding `A_w(u) = normalBlock(fderiv (Φ_w_inv ∘ D'.disc.extMap) (u, 0))`:
  let H : Euc4 → Euc4 := Φ_w_inv ∘ D'.disc.extMap
  let W_H₀ : Set Euc4 := D'.disc.extMap ⁻¹' V_w
  have hWH₀_o : IsOpen W_H₀ := hVw_o.preimage D'.disc.contMDiff_extMap.continuous
  have hH_cd0 : ContDiffOn ℝ ∞ H W_H₀ :=
    contMDiffOn_iff_contDiffOn.mp
      (hΦwinv_cd.comp D'.disc.contMDiff_extMap.contMDiffOn (fun _ h => h))
  have hCore_w (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ_w (euc2ProdToEuc4 (u, 0)) := by
    rw [hCore_match u h1 h2]; simp [Φ_w, rotMap]
  have hAnn_WH₀ : ∀ u ∈ Ann, euc2ProdToEuc4 (u, 0) ∈ W_H₀ := fun u hu => by
    change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_w
    rw [hCore_w u hu.1 hu.2]
    exact hΦw_maps ⟨by simpa using hu.1, by simpa using hu.2, by simpa using hε₀⟩
  let A_w : Euc2 → (Euc2 →L[ℝ] Euc2) := fun u =>
    normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))
  have hAw_eq (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      A_w u = (l4Disk_complexMulCLM
        (OAIBridge.circlePow (-w) (radialDirection (complexToEuc2CLE_A8.symm u))).val).comp
        (normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))) := by
    have hH₀_cd : ContDiffAt ℝ ∞ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((hΦ₀inv_cd.contMDiffAt (hV₀_o.mem_nhds (hAnn_WH₀ u ⟨h1, h2⟩).1)).comp _
          D'.disc.contMDiff_extMap.contMDiffAt)
    have hH₀_z : (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      change Φ₀_inv (D'.disc.extMap (euc2ProdToEuc4 (u, 0))) = euc2ProdToEuc4 (u, 0)
      rw [hCore_match u h1 h2]
      exact hΦ₀_left _ (hAnn_sub_U₀ ⟨by simpa using h1, by simpa using h2, by simpa using hε₀⟩)
    exact p1bStep2_normalBlock_comp_rot (-w) (norm_pos_iff.mp (hd0.trans h1))
      (hH₀_cd.differentiableAt (by simp)) hH₀_z
  have hAw_det (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      0 < LinearMap.det (A_w u).toLinearMap := by
    rw [hAw_eq u h1 h2]
    change 0 < LinearMap.det ((l4Disk_complexMulCLM _).toLinearMap.comp _)
    rw [LinearMap.det_comp, p1bStep2_det_complexMul_unit, one_mul]
    exact hA_det u h1 h2
  obtain ⟨P, hP_cd, hP_zero, hP_one, hP_bij⟩ :=
    l4Disk_smooth_isotopy_of_angleLift A_w θ₀
      (l4Disk_contDiffOn_normalBlock_fderiv hWH₀_o hH_cd0 hAnn_WH₀)
      hAw_det hθ₀_cd
      (fun u h1 h2 => by simpa [hAw_eq u h1 h2] using hθ₀_cos u h1 h2)
      (fun u h1 h2 => by simpa [hAw_eq u h1 h2] using hθ₀_sin u h1 h2)
  -- Nested radii `d < a₀ < a₀' < a₁ < a₂ < a₃ < a₄ < 1 < R₃ < R₂ < R`:
  let δr : ℝ := (1 - d) / 6
  let a₀ := d + δr; let a₁ := d + 2 * δr; let a₂ := d + 3 * δr
  let a₃ := d + 4 * δr; let a₄ := d + 5 * δr; let a₀' := (a₀ + a₁) / 2
  let R₂ := (1 + R) / 2; let R₃ := (1 + R₂) / 2
  have ha₀_gt : d < a₀ := by dsimp [a₀, δr]; linarith
  have ha₀'_gt : a₀ < a₀' := by dsimp [a₀', a₀, a₁, δr]; linarith
  have ha₀'_lt : a₀' < a₁ := by dsimp [a₀', a₀, a₁, δr]; linarith
  have ha₁₂ : a₁ < a₂ := by dsimp [a₁, a₂, δr]; linarith
  have ha₂₃ : a₂ < a₃ := by dsimp [a₂, a₃, δr]; linarith
  have ha₃₄ : a₃ < a₄ := by dsimp [a₃, a₄, δr]; linarith
  have ha₄1 : a₄ < 1 := by dsimp [a₄, δr]; linarith
  have h1R₃ : 1 < R₃ := by dsimp [R₃, R₂]; linarith
  have hR₃R₂ : R₃ < R₂ := by dsimp [R₃, R₂]; linarith
  have hR₂R : R₂ < R := by dsimp [R₂]; linarith
  have hH_zero (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      H (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    change Φ_w_inv (D'.disc.extMap (euc2ProdToEuc4 (u, 0))) = euc2ProdToEuc4 (u, 0)
    rw [hCore_w u h1 h2]
    exact hΦw_left _ ⟨by simpa using h1, by simpa using h2, by simpa using hε₀⟩
  let α₁ (u : Euc2) : ℝ := Real.smoothTransition ((‖u‖ - a₁) / (a₂ - a₁))
  let α₂ (u : Euc2) : ℝ := Real.smoothTransition ((‖u‖ - a₃) / (a₄ - a₃))
  have hnorm_cd : ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖) Ann := fun _ hu =>
    (contDiffAt_id.norm ℝ (norm_pos_iff.mp (hd0.trans hu.1))).contDiffWithinAt
  have hα_cd (c₁ c₂ : ℝ) :
      ContDiffOn ℝ ∞ (fun u : Euc2 => Real.smoothTransition ((‖u‖ - c₁) / c₂)) Ann :=
    Real.smoothTransition.contDiff.comp_contDiffOn ((hnorm_cd.sub contDiffOn_const).div_const _)
  let twistMap (q : Euc4) : Euc4 :=
    euc2ProdToEuc4 ((euc4ToEuc2Prod q).1,
      P (α₁ (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).1) (euc4ToEuc2Prod q).2)
  let Ann4 : Set Euc4 := {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R}
  have hAnn4_o : IsOpen Ann4 :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
  have htwist_cd : ContDiffOn ℝ ∞ twistMap Ann4 := by
    have hp1 := (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn (s := Ann4)
    have hp2 := (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn (s := Ann4)
    have hα₁q := (hα_cd a₁ (a₂ - a₁)).comp hp1 (fun _ hq => hq)
    exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hp1.prodMk
      (hP_cd.comp ((hα₁q.prodMk hp1).prodMk hp2) (fun _ hq => ⟨⟨mem_univ _, hq⟩, mem_univ _⟩)))
  let H₁ : Euc4 → Euc4 := H ∘ twistMap
  let H₂ : Euc4 → Euc4 := fun q =>
    (1 - α₂ (euc4ToEuc2Prod q).1) • H₁ q + α₂ (euc4ToEuc2Prod q).1 • q
  let W_tw : Set Euc4 := Ann4 ∩ twistMap ⁻¹' W_H₀
  have hWtw_o : IsOpen W_tw := htwist_cd.continuousOn.isOpen_inter_preimage hAnn4_o hWH₀_o
  have hH₁_cd : ContDiffOn ℝ ∞ H₁ W_tw :=
    hH_cd0.comp (htwist_cd.mono inter_subset_left) inter_subset_right
  have hH₂_cd : ContDiffOn ℝ ∞ H₂ W_tw := by
    have hα₂q : ContDiffOn ℝ ∞ (fun q : Euc4 => α₂ (euc4ToEuc2Prod q).1) W_tw :=
      (hα_cd a₃ (a₄ - a₃)).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
        (fun _ hq => hq.1)
    exact ((contDiffOn_const.sub hα₂q).smul hH₁_cd).add (hα₂q.smul contDiffOn_id)
  have hH₂_zero (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      H₂ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    have htw0 : twistMap (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by simp [twistMap]
    dsimp only [H₂, H₁, Function.comp_apply]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, htw0, hH_zero u h1 h2, ← add_smul, sub_add_cancel, one_smul]
  let W_H₂ : Set Euc4 := W_tw ∩ H₂ ⁻¹' U_w
  have hWH₂_o : IsOpen W_H₂ := hH₂_cd.continuousOn.isOpen_inter_preimage hWtw_o hUw_o
  let Ann_mid : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc2 | a₀' ≤ ‖u‖ ∧ ‖u‖ ≤ R₃} ×ˢ {(0 : Euc2)})
  have hAnn_mid_cpt : IsCompact Ann_mid :=
    (((isCompact_closedBall (0 : Euc2) R₃).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous
  have hAnn_mid_sub : Ann_mid ⊆ W_H₂ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    have h1 : d < ‖u‖ := by linarith [hu.1]
    have h2 : ‖u‖ < R := by linarith [hu.2]
    refine ⟨⟨⟨by simpa using h1, by simpa using h2⟩, ?_⟩, ?_⟩
    · change twistMap (euc2ProdToEuc4 (u, 0)) ∈ W_H₀
      simpa [twistMap] using hAnn_WH₀ u ⟨h1, h2⟩
    · change H₂ (euc2ProdToEuc4 (u, 0)) ∈ U_w
      rw [hH₂_zero u h1 h2]
      exact ⟨by simpa using h1, by simpa using h2, by simpa using hε₀⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ :=
    hAnn_mid_cpt.exists_thickening_subset_open hWH₂_o hAnn_mid_sub
  have hmem_WH₂ (q : Euc4) (h1 : a₀' ≤ ‖(euc4ToEuc2Prod q).1‖)
      (h2 : ‖(euc4ToEuc2Prod q).1‖ ≤ R₃) (hv : ‖(euc4ToEuc2Prod q).2‖ < ε₂) : q ∈ W_H₂ := by
    apply hε₂_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0),
      ⟨((euc4ToEuc2Prod q).1, 0), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod q]
    have h := norm_euc2ProdToEuc4_sub_le (euc4ToEuc2Prod q).1 (euc4ToEuc2Prod q).2
      (euc4ToEuc2Prod q).1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h; exact h.trans_lt hv
  -- Verify `fderiv ℝ H₂ (u, 0)` is bijective for ALL `a₀' < ‖u‖ < R₃`:
  have hH₂_bij0 (u : Euc2) (hu1 : a₀' < ‖u‖) (hu2 : ‖u‖ < R₃) :
      Function.Bijective (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) := by
    have hu_d : d < ‖u‖ := by linarith
    have hu_R : ‖u‖ < R := by linarith
    have hu_Wtw : euc2ProdToEuc4 (u, 0) ∈ W_tw :=
      (hAnn_mid_sub ⟨(u, 0), ⟨⟨hu1.le, hu2.le⟩, rfl⟩, rfl⟩).1
    have hH_at : DifferentiableAt ℝ H (euc2ProdToEuc4 (u, 0)) :=
      (hH_cd0.contDiffAt (hWH₀_o.mem_nhds (hAnn_WH₀ u ⟨hu_d, hu_R⟩))).differentiableAt (by simp)
    have hH₂_at : DifferentiableAt ℝ H₂ (euc2ProdToEuc4 (u, 0)) :=
      (hH₂_cd.contDiffAt (hWtw_o.mem_nhds hu_Wtw)).differentiableAt (by simp)
    have hH₂_tan (v : Euc2) :
        fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0) := by
      let incl : Euc2 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
      have hev : (H₂ ∘ incl) =ᶠ[𝓝 u] incl := Filter.eventually_of_mem
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hu_d, hu_R⟩)
        fun x hx => hH₂_zero x hx.1 hx.2
      have hfd := (hH₂_at.hasFDerivAt.comp u incl.hasFDerivAt).congr_of_eventuallyEq hev.symm
      exact congrArg (fun L : Euc2 →L[ℝ] Euc4 => L v) (hfd.fderiv.symm.trans incl.fderiv)
    let inr4 : Euc2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
    have hshift : HasFDerivAt (fun v : Euc2 => euc2ProdToEuc4 (u, v)) inr4 0 := by
      have heq : (fun v : Euc2 => euc2ProdToEuc4 (u, v)) =
          fun v => euc2ProdToEuc4 (u, 0) + inr4 v := funext fun v => by
        ext i; fin_cases i <;> simp [inr4, euc2ProdToEuc4CLE_A8, euc2ProdToEuc4]
      rw [heq]
      have h0 := (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) (0 : Euc2)).add inr4.hasFDerivAt
      rwa [zero_add] at h0
    have hlin : HasFDerivAt (fun v : Euc2 => euc2ProdToEuc4 (u, P (α₁ u, u) v))
        (inr4.comp (P (α₁ u, u))) 0 := by
      have heq : (fun v : Euc2 => euc2ProdToEuc4 (u, P (α₁ u, u) v)) =
          fun v => euc2ProdToEuc4 (u, 0) + (inr4.comp (P (α₁ u, u))) v := funext fun v => by
        ext i; fin_cases i <;> simp [inr4, euc2ProdToEuc4CLE_A8, euc2ProdToEuc4]
      rw [heq]
      have h0 := (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) (0 : Euc2)).add
        (inr4.comp (P (α₁ u, u))).hasFDerivAt
      rwa [zero_add] at h0
    have h1 : HasFDerivAt (fun v : Euc2 => H₁ (euc2ProdToEuc4 (u, v)))
        ((fderiv ℝ H (euc2ProdToEuc4 (u, 0))).comp (inr4.comp (P (α₁ u, u)))) 0 := by
      have heq : (fun v : Euc2 => H₁ (euc2ProdToEuc4 (u, v))) =
          H ∘ (fun v : Euc2 => euc2ProdToEuc4 (u, P (α₁ u, u) v)) := by
        funext v; simp [H₁, twistMap]
      rw [heq]
      have hH_at0 : HasFDerivAt H (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))
          (euc2ProdToEuc4 (u, P (α₁ u, u) 0)) := by simp; exact hH_at.hasFDerivAt
      exact hH_at0.comp 0 hlin
    have hvert_eq := (hH₂_at.hasFDerivAt.comp 0 hshift).unique
      (by
        have heq : (fun v : Euc2 => H₂ (euc2ProdToEuc4 (u, v))) = fun v =>
            (1 - α₂ u) • H₁ (euc2ProdToEuc4 (u, v)) + α₂ u • euc2ProdToEuc4 (u, v) := by
          funext v; simp [H₂]
        change HasFDerivAt (fun v : Euc2 => H₂ (euc2ProdToEuc4 (u, v))) _ 0
        rw [heq]; exact (h1.const_smul (1 - α₂ u)).add (hshift.const_smul (α₂ u)))
    have hNB_eq : normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) =
        (1 - α₂ u) • ((A_w u).comp (P (α₁ u, u))) +
          α₂ u • ContinuousLinearMap.id ℝ Euc2 := by
      apply ContinuousLinearMap.ext; intro v; ext i
      have hv := congrArg (fun L : Euc2 →L[ℝ] Euc4 => (euc4ToEuc2Prod (L v)).2 i) hvert_eq
      fin_cases i <;>
        simpa [A_w, normalBlock4D_A8_apply, inr4, euc2ProdToEuc4CLE_A8, euc4ToEuc2Prod,
          euc2ProdToEuc4, mkEuc2] using hv
    have hNB_bij : Function.Bijective (normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0)))) := by
      by_cases hle : ‖u‖ ≤ a₃
      · have hα₂0 : α₂ u = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hNB_le : normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) =
            (A_w u).comp (P (α₁ u, u)) := by ext v; simp [hNB_eq, hα₂0]
        rw [hNB_le]
        exact ((bijective_iff_det_ne_zero_A8 _).mpr (hAw_det u hu_d hu_R).ne').comp
          (hP_bij u hu_d hu_R (α₁ u))
      · push Not at hle
        have hα₁1 : α₁ u = 1 := Real.smoothTransition.one_of_one_le
          ((le_div_iff₀ (by linarith)).mpr (by linarith))
        have hNB_gt : normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) =
            ContinuousLinearMap.id ℝ Euc2 := by
          ext v; rw [hNB_eq, hα₁1, hP_one u hu_d hu_R 1 le_rfl]; simp [sub_smul]
        rw [hNB_gt]; exact Function.bijective_id
    rw [bijective_iff_det_ne_zero_A8, det_blockUpper_euc4_A8 _ hH₂_tan,
      ← bijective_iff_det_ne_zero_A8]
    exact hNB_bij
  -- Glue `D'.disc.extMap` (`‖u‖ < a₁`) and `Φ_w ∘ H₂` (`a₀' < ‖u‖ < R₃`):
  let G_bl : Euc4 → M := fun q =>
    if ‖(euc4ToEuc2Prod q).1‖ < a₁ then D'.disc.extMap q else Φ_w (H₂ q)
  have hOverlap (q : Euc4) (h1 : a₀' ≤ ‖(euc4ToEuc2Prod q).1‖)
      (h2 : ‖(euc4ToEuc2Prod q).1‖ ≤ a₁) (hv : ‖(euc4ToEuc2Prod q).2‖ < ε₂) :
      Φ_w (H₂ q) = D'.disc.extMap q := by
    have hq_WH₂ := hmem_WH₂ q h1 (by linarith) hv
    have hα₂0 : α₂ (euc4ToEuc2Prod q).1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hα₁0 : α₁ (euc4ToEuc2Prod q).1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have htw_id : twistMap q = q := by
      dsimp only [twistMap]
      rw [hα₁0, hP_zero _ (by linarith) (by linarith) 0 le_rfl, ContinuousLinearMap.id_apply,
        euc2ProdToEuc4_euc4ToEuc2Prod]
    have hH₂_eq : H₂ q = H q := by
      change (1 - α₂ (euc4ToEuc2Prod q).1) • H (twistMap q) + α₂ (euc4ToEuc2Prod q).1 • q = H q
      rw [hα₂0, htw_id]; simp
    rw [hH₂_eq]
    exact hΦw_right _ (show D'.disc.extMap q ∈ V_w by simpa [W_H₀, htw_id] using hq_WH₂.1.2)
  have hG_eq_col (q : Euc4) (h1 : a₀' < ‖(euc4ToEuc2Prod q).1‖)
      (h2 : ‖(euc4ToEuc2Prod q).1‖ < R₃) (hv : ‖(euc4ToEuc2Prod q).2‖ < ε₂) :
      G_bl q = Φ_w (H₂ q) := by
    dsimp only [G_bl]; split_ifs with hlt
    · exact (hOverlap q h1.le hlt.le hv).symm
    · rfl
  let U_gl : Set Euc4 := {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε₂}
  have hUgl_o : IsOpen U_gl :=
    (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
  have hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_bl U_gl := by
    intro q hq
    by_cases hlt : ‖(euc4ToEuc2Prod q).1‖ < a₁
    · have hev : G_bl =ᶠ[𝓝 q] D'.disc.extMap := Filter.eventually_of_mem
        ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).mem_nhds hlt)
        fun z hz => ite_eq_left_iff.mpr fun h => (h hz).elim
      exact (D'.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hgt : a₀' < ‖(euc4ToEuc2Prod q).1‖ := ha₀'_lt.trans_le (le_of_not_gt hlt)
      have hOq : IsOpen {z : Euc4 | a₀' < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod z).2‖ < ε₂} :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
      have hev : G_bl =ᶠ[𝓝 q] (Φ_w ∘ H₂) := Filter.eventually_of_mem
        (hOq.mem_nhds ⟨hgt, hq.1, hq.2⟩) fun z hz => hG_eq_col z hz.1 hz.2.1 hz.2.2
      have hq_WH₂ := hmem_WH₂ q hgt.le hq.1.le hq.2
      exact (((hΦw_cd.contMDiffAt (hUw_o.mem_nhds hq_WH₂.2)).comp q
        (hH₂_cd.contDiffAt (hWtw_o.mem_nhds hq_WH₂.1)).contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hG_core (u : Euc2) (hu : ‖u‖ < R₃) :
      G_bl (euc2ProdToEuc4 (u, 0)) = discCoreMap4D D'.disc u := by
    by_cases hlt : ‖u‖ < a₁
    · exact ite_eq_left_iff.mpr fun h => (h (by simpa using hlt)).elim
    · have hgt : a₀' < ‖u‖ := ha₀'_lt.trans_le (le_of_not_gt hlt)
      rw [hG_eq_col _ (by simpa using hgt) (by simpa using hu) (by simpa using hε₂_pos),
        hH₂_zero u (by linarith) (by linarith), ← hCore_w u (by linarith) (by linarith)]
      rfl
  -- Shrink normal radius `ε_bl ∈ (0, ε₂]` so `G_bl (u, v) ∈ Ω_star` for all `‖u‖ ≤ 1, ‖v‖ < ε_bl`:
  let K_disk : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKdisk_cpt : IsCompact K_disk :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨ε_Ω, hεΩ_pos, hεΩ_sub⟩ := hKdisk_cpt.exists_thickening_subset_open
    (hG_cd.continuousOn.isOpen_inter_preimage hUgl_o hΩo) (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hv0 : v = 0 := hv; subst hv0
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      refine ⟨⟨by simpa using hu1.trans_lt h1R₃, by simpa using hε₂_pos⟩, ?_⟩
      change G_bl (euc2ProdToEuc4 (u, 0)) ∈ Ω_star
      rw [hG_core u (hu1.trans_lt h1R₃), discCoreMap4D_eq_core D'.disc ⟨u, hu⟩]
      exact hΩ_core (mem_range_self _))
  let ε_bl := min ε₂ ε_Ω
  have hεbl_pos : 0 < ε_bl := lt_min hε₂_pos hεΩ_pos
  have hεbl_le2 : ε_bl ≤ ε₂ := min_le_left _ _
  have hεbl_leΩ : ε_bl ≤ ε_Ω := min_le_right _ _
  refine ⟨a₁, a₄, R₃, ε_bl, G_bl, by linarith, by linarith, ha₄1, h1R₃, by linarith, hεbl_pos,
    hG_cd.mono (by exact fun _ hq => ⟨hq.1, hq.2.trans_le hεbl_le2⟩), hG_core, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    by_cases hlt : ‖u‖ < a₁
    · exact ite_eq_left_iff.mpr fun h => (h (by simpa using hlt)).elim
    · dsimp only [G_bl]
      rw [ite_eq_right_iff.mpr fun h => (hlt (by simpa using h)).elim]
      exact hOverlap _ (by simpa using ha₀'_lt.le.trans (le_of_not_gt hlt))
        (by simpa using hu) (by simpa using hv.trans_le hεbl_le2)
  · intro u v h1 h2 hv
    rw [hG_eq_col _ (by simpa using (by linarith : a₀' < ‖u‖)) (by simpa using h2)
      (by simpa using hv.trans_le hεbl_le2)]
    have hα₂1 : α₂ u = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by linarith)).mpr (by linarith))
    simp [H₂, hα₂1, Φ_w, rotMap]
  · intro u hu
    by_cases hlt : ‖u‖ < a₁
    · have hev : G_bl =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] D'.disc.extMap := Filter.eventually_of_mem
        ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).mem_nhds
          (by simpa using hlt)) fun z hz => ite_eq_left_iff.mpr fun h => (h hz).elim
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      exact D'.bij_fderiv (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
    · have hgt : a₀' < ‖u‖ := ha₀'_lt.trans_le (le_of_not_gt hlt)
      have hOq : IsOpen {z : Euc4 | a₀' < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod z).2‖ < ε₂} :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
      have hev : G_bl =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (Φ_w ∘ H₂) := Filter.eventually_of_mem
        (hOq.mem_nhds ⟨by simpa using hgt, by simpa using hu, by simpa using hε₂_pos⟩)
        fun z hz => hG_eq_col z hz.1 hz.2.1 hz.2.2
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      have hq_WH₂ := hmem_WH₂ (euc2ProdToEuc4 (u, 0)) (by simpa using hgt.le)
        (by simpa using hu.le) (by simpa using hε₂_pos)
      have hH₂_diff : DifferentiableAt ℝ H₂ (euc2ProdToEuc4 (u, 0)) :=
        (hH₂_cd.contDiffAt (hWtw_o.mem_nhds hq_WH₂.1)).differentiableAt (by simp)
      have hΦw_c_cd : ContDiffAt ℝ ∞
          (chartAt Euc4 (Φ_w (H₂ (euc2ProdToEuc4 (u, 0)))) ∘ Φ_w)
          (H₂ (euc2ProdToEuc4 (u, 0))) :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
            (mem_chart_source Euc4 _))).comp _ (hΦw_cd.contMDiffAt (hUw_o.mem_nhds hq_WH₂.2)))
      have hch := (hΦw_c_cd.differentiableAt (by simp)).hasFDerivAt.comp _ hH₂_diff.hasFDerivAt
      change Function.Bijective
        (fderiv ℝ ((chartAt Euc4 (Φ_w (H₂ (euc2ProdToEuc4 (u, 0)))) ∘ Φ_w) ∘ H₂) _)
      rw [hch.fderiv]
      exact (hΦw_bij _ hq_WH₂.2).comp (hH₂_bij0 u hgt hu)
  · intro u v hu hv
    refine (hεΩ_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
      ⟨(u, 0), ⟨mem_closedBall_zero_iff.mpr hu, rfl⟩, rfl⟩, ?_⟩)).2
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le u v u 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h
    exact h.trans_lt (hv.trans_le hεbl_leΩ)

end NormalBlockBlend

/-! ## Section 3 — `SmoothCap4D` from a Global Smooth `extMap` -/

section GlobalExtMapCap

/-- Build a `SmoothCap4D b` from any globally smooth `G : Euc4 → M` that is regular along
`ClosedD2 × {0}`, injective on an outer core annulus `{d_i ≤ ‖u‖ ≤ 1}`, keeps `{‖u‖ ≤ d_i}`
disjoint from the boundary circle `S¹`, and maps `ClosedD2 × {0}` into an obstacle-free open
room `Ω_star`, by scaling normal fibers linearly by a small `ρ_th ∈ (0, 1]`. -/
theorem p1bStep2_smoothCap_of_global_extMap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M}
    (G : Euc4 → M) (hG_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G)
    {d_i : ℝ} (hdi1 : d_i < 1)
    (hG_bij : ∀ u ∈ ClosedD2,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G (euc2ProdToEuc4 (u, 0))) ∘ G) (euc2ProdToEuc4 (u, 0))))
    (hAnn_inj : InjOn (fun u : Euc2 => G (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | d_i ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (hIn_disj_bdy : ∀ u : Euc2, ‖u‖ ≤ d_i →
      G (euc2ProdToEuc4 (u, 0)) ∉
        (fun w : Euc2 => G (euc2ProdToEuc4 (w, 0))) '' Metric.sphere 0 1)
    {Ω_star : Set M} (hΩo : IsOpen Ω_star) (hΩ_disj : Disjoint Ω_star K_obs)
    (hΩ_core : (fun u : Euc2 => G (euc2ProdToEuc4 (u, 0))) '' ClosedD2 ⊆ Ω_star) :
    ∃ (ρ_th : ℝ) (b : FramedDiskBoundary M K_obs) (C : SmoothCap4D b),
      0 < ρ_th ∧ ρ_th ≤ 1 ∧
      (∀ z : Euc4, C.disc.extMap z =
        G (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2))) ∧
      range C.disc.framing ⊆ Ω_star := by
  let g : Euc2 → M := fun u => G (euc2ProdToEuc4 (u, 0))
  have hg_cont : Continuous g :=
    hG_cd.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  let K_disk : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKdisk_cpt : IsCompact K_disk :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨U_reg, hUreg_o, hKdisk_reg, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 (K := K_disk) isOpen_univ (subset_univ _)
      hG_cd.contMDiffOn (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; have hv0 : v = 0 := hv; subst hv0; exact hG_bij u hu)
  obtain ⟨ρ_r, hρr_pos, hρr_sub⟩ := hKdisk_cpt.exists_thickening_subset_open
    (hUreg_o.inter (hΩo.preimage hG_cd.continuous)) (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; have hv0 : v = 0 := hv; subst hv0
      exact ⟨hKdisk_reg ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, hΩ_core ⟨u, hu, rfl⟩⟩)
  -- Open injective collar around `{d_i ≤ ‖u‖ ≤ 1} × {0}`:
  let K_ann : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc2 | d_i ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc2)})
  have hKann_cpt : IsCompact K_ann :=
    (((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous
  have hKann_sub : K_ann ⊆ U_reg := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hKdisk_reg ⟨(u, v), ⟨mem_closedBall_zero_iff.mpr hu.2, hv⟩, rfl⟩
  have hKann_inj : InjOn G K_ann := by
    rintro _ ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ _ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩ heq
    have hv₁0 : v₁ = 0 := hv₁; have hv₂0 : v₂ = 0 := hv₂; subst hv₁0; subst hv₂0
    have hu12 : u₁ = u₂ := hAnn_inj hu₁ hu₂ heq
    rw [hu12]
  obtain ⟨W_ann, _, hWann_o, hKann_W, _, hG_inj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hKann_cpt hKann_sub hG_cd.contMDiffOn
      hUreg_bij hKann_inj
  obtain ⟨ρ_a, hρa_pos, hρa_sub⟩ := hKann_cpt.exists_thickening_subset_open hWann_o hKann_W
  -- Separate `g '' closedBall 0 d_i` from `g '' sphere 0 1`:
  have hIn_cpt : IsCompact (g '' Metric.closedBall 0 d_i) :=
    (isCompact_closedBall (0 : Euc2) d_i).image hg_cont
  have hBdy_cpt : IsCompact (g '' Metric.sphere 0 1) :=
    (isCompact_sphere (0 : Euc2) 1).image hg_cont
  have hIn_disj : Disjoint (g '' Metric.closedBall 0 d_i) (g '' Metric.sphere 0 1) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hv
    exact hIn_disj_bdy u (mem_closedBall_zero_iff.mp hu) hv
  obtain ⟨η, hη_pos, hη_sub⟩ := hIn_cpt.exists_thickening_subset_open
    hBdy_cpt.isClosed.isOpen_compl (subset_compl_iff_disjoint_right.mpr hIn_disj)
  let O_in := Metric.thickening (η / 2) (g '' Metric.closedBall 0 d_i)
  let O_bdy := Metric.thickening (η / 2) (g '' Metric.sphere 0 1)
  have hO_disj : Disjoint O_in O_bdy := by
    rw [disjoint_left]; intro y hy1 hy2
    obtain ⟨x₁, hx₁, hd₁⟩ := Metric.mem_thickening_iff.mp hy1
    obtain ⟨x₂, hx₂, hd₂⟩ := Metric.mem_thickening_iff.mp hy2
    exact hη_sub (Metric.mem_thickening_iff.mpr
      ⟨x₁, hx₁, (dist_triangle_left x₂ x₁ y).trans_lt (by linarith)⟩) hx₂
  obtain ⟨ρ_in, hρin_pos, hρin_sub⟩ :=
    (((isCompact_closedBall (0 : Euc2) d_i).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      ((show IsOpen O_in from Metric.isOpen_thickening).preimage hG_cd.continuous) (by
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; have hv0 : v = 0 := hv; subst hv0
        exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩)
  obtain ⟨ρ_bdy, hρbdy_pos, hρbdy_sub⟩ :=
    (((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      ((show IsOpen O_bdy from Metric.isOpen_thickening).preimage hG_cd.continuous) (by
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; have hv0 : v = 0 := hv; subst hv0
        exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩)
  -- Pick `ρ_th ∈ (0, 1]` strictly smaller than `ρ_r, ρ_a, ρ_in, ρ_bdy`:
  let m₀ := min (min ρ_r ρ_a) (min ρ_in ρ_bdy)
  have hm₀_pos : 0 < m₀ := lt_min (lt_min hρr_pos hρa_pos) (lt_min hρin_pos hρbdy_pos)
  let ρ_th : ℝ := min 1 (m₀ / 2)
  have hρ_pos : 0 < ρ_th := lt_min zero_lt_one (half_pos hm₀_pos)
  have hρ_le1 : ρ_th ≤ 1 := min_le_left _ _
  have hρ_lt : ρ_th < m₀ := (min_le_right _ _).trans_lt (half_lt_self hm₀_pos)
  have hρ_lt_r : ρ_th < ρ_r := hρ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_lt_a : ρ_th < ρ_a := hρ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_lt_in : ρ_th < ρ_in := hρ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_lt_bdy : ρ_th < ρ_bdy := hρ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let S_ρ : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ Euc2).prodMap (ρ_th • ContinuousLinearMap.id ℝ Euc2)).comp
        euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
  have hS_apply (z : Euc4) :
      S_ρ z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2) := rfl
  have hS_bij : Function.Bijective S_ρ := by
    change Function.Bijective
      (⇑euc2ProdToEuc4CLE_A8 ∘ Prod.map id (fun v : Euc2 => ρ_th • v) ∘
        ⇑euc2ProdToEuc4CLE_A8.symm)
    refine euc2ProdToEuc4CLE_A8.bijective.comp
      ((Function.Bijective.prodMap Function.bijective_id ?_).comp
        euc2ProdToEuc4CLE_A8.symm.bijective)
    exact ⟨fun _ _ h => smul_right_injective Euc2 hρ_pos.ne' h,
      fun v => ⟨ρ_th⁻¹ • v, by simp [smul_smul, mul_inv_cancel₀ hρ_pos.ne']⟩⟩
  let G_th : Euc4 → M := G ∘ S_ρ
  have hGth_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_th :=
    hG_cd.comp S_ρ.contDiff.contMDiff
  have hdist_le (p : StandardHandle) :
      dist (S_ρ (handleToEuc4 p)) (euc2ProdToEuc4 (p.1.1, 0)) ≤ ρ_th := by
    rw [dist_eq_norm, hS_apply]
    have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_th • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ_pos.le] at h
    have h' : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
        ρ_th • (euc4ToEuc2Prod (handleToEuc4 p)).2) - euc2ProdToEuc4 (p.1.1, 0)‖ ≤
        ρ_th * ‖p.2.1‖ := by simpa [handleToEuc4] using h
    exact h'.trans (by nlinarith [mem_closedBall_zero_iff.mp p.2.2])
  have hp_reg (p : StandardHandle) : S_ρ (handleToEuc4 p) ∈ U_reg ∩ G ⁻¹' Ω_star :=
    hρr_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, (hdist_le p).trans_lt hρ_lt_r⟩)
  have hp_ann (p : StandardHandle) (hdi : d_i ≤ ‖p.1.1‖) : S_ρ (handleToEuc4 p) ∈ W_ann :=
    hρa_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨⟨hdi, mem_closedBall_zero_iff.mp p.1.2⟩, rfl⟩, rfl⟩,
      (hdist_le p).trans_lt hρ_lt_a⟩)
  have hGth_Ω : G_th '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ Ω_star := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact (hp_reg p).2
  have hGth_disjK : Disjoint (G_th '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K_obs :=
    hΩ_disj.mono_left hGth_Ω
  have hGth_bij (p : StandardHandle) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G_th (handleToEuc4 p)) ∘ G_th) (handleToEuc4 p)) := by
    have h1 : ContDiffAt ℝ ∞ (chartAt Euc4 (G (S_ρ (handleToEuc4 p))) ∘ G) (S_ρ (handleToEuc4 p)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ hG_cd.contMDiffAt)
    have hch := (h1.differentiableAt (by simp)).hasFDerivAt.comp (handleToEuc4 p) S_ρ.hasFDerivAt
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (G (S_ρ (handleToEuc4 p))) ∘ G) ∘ S_ρ) (handleToEuc4 p))
    rw [hch.fderiv]
    exact (hUreg_bij _ (hp_reg p).1).comp hS_bij
  have hBdy_inj : Injective (fun p : attachingRegion => G_th (handleToEuc4 p.1)) := fun p q heq =>
    Subtype.ext (isEmbedding_handleToEuc4.injective (hS_bij.1 (hG_inj_W
      (hp_ann p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hdi1.le))
      (hp_ann q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hdi1.le)) heq)))
  have _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b : FramedDiskBoundary M K_obs :=
    { map := fun p => G_th (handleToEuc4 p.1)
      isEmbedding := ((hGth_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
        hBdy_inj).isEmbedding
      disjoint_obstacle := hGth_disjK.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let d₀ := cinfFramedDisc_of_bijective_normalExp_manifold b (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 2 ^ 2) G_th hGth_cd.contMDiffOn (fun _ => rfl) hGth_disjK
    (fun p => ⟨chartAt Euc4 (G_th (handleToEuc4 p)),
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _,
      mem_chart_source Euc4 _, hGth_bij p⟩)
  let disc : CInfFramedDisc b :=
    { framing := d₀.framing
      agrees_boundary := d₀.agrees_boundary
      disjoint_K := d₀.disjoint_K
      locally_injective := d₀.locally_injective
      extMap := G_th
      contMDiff_extMap := hGth_cd
      extMap_eq := fun _ => rfl }
  have hOpen_disj :
      Disjoint (disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b.map) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have heq : G_th (handleToEuc4 p) = G_th (handleToEuc4 q.1) := hq.symm
    by_cases hle : ‖p.1.1‖ ≤ d_i
    · have hp_in : G_th (handleToEuc4 p) ∈ O_in := hρin_sub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩,
          (hdist_le p).trans_lt hρ_lt_in⟩)
      have hq_bdy : G_th (handleToEuc4 q.1) ∈ O_bdy := hρbdy_sub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (q.1.1.1, 0), ⟨(q.1.1.1, 0), ⟨q.2, rfl⟩, rfl⟩,
          (hdist_le q.1).trans_lt hρ_lt_bdy⟩)
      exact disjoint_left.mp hO_disj hp_in (heq ▸ hq_bdy)
    · have hpq := isEmbedding_handleToEuc4.injective (hS_bij.1 (hG_inj_W
        (hp_ann p (le_of_not_ge hle))
        (hp_ann q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hdi1.le)) heq))
      have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hlt
      exact lt_irrefl _ hlt
  refine ⟨ρ_th, b, ⟨disc, hGth_bij, hOpen_disj⟩, hρ_pos, hρ_le1, fun _ => rfl, ?_⟩
  rintro _ ⟨p, rfl⟩; exact (hp_reg p).2

end GlobalExtMapCap

#print axioms p1bStep2_extend_restSupport_not_mem_second_circle
#print axioms p1bStep2_goodTowerHits_of_only_stage6_hits
#print axioms p1bStep2_blend_normalBlock_to_rotW
#print axioms p1bStep2_smoothCap_of_global_extMap

end Poincare4DModern.Core
