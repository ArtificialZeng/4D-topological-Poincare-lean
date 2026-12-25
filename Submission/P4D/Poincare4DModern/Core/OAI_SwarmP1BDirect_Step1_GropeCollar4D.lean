import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TMinus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_Height2Model4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3Helpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPrep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 1a): Embedded Cap Upgrade & Grope Outer-Collar Engine
(`OAI_SwarmP1BDirect_Step1_GropeCollar4D`)

Provides the collar-preparation primitives for arbitrary-height smooth model gropes:
1. **`upgrade_embedded_cap_to_height_succ`**: inductively upgrades any embedded `SmoothCap4D b`
   to an embedded `SmoothModelGrope4D b (a + 1)` strictly inside `Set.range C.disc.framing`.
2. **`SmoothModelSurfaceStage4D.replaceOuterBase`**: replaces only `{1/2 < ‖u‖ ≤ 1}` of `S.baseMap`,
   leaving `{‖u‖ ≤ 1/2}`, all punctures, all `torusMap j`, and all `basisA/B` identical.
3. **`collarShrink1D` / `collarShrink4D`**: smooth radial outer-collar shrink diffeomorphisms
   fixing `{‖u‖ ≤ 1/2}` identically and sending `‖u‖ = 1` to `1 - c`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — Inductive Embedded-Cap Upgrade to Arbitrary Height `a + 1` -/

section EmbeddedCapUpgrade

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Inductively upgrades an embedded `SmoothCap4D b` (`Injective C.disc.framing`) to an embedded
`SmoothModelGrope4D b (a + 1)` strictly inside `Set.range C.disc.framing`, with body interior
inside `C.disc.framing '' OpenD2` and caps inside `C.disc.framing '' handleInterior`. -/
theorem upgrade_embedded_cap_to_height_succ {K : Set M} :
    ∀ (a : ℕ) {b : FramedDiskBoundary M K} (C : SmoothCap4D b),
      Function.Injective C.disc.framing →
      ∃ G : SmoothModelGrope4D b (a + 1),
        SmoothModelGrope4D.carrier G ⊆ Set.range C.disc.framing ∧
        SmoothModelGrope4D.bodyCarrier G \ Set.range b.map ⊆
          C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        SmoothModelGrope4D.capsCarrier G ⊆ C.disc.framing '' handleInterior := by
  intro a
  induction a with
  | zero =>
    intro b C hInj
    obtain ⟨G, -, hcar, hbody, hcaps, -, -, -, -, -⟩ := upgrade_embedded_cap_to_height1_A3 C hInj
    exact ⟨G, hcar, hbody, hcaps⟩
  | succ a ih =>
    intro b C hInj
    classical
    obtain ⟨G₁, hG₁_gen, hG₁_car, hG₁_body, hG₁_caps, hInjA, hInjB, -, -, hDisjAB⟩ :=
      upgrade_embedded_cap_to_height1_A3 C hInj
    have hA_ex : ∀ j : Fin G₁.stage.toThickened.genus,
        ∃ GA : SmoothModelGrope4D (G₁.stage.toThickened.basisA j) (a + 1),
          SmoothModelGrope4D.carrier GA ⊆ Set.range (G₁.childA j).disc.framing ∧
          SmoothModelGrope4D.bodyCarrier GA \ Set.range (G₁.stage.toThickened.basisA j).map ⊆
            (G₁.childA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
          SmoothModelGrope4D.capsCarrier GA ⊆ (G₁.childA j).disc.framing '' handleInterior :=
      fun j => ih (G₁.childA j) (hInjA j)
    have hB_ex : ∀ j : Fin G₁.stage.toThickened.genus,
        ∃ GB : SmoothModelGrope4D (G₁.stage.toThickened.basisB j) (a + 1),
          SmoothModelGrope4D.carrier GB ⊆ Set.range (G₁.childB j).disc.framing ∧
          SmoothModelGrope4D.bodyCarrier GB \ Set.range (G₁.stage.toThickened.basisB j).map ⊆
            (G₁.childB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
          SmoothModelGrope4D.capsCarrier GB ⊆ (G₁.childB j).disc.framing '' handleInterior :=
      fun j => ih (G₁.childB j) (hInjB j)
    choose GA hGA_car hGA_body hGA_caps using hA_ex
    choose GB hGB_car hGB_body hGB_caps using hB_ex
    have hFinEq : ∀ j₁ j₂ : Fin G₁.stage.toThickened.genus, j₁ = j₂ := fun j₁ j₂ =>
      Fin.ext (by omega)
    have hGA_open_disj_S : ∀ j,
        Disjoint (SmoothModelGrope4D.bodyCarrier (GA j) \ Set.range (G₁.stage.toThickened.basisA j).map)
          G₁.stage.toThickened.thickening := fun j =>
      (G₁.child_openCaps_disj_body (Sum.inl j)).mono (hGA_body j)
        (subset_union_left.trans subset_union_left)
    have hGB_open_disj_S : ∀ j,
        Disjoint (SmoothModelGrope4D.bodyCarrier (GB j) \ Set.range (G₁.stage.toThickened.basisB j).map)
          G₁.stage.toThickened.thickening := fun j =>
      (G₁.child_openCaps_disj_body (Sum.inr j)).mono (hGB_body j)
        (subset_union_left.trans subset_union_left)
    have hA_inter : ∀ j, SmoothModelGrope4D.bodyCarrier (GA j) ∩ G₁.stage.toThickened.thickening =
        Set.range (G₁.stage.toThickened.basisA j).map := fun j => by
      apply Subset.antisymm
      · intro x ⟨hxB, hxS⟩
        by_contra hnb
        exact Set.disjoint_left.mp (hGA_open_disj_S j) ⟨hxB, hnb⟩ hxS
      · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (GA j))
          (G₁.stage.toThickened.basisA_subset j)
    have hB_inter : ∀ j, SmoothModelGrope4D.bodyCarrier (GB j) ∩ G₁.stage.toThickened.thickening =
        Set.range (G₁.stage.toThickened.basisB j).map := fun j => by
      apply Subset.antisymm
      · intro x ⟨hxB, hxS⟩
        by_contra hnb
        exact Set.disjoint_left.mp (hGB_open_disj_S j) ⟨hxB, hnb⟩ hxS
      · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (GB j))
          (G₁.stage.toThickened.basisB_subset j)
    have hGA_bdy_sub : ∀ j, SmoothModelGrope4D.bodyCarrier (GA j) ⊆ Set.range (G₁.childA j).disc.framing :=
      fun j => subset_union_left.trans (hGA_car j)
    have hGB_bdy_sub : ∀ j, SmoothModelGrope4D.bodyCarrier (GB j) ⊆ Set.range (G₁.childB j).disc.framing :=
      fun j => subset_union_left.trans (hGB_car j)
    have h_openCaps_sub_caps : ∀ {h : ℕ} {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' h),
        SmoothModelGrope4D.openCapsCarrier H ⊆ SmoothModelGrope4D.capsCarrier H := by
      intro h; induction h with
      | zero => intro _ D; exact image_subset_range _ _
      | succ h ihH =>
        intro _ H
        exact union_subset_union (iUnion_mono fun j => ihH (H.childA j))
          (iUnion_mono fun j => ihH (H.childB j))
    have h_open_caps_in_handle : ∀ j,
        (SmoothModelGrope4D.openCapsCarrier (GA j) ⊆ (G₁.childA j).disc.framing '' handleInterior) ∧
        (SmoothModelGrope4D.openCapsCarrier (GB j) ⊆ (G₁.childB j).disc.framing '' handleInterior) :=
      fun j => ⟨(h_openCaps_sub_caps (GA j)).trans (hGA_caps j),
                (h_openCaps_sub_caps (GB j)).trans (hGB_caps j)⟩
    let G : SmoothModelGrope4D b (a + 2) :=
      { stage := G₁.stage
        childA := GA
        childB := GB
        childA_inter_stage := hA_inter
        childB_inter_stage := hB_inter
        child_body_pw := fun x y hxy => by
          cases x with
          | inl j =>
            cases y with
            | inl j' => exact (hxy (congrArg Sum.inl (hFinEq j j'))).elim
            | inr j' => exact (hDisjAB j j').mono (hGA_bdy_sub j) (hGB_bdy_sub j')
          | inr j =>
            cases y with
            | inl j' => exact (hDisjAB j' j).symm.mono (hGB_bdy_sub j) (hGA_bdy_sub j')
            | inr j' => exact (hxy (congrArg Sum.inr (hFinEq j j'))).elim
        child_openCaps_disj_body := fun x => by
          have hhi_open : ∀ {b' : FramedDiskBoundary M K} (D : SmoothCap4D b'),
              D.disc.framing '' handleInterior ⊆ D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            fun D => image_mono (by exact fun p hp => hp.1)
          cases x with
          | inl j =>
            refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
            · exact (G₁.child_openCaps_disj_body (Sum.inl j)).mono
                ((h_open_caps_in_handle j).1.trans (hhi_open _))
                (subset_union_left.trans subset_union_left)
            · refine disjoint_iUnion_right.mpr fun j' => ?_
              rw [hFinEq j' j]
              have h := (GA j).child_openCaps_disj_body
              exact Disjoint.union_left (disjoint_iUnion_left.mpr fun l => h (Sum.inl l))
                (disjoint_iUnion_left.mpr fun l => h (Sum.inr l))
            · refine disjoint_iUnion_right.mpr fun j' =>
                (hDisjAB j j').mono ((h_open_caps_in_handle j).1.trans (image_subset_range _ _))
                  (hGB_bdy_sub j')
          | inr j =>
            refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
            · exact (G₁.child_openCaps_disj_body (Sum.inr j)).mono
                ((h_open_caps_in_handle j).2.trans (hhi_open _))
                (subset_union_left.trans subset_union_left)
            · refine disjoint_iUnion_right.mpr fun j' =>
                (hDisjAB j' j).symm.mono ((h_open_caps_in_handle j).2.trans (image_subset_range _ _))
                  (hGA_bdy_sub j')
            · refine disjoint_iUnion_right.mpr fun j' => ?_
              rw [hFinEq j' j]
              have h := (GB j).child_openCaps_disj_body
              exact Disjoint.union_left (disjoint_iUnion_left.mpr fun l => h (Sum.inl l))
                (disjoint_iUnion_left.mpr fun l => h (Sum.inr l)) }
    have hA_sub_hi : ∀ j, Set.range (G₁.childA j).disc.framing ⊆ C.disc.framing '' handleInterior :=
      fun j => ((subset_iUnion (fun l => Set.range (G₁.childA l).disc.framing) j).trans
        subset_union_left).trans hG₁_caps
    have hB_sub_hi : ∀ j, Set.range (G₁.childB j).disc.framing ⊆ C.disc.framing '' handleInterior :=
      fun j => ((subset_iUnion (fun l => Set.range (G₁.childB l).disc.framing) j).trans
        subset_union_right).trans hG₁_caps
    have hhi_sub_open : C.disc.framing '' handleInterior ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      image_mono (by exact fun p hp => hp.1)
    have hhi_sub_rng : C.disc.framing '' handleInterior ⊆ Set.range C.disc.framing :=
      image_subset_range _ _
    refine ⟨G, ?_, ?_, ?_⟩
    · refine union_subset (union_subset (union_subset ?_ ?_) ?_) (union_subset ?_ ?_)
      · exact (subset_union_left.trans (subset_union_left.trans subset_union_left)).trans hG₁_car
      · exact iUnion_subset fun j => (hGA_bdy_sub j).trans ((hA_sub_hi j).trans hhi_sub_rng)
      · exact iUnion_subset fun j => (hGB_bdy_sub j).trans ((hB_sub_hi j).trans hhi_sub_rng)
      · exact iUnion_subset fun j =>
          (hGA_caps j).trans ((image_subset_range _ _).trans ((hA_sub_hi j).trans hhi_sub_rng))
      · exact iUnion_subset fun j =>
          (hGB_caps j).trans ((image_subset_range _ _).trans ((hB_sub_hi j).trans hhi_sub_rng))
    · rintro x ⟨(hxS | hxA) | hxB, hxnb⟩
      · exact hG₁_body ⟨Or.inl (Or.inl hxS), hxnb⟩
      · rcases mem_iUnion.mp hxA with ⟨j, hj⟩
        exact hhi_sub_open (hA_sub_hi j (hGA_bdy_sub j hj))
      · rcases mem_iUnion.mp hxB with ⟨j, hj⟩
        exact hhi_sub_open (hB_sub_hi j (hGB_bdy_sub j hj))
    · refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
      · exact (hGA_caps j).trans ((image_subset_range _ _).trans (hA_sub_hi j))
      · exact (hGB_caps j).trans ((image_subset_range _ _).trans (hB_sub_hi j))

end EmbeddedCapUpgrade

/-! ## Section 2 — Outer-Base Replacement, Collar Standardization & Radial Shrink -/

section GropeOuterCollar

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma norm_gt_half_in_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g) {p : StandardHandle}
    (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖) : p ∈ puncturedDiscBase g hg := fun j => by
  by_contra hlt; push Not at hlt
  have h1 := punctureBall_norm_lt_quarter hg j hlt.le
  linarith

private lemma norm_gt_quarter_in_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g) {p : StandardHandle}
    (hp : (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖) : p ∈ puncturedDiscBase g hg := fun j => by
  by_contra hlt; push Not at hlt
  have h1 := punctureBall_norm_lt_quarter hg j hlt.le
  linarith

private lemma norm_gt_quarter_strict_puncture {g : ℕ} (hg : 1 ≤ g) {p : StandardHandle}
    (hp : (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖) (j : Fin g) :
    punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖ := by
  by_contra hle; push Not at hle
  have h1 := punctureBall_norm_lt_quarter hg j hle
  linarith

/-- Compactness of the model 4D thickened punctured torus `modelPuncturedTorus4D`. -/
lemma step1_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  refine (hcl.isCompact.prod isCompact_univ).image ?_
  unfold torusThickMap
  exact contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
     ((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))

/-- Replaces only the outer base annulus `{1/2 < ‖u‖ ≤ 1}` of `S : SmoothModelSurfaceStage4D b`,
keeping `{‖u‖ ≤ 1/2}`, all punctures, all `torusMap j`, and all `basisA j, basisB j` **identical**! -/
def SmoothModelSurfaceStage4D.replaceOuterBase
    {K : Set M} {b b' : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (F_new : Euc4 → M) (W_new : Set Euc4)
    (hW_open : IsOpen W_new)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_new W_new)
    (hF_bij : ∀ z ∈ W_new, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_new z) ∘ F_new) z))
    (hBase_sub : handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ⊆ W_new)
    (hF_inj : Set.InjOn F_new (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
    (hF_eq_in : ∀ z ∈ W_new, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 → F_new z = S.baseMap z)
    (hF_b' : ∀ p : attachingRegion, F_new (handleToEuc4 p.1) = b'.map p)
    (hF_K : Disjoint (F_new '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) K)
    (hF_disj_tor : ∀ j : Fin S.toThickened.genus,
      Disjoint
        (F_new '' (handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) < ‖(p.1 : Euc2)‖}))
        (S.torusMap j '' modelPuncturedTorus4D)) :
    SmoothModelSurfaceStage4D b' := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let Pbase : Set StandardHandle := puncturedDiscBase g hg
  let Kbase : Set Euc4 := handleToEuc4 '' Pbase
  have hKbase_cpt : IsCompact Kbase :=
    (isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous
  have hbase_img_cpt : IsCompact (F_new '' Kbase) :=
    hKbase_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hBase_sub)
  have htor_cpt : IsCompact modelPuncturedTorus4D := step1_isCompact_modelPuncturedTorus4D
  have htor_img_cpt : ∀ j : Fin g, IsCompact (S.torusMap j '' modelPuncturedTorus4D) := fun j =>
    htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  let thickSet : Set M := (F_new '' Kbase) ∪ ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D
  have hthick_cpt : IsCompact thickSet :=
    hbase_img_cpt.union (isCompact_iUnion htor_img_cpt)
  have hthick_K : Disjoint thickSet K :=
    Disjoint.union_left hF_K (disjoint_iUnion_left.mpr fun j =>
      S.toThickened.disjoint_K.mono_left (by
        rw [S.thickening_eq]
        exact (subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right))
  have hF_in_eq : ∀ p : StandardHandle, p ∈ Pbase → ‖(p.1 : Euc2)‖ ≤ 1 / 2 →
      F_new (handleToEuc4 p) = S.baseMap (handleToEuc4 p) := fun p hp hle =>
    hF_eq_in (handleToEuc4 p) (hBase_sub ⟨p, hp, rfl⟩) (by simpa [handleToEuc4] using hle)
  have hseam_lt_half : ∀ (j : Fin g) (p : StandardHandle), p ∈ punctureSeam g j →
      ‖(p.1 : Euc2)‖ < 1 / 2 := fun j p hp => by
    have h1 := punctureBall_norm_lt_quarter hg j (le_of_eq hp); linarith
  have hseam_eq_F : ∀ (j : Fin g) (p : StandardHandle), p ∈ punctureSeam g j →
      F_new (handleToEuc4 p) = S.baseMap (handleToEuc4 p) := fun j p hp =>
    hF_in_eq p (punctureSeam_subset_puncturedDiscBase hg j hp) (hseam_lt_half j p hp).le
  have hbase_inter_tor : ∀ j : Fin g,
      (F_new '' Kbase) ∩ (S.torusMap j '' modelPuncturedTorus4D) =
        F_new '' (handleToEuc4 '' punctureSeam g j) := fun j => by
    ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hyT⟩
      have hle : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        exact Set.disjoint_left.mp (hF_disj_tor j) ⟨handleToEuc4 p, ⟨p, hgt, rfl⟩, rfl⟩ hyT
      rw [hF_in_eq p hp hle] at hyT ⊢
      have hmem : S.baseMap (handleToEuc4 p) ∈
          (S.baseMap '' (handleToEuc4 '' Pbase)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩, hyT⟩
      rw [S.base_inter_torus j] at hmem
      rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, (hseam_eq_F j q hq).trans hEq⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hp, rfl⟩, rfl⟩, ?_⟩
      rw [hseam_eq_F j p hp]
      have hmem : S.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g j) :=
        ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
      rw [← S.base_inter_torus j] at hmem
      exact hmem.2
  let intSet' : Set M :=
    F_new '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) ∪
    (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin g, F_new '' (handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hint_open : IsOpen intSet' := by
    let AnnOpen : Set Euc4 :=
      {z : Euc4 | (3 / 8 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
    have hAnn_open : IsOpen AnnOpen :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hAnn_img_open : IsOpen (F_new '' AnnOpen) := by
      obtain ⟨W_e, inv_e, _, hKb_We, _, _, hFWe_o, hinv_cd, hleft, hright⟩ :=
        exists_open_diffeo_of_compact_injOn hW_open hKbase_cpt hBase_sub hF_cd hF_bij hF_inj
      have hAnn_We : AnnOpen ⊆ W_e := fun z hz => by
        let p : StandardHandle :=
          (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
           ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2.le⟩)
        exact hKb_We ⟨p, norm_gt_quarter_in_puncturedDiscBase hg
          (by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1]),
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      have hEq : F_new '' AnnOpen = (F_new '' W_e) ∩ inv_e ⁻¹' AnnOpen := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hAnn_We hz, rfl⟩, by rw [mem_preimage, hleft z (hAnn_We hz)]; exact hz⟩
        · rintro ⟨hy, hpre⟩
          exact ⟨inv_e y, hpre, hright y hy⟩
      rw [hEq]
      exact hinv_cd.continuousOn.isOpen_inter_preimage hFWe_o hAnn_open
    let K_out_old : Set M := S.baseMap '' (handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖})
    have hKout_cl : IsClosed K_out_old := by
      have hcl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖} :=
        isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
      have hsub : handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖} ⊆ S.baseOpenDom :=
        (image_mono fun p hp => norm_gt_half_in_puncturedDiscBase hg hp).trans S.base_subset_dom
      exact ((hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono hsub)).isClosed
    let U_in : Set M := S.toThickened.intSet \ K_out_old
    have hUin_open : IsOpen U_in := S.toThickened.isOpen_intSet.sdiff hKout_cl
    have hEq_int : intSet' = U_in ∪ (F_new '' AnnOpen) := by
      ext y; constructor
      · rintro ((⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpP⟩, rfl⟩, rfl⟩ | hyT) | hyS)
        · by_cases hlt : ‖(p.1 : Euc2)‖ < 1 / 2
          · left
            have hp_pb : p ∈ Pbase := fun j => (hpP j).le
            have hEqF := hF_in_eq p hp_pb hlt.le
            refine ⟨?_, ?_⟩
            · rw [hEqF, S.intSet_eq]
              exact Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨⟨hp1, hp2⟩, hpP⟩, rfl⟩, rfl⟩)
            · rintro ⟨_, ⟨q, hq, rfl⟩, hEq⟩
              rw [hEqF] at hEq
              have hq_eq := isEmbedding_handleToEuc4.injective
                (S.injOn_base ⟨q, norm_gt_half_in_puncturedDiscBase hg hq, rfl⟩ ⟨p, hp_pb, rfl⟩ hEq)
              have : ‖(q.1 : Euc2)‖ = ‖(p.1 : Euc2)‖ := congrArg (fun a : StandardHandle => ‖(a.1 : Euc2)‖) hq_eq
              have hq' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq
              linarith
          · right
            refine ⟨handleToEuc4 p, ?_, rfl⟩
            change (3 / 8 : ℝ) < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ∧
              ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 ∧ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 1
            rw [euc4ToEuc2Prod_handleToEuc4]
            exact ⟨by linarith [not_lt.mp hlt], mem_ball_zero_iff.mp hp1, mem_ball_zero_iff.mp hp2⟩
        · left
          refine ⟨by rw [S.intSet_eq]; exact Or.inl (Or.inr hyT), ?_⟩
          rintro ⟨_, ⟨q, hq, rfl⟩, hEq⟩
          rcases mem_iUnion.mp hyT with ⟨j, z, hz, hzEq⟩
          have hz_tor : z ∈ modelPuncturedTorus4D := by
            rcases hz with ⟨a, ⟨ha, -⟩, rfl⟩; exact ⟨a, ⟨torusPuncturedInt2D_subset ha, trivial⟩, rfl⟩
          have hmem : S.baseMap (handleToEuc4 q) ∈
              (S.baseMap '' (handleToEuc4 '' Pbase)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
            ⟨⟨handleToEuc4 q, ⟨q, norm_gt_half_in_puncturedDiscBase hg hq, rfl⟩, rfl⟩, z, hz_tor, hzEq.trans hEq.symm⟩
          rw [S.base_inter_torus j] at hmem
          rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
          have hqp := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨p, punctureSeam_subset_puncturedDiscBase hg j hp, rfl⟩
              ⟨q, norm_gt_half_in_puncturedDiscBase hg hq, rfl⟩ hpEq)
          have hlt := hseam_lt_half j p hp
          have hq' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq
          rw [hqp] at hlt; linarith
        · left
          rcases mem_iUnion.mp hyS with ⟨j, _, ⟨p, ⟨hp_s, hp_v⟩, rfl⟩, rfl⟩
          have hEqF := hseam_eq_F j p hp_s
          refine ⟨?_, ?_⟩
          · rw [hEqF, S.intSet_eq]
            exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 p, ⟨p, ⟨hp_s, hp_v⟩, rfl⟩, rfl⟩)
          · rintro ⟨_, ⟨q, hq, rfl⟩, hEq⟩
            rw [hEqF] at hEq
            have hqp := isEmbedding_handleToEuc4.injective
              (S.injOn_base ⟨q, norm_gt_half_in_puncturedDiscBase hg hq, rfl⟩
                ⟨p, punctureSeam_subset_puncturedDiscBase hg j hp_s, rfl⟩ hEq)
            have hlt := hseam_lt_half j p hp_s
            have hq' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq
            rw [← hqp] at hlt; linarith
      · rintro (⟨hyIn, hynOut⟩ | ⟨z, hz, rfl⟩)
        · rw [S.intSet_eq] at hyIn
          rcases hyIn with (⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpP⟩, rfl⟩, rfl⟩ | hyT) | hyS
          · have hlt : ‖(p.1 : Euc2)‖ < 1 / 2 := by
              by_contra hge; push Not at hge
              exact hynOut ⟨handleToEuc4 p, ⟨p, hge, rfl⟩, rfl⟩
            exact Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨⟨hp1, hp2⟩, hpP⟩, rfl⟩,
              hF_in_eq p (fun j => (hpP j).le) hlt.le⟩)
          · exact Or.inl (Or.inr hyT)
          · rcases mem_iUnion.mp hyS with ⟨j, _, ⟨p, ⟨hp_s, hp_v⟩, rfl⟩, rfl⟩
            exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 p, ⟨p, ⟨hp_s, hp_v⟩, rfl⟩, hseam_eq_F j p hp_s⟩)
        · let p : StandardHandle :=
            (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
             ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2.le⟩)
          have hp_eq : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
          exact Or.inl (Or.inl ⟨handleToEuc4 p,
            ⟨p, ⟨⟨mem_ball_zero_iff.mpr hz.2.1, mem_ball_zero_iff.mpr hz.2.2⟩,
              norm_gt_quarter_strict_puncture hg (by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1])⟩, rfl⟩,
            by rw [hp_eq]⟩)
    rw [hEq_int]; exact hUin_open.union hAnn_img_open
  have hint_sub : intSet' ⊆ thickSet := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact (image_mono (image_mono fun p hp => fun j => (hp.2 j).le)).trans subset_union_left
    · exact (iUnion_mono fun j => image_mono (show modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D from
        fun _ ⟨q, ⟨hq, _⟩, hEq⟩ => ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, hEq⟩)).trans subset_union_right
    · exact (iUnion_subset fun j => image_mono (image_mono (by
      exact fun p hp =>
        punctureSeam_subset_puncturedDiscBase hg j (by exact hp.1)))).trans subset_union_left
  let coreSet : Set M :=
    F_new '' (handleToEuc4 '' (Pbase ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
    ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore
  have hcore_cpt : IsCompact coreSet := by
    have hc_b : IsCompact (handleToEuc4 '' (Pbase ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) :=
      ((isCompact_puncturedDiscBase g hg).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hc_t : IsCompact modelPuncturedTorusCore := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
      have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
         (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcont : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) := by
        unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        exact contDiff_euc2ProdToEuc4.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      exact hcl.isCompact.image hcont
    exact (hc_b.image_of_continuousOn (hF_cd.continuousOn.mono ((image_mono inter_subset_left).trans hBase_sub))).union
      (isCompact_iUnion fun j => hc_t.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono
        ((show modelPuncturedTorusCore ⊆ modelPuncturedTorus4D from by
          rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩).trans
          (S.torus_subset_dom j))))
  have hcore_sub : coreSet ⊆ thickSet :=
    union_subset ((image_mono (image_mono inter_subset_left)).trans subset_union_left)
      ((iUnion_mono fun j => image_mono (show modelPuncturedTorusCore ⊆ modelPuncturedTorus4D from
        fun _ ⟨q, hq, hEq⟩ => ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, hEq⟩)).trans subset_union_right)
  have hcore_trace : IsSmooth2DTrace coreSet := by
    let emb0 : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (x, 0)
    have hemb0_cd : ContDiff ℝ ∞ emb0 := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
    let Ab : Set Euc2 := {x : Euc2 | ‖x‖ ≤ 1 ∧ ∀ j : Fin g, punctureRadius g ≤ ‖x - punctureCenter g j‖}
    have hAb_eq : F_new '' (handleToEuc4 '' (Pbase ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) =
        (F_new ∘ emb0) '' Ab := by
      ext y; constructor
      · rintro ⟨_, ⟨q, ⟨hqp, hqv⟩, rfl⟩, rfl⟩
        refine ⟨q.1.1, ⟨mem_closedBall_zero_iff.mp q.1.2, hqp⟩, ?_⟩
        change F_new (euc2ProdToEuc4 (q.1.1, 0)) = F_new (handleToEuc4 q)
        unfold handleToEuc4; rw [show (q.2 : Euc2) = 0 from hqv]
      · rintro ⟨x, ⟨hx1, hxp⟩, rfl⟩
        exact ⟨handleToEuc4 (⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨(⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hxp, rfl⟩, rfl⟩, rfl⟩
    have hAb_sub : Ab ⊆ emb0 ⁻¹' W_new := fun x hx =>
      hBase_sub ⟨(⟨x, mem_closedBall_zero_iff.mpr hx.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hx.2, rfl⟩
    have hbase_tr : IsSmooth2DTrace (F_new '' (handleToEuc4 '' (Pbase ∩ {q : StandardHandle | (q.2 : Euc2) = 0}))) := by
      rw [hAb_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 (hW_open.preimage hemb0_cd.continuous) hAb_sub
        (hF_cd.comp hemb0_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have htor_tr : IsSmooth2DTrace (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore) :=
      fun e he K₁ hK₁c hK₁s =>
        let ⟨m, u, f, hd, hsub⟩ := S.toThickened.isSmooth2DTrace_core e he K₁ hK₁c hK₁s
        ⟨m, u, f, hd, (image_mono (inter_subset_inter_left K₁
          (by rw [S.coreSurface_eq]; exact subset_union_right))).trans hsub⟩
    exact hbase_tr.union htor_tr
  have hbasis_not_int : ∀ (j : Fin g) (x : M),
      x ∈ (S.torusMap j '' modelPuncturedTorus4D) \ S.toThickened.intSet → x ∉ intSet' := by
    intro j x ⟨hxT, hxni⟩ hxIn'
    rcases hxIn' with (⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpP⟩, rfl⟩, rfl⟩ | hyT) | hyS
    · have hle : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        exact Set.disjoint_left.mp (hF_disj_tor j) ⟨handleToEuc4 p, ⟨p, hgt, rfl⟩, rfl⟩ hxT
      exact hxni (by rw [hF_in_eq p (fun l => (hpP l).le) hle, S.intSet_eq]
                     exact Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨⟨hp1, hp2⟩, hpP⟩, rfl⟩, rfl⟩))
    · exact hxni (by rw [S.intSet_eq]; exact Or.inl (Or.inr hyT))
    · rcases mem_iUnion.mp hyS with ⟨j', _, ⟨p, ⟨hp_s, hp_v⟩, rfl⟩, rfl⟩
      exact hxni (by rw [hseam_eq_F j' p hp_s, S.intSet_eq]
                     exact Or.inr (mem_iUnion.mpr ⟨j', handleToEuc4 p, ⟨p, ⟨hp_s, hp_v⟩, rfl⟩, rfl⟩))
  let T' : ThickenedSurface4D b' :=
    { genus := g
      thickening := thickSet
      isCompact_thickening := hthick_cpt
      disjoint_K := hthick_K
      bdry_subset := fun _ ⟨p, hp⟩ => by
        rw [← hp, ← hF_b' p]
        exact Or.inl ⟨handleToEuc4 p.1,
          ⟨p.1, norm_gt_half_in_puncturedDiscBase hg (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩, rfl⟩
      intSet := intSet'
      isOpen_intSet := hint_open
      intSet_subset := hint_sub
      coreSurface := coreSet
      isCompact_coreSurface := hcore_cpt
      coreSurface_subset := hcore_sub
      isSmooth2DTrace_core := hcore_trace
      core_bdry_subset := fun _ ⟨z, _, hz⟩ => by
        let p : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
        rw [← hz]; change b'.map p ∈ coreSet; rw [← hF_b' p]
        exact Or.inl ⟨handleToEuc4 p.1,
          ⟨p.1, ⟨norm_gt_half_in_puncturedDiscBase hg (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩, rfl⟩, rfl⟩
      basisA := S.toThickened.basisA
      basisB := S.toThickened.basisB
      basisA_subset := fun j =>
        ((S.basisA_subset_bdry j).trans sdiff_subset).trans
          ((subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right)
      basisB_subset := fun j =>
        ((S.basisB_subset_bdry j).trans sdiff_subset).trans
          ((subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right)
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  exact
    { toThickened := T'
      genus_pos := hg
      baseMap := F_new
      baseOpenDom := W_new
      isOpen_baseOpenDom := hW_open
      contMDiffOn_baseMap := hF_cd
      bij_fderiv_baseMap := hF_bij
      base_subset_dom := hBase_sub
      injOn_base := hF_inj
      agrees_b := hF_b'
      torusMap := S.torusMap
      torusOpenDom := S.torusOpenDom
      isOpen_torusOpenDom := S.isOpen_torusOpenDom
      contMDiffOn_torusMap := S.contMDiffOn_torusMap
      bij_fderiv_torusMap := S.bij_fderiv_torusMap
      torus_subset_dom := S.torus_subset_dom
      injOn_torus := S.injOn_torus
      torus_pw_disjoint := S.torus_pw_disjoint
      seamParam := S.seamParam
      seam_glue := fun j p => by
        have hps : punctureSeamMap g hg j p ∈ punctureSeam g j := by
          change ‖(punctureCenter g j + punctureRadius g • p.1.1.1) - punctureCenter g j‖ = punctureRadius g
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        rw [hseam_eq_F j _ hps]; exact S.seam_glue j p
      base_inter_torus := hbase_inter_tor
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := rfl
      basisA_subset_bdry := fun j x hx =>
        ⟨(S.basisA_subset_bdry j hx).1, hbasis_not_int j x (S.basisA_subset_bdry j hx)⟩
      basisB_subset_bdry := fun j x hx =>
        ⟨(S.basisB_subset_bdry j hx).1, hbasis_not_int j x (S.basisB_subset_bdry j hx)⟩
      basisA_eq := S.basisA_eq
      basisB_eq := S.basisB_eq }

/-- Smooth radial collar-shrink profile `t ↦ t - c * smoothTransition (2 * t - 1)`:
equals `t` for `t ≤ 1/2`, equals `1 - c` at `t = 1`, and has derivative `≥ 1/2 > 0` for `0 ≤ c ≤ 1/32`. -/
def collarShrink1D (c t : ℝ) : ℝ :=
  t - c * Real.smoothTransition (2 * t - 1)

lemma contDiff_collarShrink1D (c : ℝ) : ContDiff ℝ ∞ (collarShrink1D c) :=
  contDiff_id.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma collarShrink1D_eq_self {c t : ℝ} (ht : t ≤ 1 / 2) : collarShrink1D c t = t := by
  unfold collarShrink1D
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma collarShrink1D_one (c : ℝ) : collarShrink1D c 1 = 1 - c := by
  unfold collarShrink1D
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl]; ring

lemma hasDerivAt_collarShrink1D (c t : ℝ) :
    HasDerivAt (collarShrink1D c) (1 - c * (deriv Real.smoothTransition (2 * t - 1) * 2)) t := by
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * t - 1)) (2 * t - 1) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (2 * t - 1)).hasDerivAt
  have hlin : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have hsub := (hasDerivAt_id t).sub ((hst.comp t hlin).const_mul c)
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma deriv_collarShrink1D_ge_half {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 32) (t : ℝ) :
    1 / 2 ≤ 1 - c * (deriv Real.smoothTransition (2 * t - 1) * 2) := by
  have h5 := (abs_le.mp (abs_deriv_smoothTransition_le_five (2 * t - 1))).2
  nlinarith

lemma strictMono_collarShrink1D {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 32) :
    StrictMono (collarShrink1D c) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAt_collarShrink1D c t).deriv]
  linarith [deriv_collarShrink1D_ge_half hc0 hc t]

/-- Smooth 4D radial collar shrink `(u, w) ↦ ((collarShrink1D c ‖u‖ / ‖u‖) • u, w)`, equal to `id` on `{‖u‖ ≤ 1/2}`. -/
def collarShrink4D (c : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  if u = 0 then z else euc2ProdToEuc4 ((collarShrink1D c ‖u‖ * ‖u‖⁻¹) • u, w)

lemma collarShrink4D_eq_self {c : ℝ} {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2) :
    collarShrink4D c z = z := by
  unfold collarShrink4D; dsimp only
  split_ifs with h0
  · rfl
  · rw [collarShrink1D_eq_self hz, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul,
      euc2ProdToEuc4_euc4ToEuc2Prod]

lemma collarShrink4D_norm_fst {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 32) (z : Euc4) :
    ‖(euc4ToEuc2Prod (collarShrink4D c z)).1‖ = collarShrink1D c ‖(euc4ToEuc2Prod z).1‖ := by
  unfold collarShrink4D; dsimp only
  split_ifs with h0
  · rw [h0, norm_zero, collarShrink1D_eq_self (by norm_num)]
  · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul]
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := norm_pos_iff.mpr h0
    have hfpos : 0 < collarShrink1D c ‖(euc4ToEuc2Prod z).1‖ := by
      have hsm := strictMono_collarShrink1D hc0 hc hpos
      rwa [collarShrink1D_eq_self (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsm
    rw [abs_of_pos hfpos, abs_inv, abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

lemma collarShrink4D_snd (c : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (collarShrink4D c z)).2 = (euc4ToEuc2Prod z).2 := by
  unfold collarShrink4D; dsimp only; split_ifs <;> simp

lemma collarShrink4D_unit {c : ℝ} {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ = 1) :
    collarShrink4D c z = euc2ProdToEuc4 ((1 - c) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
  unfold collarShrink4D; dsimp only
  have h0 : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  simp only [h0, ↓reduceIte, hz, collarShrink1D_one, inv_one, mul_one]

lemma contDiff_collarShrink4D (c : ℝ) : ContDiff ℝ ∞ (collarShrink4D c) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 / 2
  · have hev : collarShrink4D c =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hlt] with x hx
      exact collarShrink4D_eq_self hx.le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [not_lt.mp hlt]
    let g : Euc4 → Euc4 := fun x =>
      euc2ProdToEuc4 ((collarShrink1D c ‖(euc4ToEuc2Prod x).1‖ * ‖(euc4ToEuc2Prod x).1‖⁻¹) • (euc4ToEuc2Prod x).1,
        (euc4ToEuc2Prod x).2)
    have hev : collarShrink4D c =ᶠ[𝓝 z] g := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hpos] with x hx
      unfold collarShrink4D g; dsimp only
      have hx0 : (euc4ToEuc2Prod x).1 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hx)
      simp only [hx0, ↓reduceIte]
    have hn : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
      (contDiffAt_norm ℝ (norm_ne_zero_iff.mp hpos.ne')).comp z euc4FstCLM.contDiff.contDiffAt
    have hg : ContDiffAt ℝ ∞ g z :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        ((((((contDiff_collarShrink1D c).contDiffAt.comp z hn).mul (hn.inv hpos.ne')).smul
          euc4FstCLM.contDiff.contDiffAt)).prodMk euc4SndCLM.contDiff.contDiffAt)
    exact hg.congr_of_eventuallyEq hev

lemma collarShrink4D_injective {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 32) :
    Function.Injective (collarShrink4D c) := fun z₁ z₂ hEq => by
  have hn := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  rw [collarShrink4D_norm_fst hc0 hc z₁, collarShrink4D_norm_fst hc0 hc z₂] at hn
  have hr : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ :=
    (strictMono_collarShrink1D hc0 hc).injective hn
  have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
  rw [collarShrink4D_snd, collarShrink4D_snd] at hsnd
  by_cases h0 : (euc4ToEuc2Prod z₁).1 = 0
  · have h0' : (euc4ToEuc2Prod z₂).1 = 0 := norm_eq_zero.mp (hr.symm.trans (by rw [h0, norm_zero]))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext (h0.trans h0'.symm) hsnd]
  · have hpos : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := norm_pos_iff.mpr h0
    have h0' : (euc4ToEuc2Prod z₂).1 ≠ 0 := norm_ne_zero_iff.mp (hr ▸ hpos.ne')
    have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    unfold collarShrink4D at hfst; dsimp only at hfst
    simp only [h0, h0', ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst
    rw [← hr] at hfst
    have hsc_pos : 0 < collarShrink1D c ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹ := by
      have hfpos : 0 < collarShrink1D c ‖(euc4ToEuc2Prod z₁).1‖ := by
        have := strictMono_collarShrink1D hc0 hc hpos
        rwa [collarShrink1D_eq_self (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
      positivity
    have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective Euc2 hsc_pos.ne' hfst
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu hsnd]

lemma collarShrink4D_bijective_fderiv {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 32) (z : Euc4) :
    Function.Bijective (fderiv ℝ (collarShrink4D c) z) := by
  suffices hinj : Function.Injective (fderiv ℝ (collarShrink4D c) z) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 / 2
  · have hev : collarShrink4D c =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hlt] with x hx
      exact collarShrink4D_eq_self hx.le
    rw [hev.fderiv_eq, fderiv_id]; exact Function.injective_id
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [not_lt.mp hlt]
    have hcd := (contDiff_collarShrink4D c).differentiable (by simp) z
    have hw_snd : (euc4ToEuc2Prod w).2 = 0 := by
      have h1 : fderiv ℝ (fun x => (euc4ToEuc2Prod (collarShrink4D c x)).2) z w = 0 := by
        change fderiv ℝ (euc4SndCLM ∘ collarShrink4D c) z w = 0
        rw [fderiv_comp z euc4SndCLM.differentiableAt hcd, ContinuousLinearMap.comp_apply, hw, map_zero]
      have h2 : (fun x => (euc4ToEuc2Prod (collarShrink4D c x)).2) = euc4SndCLM := funext (collarShrink4D_snd c)
      rw [h2, ContinuousLinearMap.fderiv] at h1; exact h1
    have hf_pos : 0 < collarShrink1D c ‖(euc4ToEuc2Prod z).1‖ := by
      have := strictMono_collarShrink1D hc0 hc hpos
      rwa [collarShrink1D_eq_self (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
    have hnorm_fd : HasFDerivAt (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖)
        (innerSL ℝ (collarRadUnit z)) z := by
      have hsq : HasFDerivAt (fun u : Euc2 => ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).1 := by
        have h := (hasFDerivAt_id (euc4ToEuc2Prod z).1).inner ℝ (hasFDerivAt_id (euc4ToEuc2Prod z).1)
        simp only [id_eq] at h
        have hEqf : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => inner ℝ u u := funext fun u => (real_inner_self_eq_norm_sq u).symm
        rw [hEqf]
        have hEqL : fderivInnerCLM ℝ ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).1) ∘SL
            ((ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2)) =
            (2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1 := by
          ext q; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
          rw [real_inner_comm q _]; ring
        rwa [hEqL] at h
      have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')
      rw [Real.sqrt_sq hpos.le] at hsqrt
      have h1 : HasFDerivAt (fun u : Euc2 => ‖u‖)
          (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)) (euc4ToEuc2Prod z).1 := by
        have h := hsqrt.comp_hasFDerivAt (euc4ToEuc2Prod z).1 hsq
        have hEqf : Real.sqrt ∘ (fun u : Euc2 => ‖u‖ ^ 2) = fun u : Euc2 => ‖u‖ :=
          funext fun u => Real.sqrt_sq (norm_nonneg u)
        rw [hEqf] at h
        have hEqL : (1 / (2 * ‖(euc4ToEuc2Prod z).1‖)) • ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) =
            innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) := by
          ext q; simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
          field_simp [hpos.ne']
        rwa [hEqL] at h
      have hcomp := h1.comp z euc4FstCLM.hasFDerivAt
      have hEqCLM : (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)).comp euc4FstCLM =
          innerSL ℝ (collarRadUnit z) := by
        ext q
        change inner ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod q).1 =
          inner ℝ (collarRadUnit z) q
        rw [real_inner_comm (euc4ToEuc2Prod q).1 _, real_inner_comm q _]
        exact (inner_collarRadUnit z q).symm
      rwa [hEqCLM] at hcomp
    have hnorm_comp : HasFDerivAt (fun x : Euc4 => ‖(euc4ToEuc2Prod (collarShrink4D c x)).1‖)
        ((1 - c * (deriv Real.smoothTransition (2 * ‖(euc4ToEuc2Prod z).1‖ - 1) * 2)) •
          innerSL ℝ (collarRadUnit z)) z := by
      have h := (hasDerivAt_collarShrink1D c ‖(euc4ToEuc2Prod z).1‖).comp_hasFDerivAt z hnorm_fd
      convert h using 1; ext x; exact collarShrink4D_norm_fst hc0 hc x
    have hnorm_d0 : fderiv ℝ (fun x : Euc4 => ‖(euc4ToEuc2Prod (collarShrink4D c x)).1‖) z w = 0 := by
      have hfz_pos : 0 < ‖(euc4ToEuc2Prod (collarShrink4D c z)).1‖ := by
        rw [collarShrink4D_norm_fst hc0 hc z]; exact hf_pos
      have hdiff_n : DifferentiableAt ℝ (fun y : Euc4 => ‖(euc4ToEuc2Prod y).1‖) (collarShrink4D c z) :=
        ((contDiffAt_norm ℝ (n := ∞) (norm_ne_zero_iff.mp hfz_pos.ne')).comp (collarShrink4D c z)
          euc4FstCLM.contDiff.contDiffAt).differentiableAt (by simp)
      change fderiv ℝ ((fun y : Euc4 => ‖(euc4ToEuc2Prod y).1‖) ∘ collarShrink4D c) z w = 0
      rw [fderiv_comp z hdiff_n hcd, ContinuousLinearMap.comp_apply, hw, map_zero]
    rw [hnorm_comp.fderiv] at hnorm_d0
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hnorm_d0
    have hd_pos : 0 < 1 - c * (deriv Real.smoothTransition (2 * ‖(euc4ToEuc2Prod z).1‖ - 1) * 2) := by
      linarith [deriv_collarShrink1D_ge_half hc0 hc ‖(euc4ToEuc2Prod z).1‖]
    have hwr : inner ℝ (collarRadUnit z) w = 0 := (mul_eq_zero.mp hnorm_d0).resolve_left hd_pos.ne'
    have hfst_d0 : fderiv ℝ (fun x => (euc4ToEuc2Prod (collarShrink4D c x)).1) z w = 0 := by
      change fderiv ℝ (euc4FstCLM ∘ collarShrink4D c) z w = 0
      rw [fderiv_comp z euc4FstCLM.differentiableAt hcd, ContinuousLinearMap.comp_apply, hw, map_zero]
    let sc : Euc4 → ℝ := fun x => collarShrink1D c ‖(euc4ToEuc2Prod x).1‖ * ‖(euc4ToEuc2Prod x).1‖⁻¹
    have hsc_fd : HasFDerivAt sc
        (((1 - c * (deriv Real.smoothTransition (2 * ‖(euc4ToEuc2Prod z).1‖ - 1) * 2)) * ‖(euc4ToEuc2Prod z).1‖⁻¹ +
          collarShrink1D c ‖(euc4ToEuc2Prod z).1‖ * (-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹)) •
          innerSL ℝ (collarRadUnit z)) z := by
      have h1 := (hasDerivAt_collarShrink1D c ‖(euc4ToEuc2Prod z).1‖).comp_hasFDerivAt z hnorm_fd
      have h2 := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt z hnorm_fd
      have h3 : HasFDerivAt sc _ z := h1.mul h2
      convert h3 using 1
      ext q
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
      ring
    have hev_fst : (fun x => (euc4ToEuc2Prod (collarShrink4D c x)).1) =ᶠ[𝓝 z]
        (fun x => sc x • (euc4ToEuc2Prod x).1) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hpos] with x hx
      unfold collarShrink4D sc; dsimp only
      have hx0 : (euc4ToEuc2Prod x).1 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hx)
      simp only [hx0, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hprod_fd : HasFDerivAt (fun x => sc x • (euc4ToEuc2Prod x).1) _ z :=
      hsc_fd.smul euc4FstCLM.hasFDerivAt
    rw [hev_fst.fderiv_eq, hprod_fd.fderiv] at hfst_d0
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, hwr, mul_zero, zero_smul, add_zero] at hfst_d0
    change sc z • (euc4ToEuc2Prod w).1 = 0 at hfst_d0
    have hsc_pos : 0 < sc z := by dsimp only [sc]; positivity
    have hw_fst : (euc4ToEuc2Prod w).1 = 0 := (smul_eq_zero.mp hfst_d0).resolve_left hsc_pos.ne'
    have hw0 : euc4ToEuc2Prod w = (0, 0) := Prod.ext hw_fst hw_snd
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, hw0]
    exact euc2ProdToEuc4CLM.map_zero

end GropeOuterCollar

end Poincare4DModern.Core
