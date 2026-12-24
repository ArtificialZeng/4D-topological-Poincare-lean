import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorTorus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymBalance4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ProperAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FactoryClearance4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FinitePrep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# V2 Assembly — Exterior Core Body, Collar Standardization & Balanced Dual Contraction (`OAI_SwarmSep_V2Assembly_ExteriorCaps4D`)

Builds the clean geometric bridge directly on top of the hot compiled `.olean`s
`OAI_SwarmSep_ExteriorCollar4D`, `OAI_SwarmSep_ExteriorTorus4D`, `OAI_SwarmSep_AsymBalance4D`,
and `OAI_SwarmSep_ProperAssembly4D`:

1. **Exterior Core Body (`extCoreBody`)**:
   Compact union of the Stage-1 punctured tori and all Stage-2 thickenings of a
   `SmoothModelHeight2Grope4D`, strictly disjoint from `OG.b_W k`, `OG.obstacleWExt`,
   all `Q.dual l`, and all foreign `bodyCarrier`s, and lying inside `interior (N₀ k)`
   and `r ⁻¹' sepShellBand δ_out (sepGropeShell OG k)`.
2. **Stage-2 Dual Cap Indexing & V3 Exterior Collar Standardization**:
   `height2CapDualIndex`, `height2CapHandle`, `height2CapSide`, and
   `exists_v3_standardized_extCollar_cap`, lifting `exists_cap_standardized_extCollar_ST`
   into any V3 ambient working room while preserving full body/dual/obstacle clearance,
   all double points, transverse signs, finiteness, triple-freeness, and `discSelfInterSignSum`.
3. **Complete Exterior Linking Torus + Balanced Dual Contraction (`exists_v3_exterior_dual_contraction_ST`)**:
   Combines `exists_v3_standardized_extCollar_cap`, `exists_exterior_torus_stage_ST`,
   `asymmetricContractSurfaceStageA_balanced`, and normal thinning to produce an embedded
   meridional cap `D_merid` and a balanced (`discSelfInterSignSum = 0`), self-transverse,
   finite, triple-free contraction cap `D_contr` on the same exterior boundary `b_merid`,
   with `D_merid ∪ D_contr` lying 100% strictly outside EVERY grope body, `OG.obstacleWExt`,
   every `Q.dual`, and any disjoint closed obstacle, with disjoint open interiors and a
   unique transverse hit of `|sign| = 1` between `D_merid` and `D_self_std`.
4. **Minimal Finite-Batch Local Surgery Interface (`V2AssemblyLocalBatchSepHyp`)**:
   Isolates the exact finite-batch exterior cap-separation + balancing step consumed by
   the unconditional global two-round shell scheduler (`OAI_SwarmSep_V2Assembly_GlobalSep4D`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Part 1 — Exterior Core Body `extCoreBody` & Exact Clearances -/

section ExtCoreBody

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- Compactness of `modelPuncturedTorus4D`. -/
lemma v2Asm_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  refine (hcl.isCompact.prod isCompact_univ).image ?_
  unfold torusThickMap
  exact contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
     ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))

/-- The compact sub-body of a `SmoothModelHeight2Grope4D` carrying every Stage-1 torus handle
and every Stage-2 surface stage (everything needed by exterior torus constructions, while
strictly avoiding the outer attaching seam `range b.map` and every `Q.dual`). -/
def extCoreBody (G : SmoothModelHeight2Grope4D b) : Set M :=
  (⋃ j : Fin G.stage1.toThickened.genus, G.stage1.torusMap j '' modelPuncturedTorus4D) ∪
  (⋃ j : Fin G.stage1.toThickened.genus, (G.stage2A j).toThickened.thickening) ∪
  (⋃ j : Fin G.stage1.toThickened.genus, (G.stage2B j).toThickened.thickening)

lemma isCompact_extCoreBody (G : SmoothModelHeight2Grope4D b) :
    IsCompact (extCoreBody G) := by
  refine ((isCompact_iUnion fun j => v2Asm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    ((G.stage1.contMDiffOn_torusMap j).continuousOn.mono (G.stage1.torus_subset_dom j))).union
    (isCompact_iUnion fun j => (G.stage2A j).toThickened.isCompact_thickening)).union
    (isCompact_iUnion fun j => (G.stage2B j).toThickened.isCompact_thickening)

lemma extCoreBody_subset_bodyCarrier (G : SmoothModelHeight2Grope4D b) :
    extCoreBody G ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  refine union_subset (union_subset ?_ ?_) ?_
  · exact iUnion_subset fun j => sepHeight2_rootTorus_subset_body G j
  · exact iUnion_subset fun j =>
      (subset_iUnion (fun l => (G.stage2A l).toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left)
  · exact iUnion_subset fun j =>
      (subset_iUnion (fun l => (G.stage2B l).toThickened.thickening) j).trans subset_union_right

lemma extCoreBody_disjoint_bdy (G : SmoothModelHeight2Grope4D b) :
    Disjoint (extCoreBody G) (range b.map) := by
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
  · exact disjoint_iUnion_left.mpr fun j => torusMap_disjoint_bdy G.stage1 j
  · refine disjoint_iUnion_left.mpr fun j => ?_
    rw [Set.disjoint_left]
    intro x hx2 hxb
    have hmem : x ∈ (G.stage2A j).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hx2, G.stage1.toThickened.bdry_subset hxb⟩
    rw [G.stage2A_inter_stage1 j] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage1 j)
      ((G.stage1.basisA_subset_bdry j hmem).1) hxb
  · refine disjoint_iUnion_left.mpr fun j => ?_
    rw [Set.disjoint_left]
    intro x hx2 hxb
    have hmem : x ∈ (G.stage2B j).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hx2, G.stage1.toThickened.bdry_subset hxb⟩
    rw [G.stage2B_inter_stage1 j] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage1 j)
      ((G.stage1.basisB_subset_bdry j hmem).1) hxb

lemma height2CapBoundary_subset_extCoreBody (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    range (height2CapBoundary G i).map ⊆ extCoreBody G := by
  apply (height2CapBoundary_subset_branch G i).trans
  rcases i with ⟨j, _⟩
  cases j with
  | inl l =>
    exact (subset_iUnion (fun q => (G.stage2A q).toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left)
  | inr l =>
    exact (subset_iUnion (fun q => (G.stage2B q).toThickened.thickening) l).trans
      subset_union_right

end ExtCoreBody

section ExtCoreBodyV3

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

lemma extCoreBody_subset_interior_N0
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (k : OG.κ) :
    extCoreBody (G_W k) ⊆ interior (N₀ k) := fun _ hx =>
  hGW_int k ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
    (extCoreBody_subset_bodyCarrier (G_W k) hx),
    fun hb => Set.disjoint_left.mp (extCoreBody_disjoint_bdy (G_W k)) hx hb⟩

lemma extCoreBody_disjoint_obstacleWExt
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (k : OG.κ) :
    Disjoint (extCoreBody (G_W k)) OG.obstacleWExt := by
  rw [Set.disjoint_left]
  intro _ hx
  exact grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer hN₀_other k
    ⟨hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (extCoreBody_subset_bodyCarrier (G_W k) hx)),
     fun hb => Set.disjoint_left.mp (extCoreBody_disjoint_bdy (G_W k)) hx hb⟩

lemma extCoreBody_disjoint_dual
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k l : OG.κ) :
    Disjoint (extCoreBody (G_W k)) (range (Q.dual l).framing) := by
  by_cases hkl : k = l
  · subst l
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact disjoint_iUnion_left.mpr fun j => sepV3_rootTorus_disjoint_dual Q k k j
    · exact disjoint_iUnion_left.mpr fun j => (Q.dual_higherA_clear k j).symm
    · exact disjoint_iUnion_left.mpr fun j => (Q.dual_higherB_clear k j).symm
  · exact ((Q.dual_foreign_body_clear l k (Ne.symm hkl)).symm).mono_left
      (extCoreBody_subset_bodyCarrier (G_W k))

lemma extCoreBody_disjoint_foreign_body
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    {k l : OG.κ} (hkl : k ≠ l) :
    Disjoint (extCoreBody (G_W k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
  (hBody_pw hkl).mono_left (extCoreBody_subset_bodyCarrier (G_W k))

lemma extCoreBody_subset_band
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) (k : OG.κ) :
    extCoreBody (G_W k) ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
  (extCoreBody_subset_bodyCarrier (G_W k)).trans
    ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
      ((hGW_sub k).trans
        (small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k)))))

end ExtCoreBodyV3

/-! ## Part 2 — Stage-2 Dual Index Algebra & V3 Exterior Collar Standardization -/

section Stage2IndexAndCollar

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- Dual top-cap index on the same Stage-2 handle (`basisA l ↔ basisB l`). -/
def height2CapDualIndex (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    Height2CapIndex G :=
  ⟨i.1, Sum.swap i.2⟩

lemma height2CapDualIndex_invol (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    height2CapDualIndex G (height2CapDualIndex G i) = i := by
  rcases i with ⟨j, a⟩
  cases a <;> rfl

lemma height2CapDualIndex_ne (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    height2CapDualIndex G i ≠ i := by
  rcases i with ⟨j, a⟩
  cases a <;> intro h <;> cases h

/-- Handle index `l` of a top cap on its parent Stage-2 surface `height2BranchStage G i.1`. -/
def height2CapHandle (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    Fin (height2BranchStage G i.1).toThickened.genus :=
  i.2.elim id id

/-- Side flag of a top cap (`false` = `basisA`, `true` = `basisB`). -/
def height2CapSide (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) : Bool :=
  i.2.elim (fun _ => false) (fun _ => true)

lemma height2CapHandle_dual (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    height2CapHandle G (height2CapDualIndex G i) = height2CapHandle G i := by
  rcases i with ⟨j, a⟩
  cases a <;> rfl

lemma height2CapSide_dual (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    height2CapSide G (height2CapDualIndex G i) = !(height2CapSide G i) := by
  rcases i with ⟨j, a⟩
  cases a <;> rfl

lemma height2CapBoundary_eq_torusBasis (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) (p : attachingRegion) :
    (height2CapBoundary G i).map p =
      (height2BranchStage G i.1).torusMap (height2CapHandle G i)
        (if height2CapSide G i then torusBasisBMap p else torusBasisAMap p) := by
  rcases i with ⟨j, a⟩
  cases a with
  | inl l => exact (height2BranchStage G j).basisA_eq l p
  | inr l => exact (height2BranchStage G j).basisB_eq l p

/-- Any Stage-2 torus handle is disjoint from `stage1.thickening` and from every OTHER
Stage-2 branch of `G`. -/
lemma stage2_torus_disjoint_rest_of_body (G : SmoothModelHeight2Grope4D b)
    (br : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus)
    (l : Fin (height2BranchStage G br).toThickened.genus) :
    Disjoint ((height2BranchStage G br).torusMap l '' modelPuncturedTorus4D)
      (G.stage1.toThickened.thickening ∪
        ⋃ br' : {br' : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus // br' ≠ br},
          (height2BranchStage G br'.1).toThickened.thickening) := by
  have hTorSub : (height2BranchStage G br).torusMap l '' modelPuncturedTorus4D ⊆
      (height2BranchStage G br).toThickened.thickening := by
    rw [(height2BranchStage G br).thickening_eq]
    exact (subset_iUnion (fun t => (height2BranchStage G br).torusMap t '' modelPuncturedTorus4D) l).trans
      subset_union_right
  refine Disjoint.union_right ?_ ?_
  · rw [Set.disjoint_left]
    intro x hxT hx1
    have hmem : x ∈ (height2BranchStage G br).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hTorSub hxT, hx1⟩
    have hInter : (height2BranchStage G br).toThickened.thickening ∩ G.stage1.toThickened.thickening =
        range (height2BranchBoundary G br).map := by
      cases br with
      | inl j => exact G.stage2A_inter_stage1 j
      | inr j => exact G.stage2B_inter_stage1 j
    rw [hInter] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy (height2BranchStage G br) l) hxT hmem
  · refine disjoint_iUnion_right.mpr fun ⟨br', hne⟩ => ?_
    have hpw : Disjoint (height2BranchStage G br).toThickened.thickening
        (height2BranchStage G br').toThickened.thickening := by
      have h := G.stage2_pw_disjoint hne.symm
      cases br <;> cases br' <;> exact h
    exact hpw.mono_left hTorSub

/-- Compactness of the rest of `G.bodyCarrier` excluding the single branch `br`. -/
lemma isClosed_rest_of_body (G : SmoothModelHeight2Grope4D b)
    (br : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    IsClosed (G.stage1.toThickened.thickening ∪
      ⋃ br' : {br' : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus // br' ≠ br},
        (height2BranchStage G br'.1).toThickened.thickening) :=
  G.stage1.toThickened.isCompact_thickening.isClosed.union
    (isClosed_iUnion_of_finite fun br' => (height2BranchStage G br'.1).toThickened.isCompact_thickening.isClosed)

/-- Decomposition of `G.bodyCarrier` into branch `br` union the rest of `G.bodyCarrier`. -/
lemma bodyCarrier_subset_branch_union_rest (G : SmoothModelHeight2Grope4D b)
    (br : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    G.toEmbeddedCappedGrope4D.bodyCarrier ⊆
      (height2BranchStage G br).toThickened.thickening ∪
      (G.stage1.toThickened.thickening ∪
        ⋃ br' : {br' : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus // br' ≠ br},
          (height2BranchStage G br'.1).toThickened.thickening) := by
  rintro x ((hx1 | hxA) | hxB)
  · exact Or.inr (Or.inl hx1)
  · rcases mem_iUnion.mp hxA with ⟨j, hj⟩
    by_cases h : Sum.inl j = br
    · subst h; exact Or.inl hj
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨Sum.inl j, h⟩, hj⟩))
  · rcases mem_iUnion.mp hxB with ⟨j, hj⟩
    by_cases h : Sum.inr j = br
    · subst h; exact Or.inl hj
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨Sum.inr j, h⟩, hj⟩))

/-- **V3 Exterior Collar Standardization (`exists_v3_standardized_extCollar_cap`)**:
Standardizes ANY `SmoothCap4D (height2CapBoundary (G_W k) i)` inside an open ambient room
`U_amb` containing `extCoreBody (G_W k)` (and disjoint from `OG.obstacleWExt`, foreign bodies,
and `Q.dual`), ensuring `D_std`'s open interior stays inside `U_amb \ AllBodies`, avoids any
closed `A_avoid` disjoint from `range (height2CapBoundary (G_W k) i).map` on the collar, and
preserves ALL double points, transverse signs, finiteness, triple-freeness, and
`discSelfInterSignSum` identically! -/
theorem exists_v3_standardized_extCollar_cap
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D : SmoothCap4D (height2CapBoundary (G_W k) i))
    (hD_open_body : ∀ l, Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : extCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_open_U : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid)
    (hA_disj : Disjoint A_avoid (range (height2CapBoundary (G_W k) i).map)) :
    ∃ (D_std : SmoothCap4D (height2CapBoundary (G_W k) i)) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ →
        D_std.disc.framing p = D.disc.framing p) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        D_std.disc.framing p =
          (height2BranchStage (G_W k) i.1).torusMap (height2CapHandle (G_W k) i)
            (extBasisModel4D (height2CapSide (G_W k) i) (collarLinMap Λ (handleToEuc4 p)))) ∧
      range D_std.disc.framing ⊆ range D.disc.framing ∪ U_amb ∧
      D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖}) A_avoid ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
        (D.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ}) ∧
      InjOn D_std.disc.framing {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ∧
      (∀ x y : ClosedD2, x ≠ y →
        (D_std.disc.core x = D_std.disc.core y ↔ D.disc.core x = D.disc.core y)) ∧
      (∀ (orient : SmoothOrientation4D M) (x y : ClosedD2), x ≠ y →
        D_std.disc.core x = D_std.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_std.disc) (discCoreMap4D D_std.disc) x.1 y.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1) ∧
      (∀ orient : SmoothOrientation4D M,
        discSelfInterSignSum orient D_std.disc = discSelfInterSignSum orient D.disc) := by
  let S := height2BranchStage (G_W k) i.1
  let h := height2CapHandle (G_W k) i
  let side := height2CapSide (G_W k) i
  let RestBody : Set M := (G_W k).stage1.toThickened.thickening ∪
    ⋃ br' : {br' : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus // br' ≠ i.1},
      (height2BranchStage (G_W k) br'.1).toThickened.thickening
  have hRest_closed : IsClosed RestBody := isClosed_rest_of_body (G_W k) i.1
  have hBdy_sub_tor : range (height2CapBoundary (G_W k) i).map ⊆ S.torusMap h '' modelPuncturedTorus4D := by
    rcases i with ⟨br, a⟩
    cases a with
    | inl l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l).trans sdiff_subset
    | inr l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l).trans sdiff_subset
  have hBdy_disj_rest : Disjoint (range (height2CapBoundary (G_W k) i).map) RestBody :=
    (stage2_torus_disjoint_rest_of_body (G_W k) i.1 h).mono_left hBdy_sub_tor
  let V_col : Set M := U_amb ∩ RestBodyᶜ
  have hVcol_open : IsOpen V_col := hUamb_open.inter hRest_closed.isOpen_compl
  have hVcol_bdy : range (height2CapBoundary (G_W k) i).map ⊆ V_col := fun x hx =>
    ⟨hUamb_core (height2CapBoundary_subset_extCoreBody (G_W k) i hx),
     fun hr => Set.disjoint_left.mp hBdy_disj_rest hx hr⟩
  have hVcol_K : Disjoint V_col OG.obstacleW := hUamb_K.mono_left inter_subset_left
  have hdisjS : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening :=
    (hD_open_body k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1)
  obtain ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ1, hEqIn, hEqCol, hRng, hOpen, hAv, hDisjIn, hInjCol,
      hDPiff, _, hSignEq, hSumEq⟩ :=
    exists_cap_standardized_extCollar_ST S h side D
      (height2CapBoundary_eq_torusBasis (G_W k) i) hdisjS
      V_col hVcol_open hVcol_bdy hVcol_K A_avoid hA_closed hA_disj
  refine ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ1, hEqIn, hEqCol,
    hRng.trans (union_subset_union_right _ inter_subset_left),
    hOpen.trans (union_subset hD_open_U (sdiff_subset.trans inter_subset_left)),
    ?_, hAv, hDisjIn, hInjCol, hDPiff, hSignEq, hSumEq⟩
  intro l
  by_cases hlk : l = k
  · subst hlk
    refine (Disjoint.union_left (hD_open_body l) ?_).mono_left hOpen
    refine (Disjoint.union_right disjoint_sdiff_left ?_).mono_right
      (bodyCarrier_subset_branch_union_rest (G_W l) i.1)
    exact disjoint_compl_left.mono_left (sdiff_subset.trans inter_subset_right)
  · exact (hUamb_foreign l hlk).mono_left
      (hOpen.trans (union_subset hD_open_U (sdiff_subset.trans inter_subset_left)))

end Stage2IndexAndCollar

/-! ## Part 3 — Complete Exterior Linking Torus + Balanced Dual Contraction (`exists_v3_exterior_dual_contraction_ST`) -/

section ExteriorDualContraction

/-- **Unconditional V3 Exterior Linking Torus + Balanced Dual Contraction
(`exists_v3_exterior_dual_contraction_ST`)**:
For any Stage-2 top cap `D_self` on `(G_W k, i)` and its Stage-2 dual cap `D_dual`
on `(G_W k, height2CapDualIndex (G_W k) i)` (with `D_dual` self-transverse, finite, and
triple-free), inside any open working room `U_amb ⊇ extCoreBody (G_W k)` disjoint from
`OG.obstacleW` and all foreign bodies, and avoiding any closed obstacle `Z_avoid` disjoint
from `(S.torusMap h '' modelPuncturedTorus4D) ∪ range D_dual.disc.framing` (and `A_self`
disjoint from `range (height2CapBoundary (G_W k) i).map`), unconditionally constructs:
- standardized caps `D_self_std`, `D_dual_std`,
- an exterior attaching boundary `b_merid : FramedDiskBoundary M OG.obstacleW`,
- a genus-1 exterior torus stage `P₂ : SmoothModelSurfaceStage4D b_merid`,
- an **embedded** meridional cap `D_merid : SmoothCap4D b_merid`, and
- a **balanced** (`discSelfInterSignSum = 0`), self-transverse, finite, triple-free
  contraction cap `D_contr : SmoothCap4D b_merid`,
such that `P₂`, `D_merid`, and `D_contr` lie 100% strictly inside `U_amb \ (AllBodies ∪ Z_avoid)`,
`D_merid` and `D_contr` have disjoint open interiors, and `D_merid.disc.core` meets
`D_self_std.disc.core` at a UNIQUE transverse point `(u_hit, 0)` with `|sign| = 1`! -/
theorem exists_v3_exterior_dual_contraction_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : extCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (Z_avoid : Set M) (hZ_closed : IsClosed Z_avoid)
    (hZ_tor : Disjoint Z_avoid
      ((height2BranchStage (G_W k) i.1).torusMap (height2CapHandle (G_W k) i) '' modelPuncturedTorus4D))
    (hZ_dual : Disjoint Z_avoid (range D_dual.disc.framing))
    (A_self : Set M) (hAs_closed : IsClosed A_self)
    (hAs_disj : Disjoint A_self (range (height2CapBoundary (G_W k) i).map)) :
    ∃ (D_self_std : SmoothCap4D (height2CapBoundary (G_W k) i))
      (D_dual_std : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
      (δ_s δ_d : ℝ)
      (b_merid : FramedDiskBoundary M OG.obstacleW)
      (P₂ : SmoothModelSurfaceStage4D b_merid)
      (D_merid : SmoothCap4D b_merid)
      (D_contr : SmoothCap4D b_merid),
      0 < δ_s ∧ δ_s ≤ 1 / 8 ∧ 0 < δ_d ∧ δ_d ≤ 1 / 8 ∧
      -- Standardized cap collar / double-point / balance preservation:
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ_s → D_self_std.disc.framing p = D_self.disc.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ_d → D_dual_std.disc.framing p = D_dual.disc.framing p) ∧
      D_self_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      D_dual_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_self_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (D_dual_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (D_self_std.disc.framing '' {p : StandardHandle | 1 - δ_s ≤ ‖(p.1 : Euc2)‖}) A_self ∧
      Disjoint (D_dual_std.disc.framing '' {p : StandardHandle | 1 - δ_d ≤ ‖(p.1 : Euc2)‖}) Z_avoid ∧
      (∀ x y : ClosedD2, x ≠ y → (D_self_std.disc.core x = D_self_std.disc.core y ↔ D_self.disc.core x = D_self.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → (D_dual_std.disc.core x = D_dual_std.disc.core y ↔ D_dual.disc.core x = D_dual.disc.core y)) ∧
      discSelfInterSignSum P.orient D_self_std.disc = discSelfInterSignSum P.orient D_self.disc ∧
      discSelfInterSignSum P.orient D_dual_std.disc = discSelfInterSignSum P.orient D_dual.disc ∧
      -- Exterior torus, embedded meridian, and balanced contraction cap clearances:
      P₂.toThickened.thickening ⊆ U_amb ∧
      (∀ l, Disjoint P₂.toThickened.thickening (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint P₂.toThickened.thickening Z_avoid ∧
      range D_merid.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_merid.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_merid.disc.framing) Z_avoid ∧
      Injective D_merid.disc.framing ∧
      range D_contr.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_contr.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_contr.disc.framing) Z_avoid ∧
      Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      Disjoint P₂.toThickened.thickening (range D_self_std.disc.core) ∧
      -- Unique transverse hit of `|sign| = 1` between `D_self_std` and `D_merid`:
      (∃ u_hit : ClosedD2, (u_hit : Euc2) ∈ OpenD2 ∧
        (∀ u q : ClosedD2, D_self_std.disc.core u = D_merid.disc.core q ↔
          u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 ∧
        |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid.disc) u_hit.1 0| = 1) ∧
      -- Exact transversality, finiteness, triple-freeness, and algebraic balance of `D_contr`:
      (∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z) ∧
      discSelfInterSignSum P.orient D_contr.disc = 0 := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let S := height2BranchStage (G_W k) i.1
  let h := height2CapHandle (G_W k) i
  let side := height2CapSide (G_W k) i
  let i_dual := height2CapDualIndex (G_W k) i
  have hTorSubS : S.torusMap h '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun t => S.torusMap t '' modelPuncturedTorus4D) h).trans subset_union_right
  have hBdyDual_sub_tor : range (height2CapBoundary (G_W k) i_dual).map ⊆
      S.torusMap h '' modelPuncturedTorus4D := by
    rcases i with ⟨br, a⟩
    cases a with
    | inl l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l).trans sdiff_subset
    | inr l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l).trans sdiff_subset
  -- Step 1: Standardize `D_self` and `D_dual` collars cleanly inside `U_amb`.
  obtain ⟨D_self_std, δ_s, Λ_s, hδs0, hδs8, hΛs0, hΛs1, hSeIn, hSeCol, _, hSeOpenU, hSeBody,
      hSeAv, _, _, hSeDP, _, hSeSum⟩ :=
    exists_v3_standardized_extCollar_cap k i D_self hSelf_body U_amb hUamb_open hUamb_core
      hUamb_K hUamb_foreign hSelf_open_U A_self hAs_closed hAs_disj
  obtain ⟨D_dual_std, δ_d, Λ_d, hδd0, hδd8, hΛd0, hΛd1, hDuIn, hDuCol, _, hDuOpenU, hDuBody,
      hDuAv, _, _, hDuDP, hDuSignEq, hDuSum⟩ :=
    exists_v3_standardized_extCollar_cap k i_dual D_dual hDual_body U_amb hUamb_open hUamb_core
      hUamb_K hUamb_foreign hDual_open_U Z_avoid hZ_closed (hZ_tor.mono_right hBdyDual_sub_tor)
  have hDuCol' : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual_std.disc.framing p = S.torusMap h (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))) := by
    intro p hp
    have h1 := hDuCol p hp
    have hEqH : height2CapHandle (G_W k) i_dual = h := height2CapHandle_dual (G_W k) i
    have hEqS : height2CapSide (G_W k) i_dual = !side := height2CapSide_dual (G_W k) i
    change D_dual_std.disc.framing p =
      S.torusMap (height2CapHandle (G_W k) i_dual)
        (extBasisModel4D (height2CapSide (G_W k) i_dual) (collarLinMap Λ_d (handleToEuc4 p))) at h1
    rwa [hEqH, hEqS] at h1
  -- `D_dual_std` inherits transversality, finiteness, triple-freeness, and `Z_avoid`-clearance!
  have hDualStd_disj_Z : Disjoint (range D_dual_std.disc.framing) Z_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hz
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ 1 - δ_d
    · rw [hDuIn p hp] at hz
      exact Set.disjoint_left.mp hZ_dual hz ⟨p, rfl⟩
    · exact Set.disjoint_left.mp hDuAv ⟨p, le_of_not_ge hp, rfl⟩ hz
  have hDualStd_sign : ∀ x y : ClosedD2, x ≠ y → D_dual_std.disc.core x = D_dual_std.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual_std.disc) (discCoreMap4D D_dual_std.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    rw [hDuSignEq P.orient x y hxy hEq]
    exact hDual_sign x y hxy ((hDuDP x y hxy).mp hEq)
  have hDualStd_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual_std.disc.core p.1 = D_dual_std.disc.core p.2}.Finite := by
    refine hDual_fin.subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    exact ⟨hxy, (hDuDP x y hxy).mp hEq⟩
  have hDualStd_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual_std.disc.core x = D_dual_std.disc.core y → D_dual_std.disc.core x ≠ D_dual_std.disc.core z := by
    intro x y z hxy hxz hyz hEq hEq2
    exact hDual_nt x y z hxy hxz hyz ((hDuDP x y hxy).mp hEq) ((hDuDP x z hxz).mp hEq2)
  -- Step 2: Open room `V_ext ⊆ U_amb` around `S.torusMap h '' modelPuncturedTorus4D` avoiding
  -- `RestBody` and `Z_avoid`.
  let RestBody : Set M := (G_W k).stage1.toThickened.thickening ∪
    ⋃ br' : {br' : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus // br' ≠ i.1},
      (height2BranchStage (G_W k) br'.1).toThickened.thickening
  have hRest_closed : IsClosed RestBody := isClosed_rest_of_body (G_W k) i.1
  let V_ext : Set M := U_amb ∩ RestBodyᶜ ∩ Z_avoidᶜ
  have hVext_open : IsOpen V_ext := (hUamb_open.inter hRest_closed.isOpen_compl).inter hZ_closed.isOpen_compl
  have hVext_tor : S.torusMap h '' modelPuncturedTorus4D ⊆ V_ext := fun x hx =>
    ⟨⟨hUamb_core (by
        rcases i with ⟨br, _⟩
        cases br with
        | inl j =>
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩))
        | inr j =>
          exact Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩)),
      fun hr => Set.disjoint_left.mp (stage2_torus_disjoint_rest_of_body (G_W k) i.1 h) hx hr⟩,
     fun hz => Set.disjoint_left.mp hZ_tor hz hx⟩
  have hVext_K : Disjoint V_ext OG.obstacleW := hUamb_K.mono_left (inter_subset_left.trans inter_subset_left)
  -- Helper: any subset of `V_ext \ S.thickening` avoids ALL `(G_W l).bodyCarrier`, `Z_avoid`, and lies in `U_amb`!
  have hVext_sdiff_body : ∀ l, Disjoint (V_ext \ S.toThickened.thickening) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      refine (Disjoint.union_right disjoint_sdiff_left ?_).mono_right
        (bodyCarrier_subset_branch_union_rest (G_W l) i.1)
      exact disjoint_compl_left.mono_left (sdiff_subset.trans (inter_subset_left.trans inter_subset_right))
    · exact (hUamb_foreign l hlk).mono_left (sdiff_subset.trans (inter_subset_left.trans inter_subset_left))
  -- Step 3: Build exterior torus stage `P₂`, embedded `D_merid0`, and `K_A` via `exists_exterior_torus_stage_ST`.
  obtain ⟨b_merid, P₂, D_merid0, K_A, ε, η, _hP2g, _hε0, _hη0, _hηε, _hεhi, _hP2img, _hP2bB,
      hP2_sub, hM0_sub, hM0_inj, hM0_disj_P2, hP2_disj_self, hM0_disj_KA,
      hKA_rng_sub, hKA_open_sub, hKA_disj_P2, hHit0, hKA_sign, hKA_fin, hKA_nt⟩ :=
    exists_exterior_torus_stage_ST S h side D_self_std D_dual_std
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1
      hSeCol hDuCol'
      ((hSeBody k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      ((hDuBody k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      V_ext hVext_open hVext_tor hVext_K
  -- Note: `range K_A.disc.framing` lies entirely inside `U_amb \ AllBodies` and avoids `Z_avoid`!
  have hKA_open_body : ∀ l, Disjoint (K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => (hDuBody l).mono_left hKA_open_sub
  have hKA_bdy_sub_P2 : range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆ P₂.toThickened.thickening :=
    P₂.toThickened.basisA_subset ⟨0, P₂.genus_pos⟩
  have hKA_full_body : ∀ l, Disjoint (range K_A.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    ((hKA_open_body l).union_left ((hVext_sdiff_body l).mono_left (hKA_bdy_sub_P2.trans hP2_sub))).mono_left
      (sepCap_range_subset_open_union_boundary K_A)
  have hKA_full_U : range K_A.disc.framing ⊆ U_amb :=
    (sepCap_range_subset_open_union_boundary K_A).trans
      (union_subset (hKA_open_sub.trans hDuOpenU)
        (hKA_bdy_sub_P2.trans (hP2_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left)))))
  have hKA_full_Z : Disjoint (range K_A.disc.framing) Z_avoid :=
    hDualStd_disj_Z.mono_left hKA_rng_sub
  -- Step 4: Thin `K_A` off `range D_merid0.disc.core` (preserving its core map and balance properties!)
  have hM0_core_closed : IsClosed (range D_merid0.disc.core) :=
    (isCompact_range D_merid0.disc.core.continuous).isClosed
  have hP2_tor_disj_M0core : Disjoint (P₂.torusMap ⟨0, P₂.genus_pos⟩ '' modelPuncturedTorus4D)
      (range D_merid0.disc.core) := by
    rw [Set.disjoint_left]
    rintro x hxT ⟨u, rfl⟩
    by_cases hu : (u : Euc2) ∈ OpenD2
    · have hMemP2 : D_merid0.disc.core u ∈ P₂.toThickened.thickening := by
        rw [P₂.thickening_eq]
        exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hxT⟩)
      exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hMemP2
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy P₂ ⟨0, P₂.genus_pos⟩) hxT
        ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
  have hKA_coreBdy_sub : range K_A.disc.core ∪ range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆
      (range D_merid0.disc.core)ᶜ := by
    refine union_subset (fun x hx hM => Set.disjoint_left.mp hM0_disj_KA hM hx) ?_
    exact fun x hx hM => Set.disjoint_left.mp hP2_tor_disj_M0core
      ((P₂.basisA_subset_bdry ⟨0, P₂.genus_pos⟩ hx).1) hM
  obtain ⟨K_A', hKA'_M0, hKA'_rng, hKA'_open, hKA'_coreMap, hKA'_coreEq, _⟩ :=
    K_A.exists_thinning_into_open hM0_core_closed.isOpen_compl hKA_coreBdy_sub
  -- Step 5: Balanced asymmetric contraction of genus-1 `P₂` along `K_A'` in an open neighborhood
  -- `V_P2` of `P₂.torusMap 0 '' modelPuncturedTorus4D` inside `V_ext \ (S.thickening ∪ range D_merid0.core)`!
  have hS_closed : IsClosed S.toThickened.thickening := S.toThickened.isCompact_thickening.isClosed
  let V_P2 : Set M := (V_ext ∩ S.toThickened.thickeningᶜ) ∩ (range D_merid0.disc.core)ᶜ
  have hVP2_open : IsOpen V_P2 := (hVext_open.inter hS_closed.isOpen_compl).inter hM0_core_closed.isOpen_compl
  have hVP2_tor : ∀ j : Fin P₂.toThickened.genus, P₂.torusMap j '' modelPuncturedTorus4D ⊆ V_P2 := by
    intro j x hx
    have hj0 : j = ⟨0, P₂.genus_pos⟩ := Fin.ext (by omega)
    subst hj0
    have hMemP2 : x ∈ P₂.toThickened.thickening := by
      rw [P₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hx⟩)
    exact ⟨hP2_sub hMemP2, fun hM => Set.disjoint_left.mp hP2_tor_disj_M0core hx hM⟩
  have hVP2_K : Disjoint V_P2 OG.obstacleW :=
    hVext_K.mono_left (inter_subset_left.trans inter_subset_left)
  let CA_fam : ∀ j : Fin P₂.toThickened.genus, SmoothCap4D (P₂.toThickened.basisA j) := fun j =>
    (show (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j from Fin.ext (by omega)) ▸ K_A'
  have hCA_eq : ∀ j : Fin P₂.toThickened.genus,
      range (CA_fam j).disc.framing = range K_A'.disc.framing ∧
      (CA_fam j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        K_A'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u, (CA_fam j).disc.core u = K_A'.disc.core u) ∧
      discCoreMap4D (CA_fam j).disc = discCoreMap4D K_A'.disc := by
    intro j
    have hj0 : (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j := Fin.ext (by omega)
    subst hj0
    exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  obtain ⟨D_contr, r_col, hr_col, hContr_col, hContr_rng, hContr_open,
      hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩ :=
    asymmetricContractSurfaceStageA_balanced P.orient P₂ CA_fam
      (fun j => by rw [(hCA_eq j).2.1]; exact hKA_disj_P2.mono_left hKA'_open)
      (fun j₁ j₂ hne => absurd (Fin.ext (by omega)) hne)
      (fun j x y hxy hEq => by
        rw [(hCA_eq j).2.2.2, hKA'_coreMap]
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact hKA_sign P.orient x y hxy hEq hDualStd_sign)
      (fun j => by
        have hF : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ K_A.disc.core p.1 = K_A.disc.core p.2}.Finite :=
          hKA_fin hDualStd_fin
        refine hF.subset ?_
        rintro ⟨x, y⟩ ⟨hxy, hEq⟩
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact ⟨hxy, hEq⟩)
      (fun j x y z hxy hxz hyz hEq hEq2 => by
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 z, hKA'_coreEq x, hKA'_coreEq z] at hEq2
        exact hKA_nt hDualStd_nt x y z hxy hxz hyz hEq hEq2)
      V_P2 hVP2_open hVP2_tor hVP2_K
  -- Check `D_contr` containment and clearances:
  have hContr_U : range D_contr.disc.framing ⊆ U_amb :=
    hContr_rng.trans (union_subset
      (union_subset (hP2_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left)))
        (iUnion_subset fun j => by rw [(hCA_eq j).1]; exact hKA'_rng.trans hKA_full_U))
      (inter_subset_left.trans (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))))
  have hContr_body : ∀ l, Disjoint (range D_contr.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    (Disjoint.union_left
      (Disjoint.union_left ((hVext_sdiff_body l).mono_left hP2_sub)
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact (hKA_full_body l).mono_left hKA'_rng))
      ((hVext_sdiff_body l).mono_left inter_subset_left)).mono_left hContr_rng
  have hContr_Z : Disjoint (range D_contr.disc.framing) Z_avoid :=
    (Disjoint.union_left
      (Disjoint.union_left (disjoint_compl_left.mono_left (hP2_sub.trans (sdiff_subset.trans inter_subset_right)))
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact hKA_full_Z.mono_left hKA'_rng))
      (disjoint_compl_left.mono_left (inter_subset_left.trans (inter_subset_left.trans inter_subset_right)))).mono_left
      hContr_rng
  -- Step 6: Thin `D_merid0` directly via `thinNormal` off `D_contr`'s compact interior
  -- `{‖p.1‖ ≤ max (1/2) r_col}`, preserving its core map AND global injectivity identically!
  let r_cut : ℝ := max (1 / 2) r_col
  have hr_cut_lt : r_cut < 1 := max_lt (by norm_num) hr_col
  let K_cin : Set M := D_contr.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
  have hKcin_closed : IsClosed K_cin :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image D_contr.disc.framing.continuous).isClosed
  have hKcin_sub_open : K_cin ⊆ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hr_cut_lt), rfl⟩
  have hContrOpen_disj_M0core : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range D_merid0.disc.core) := by
    refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono_left hContr_open
    · rw [Set.disjoint_left]
      rintro x ⟨hxP2, hxNb⟩ ⟨u, rfl⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hxP2
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact hxNb ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
    · exact disjoint_iUnion_left.mpr fun j => by
        rw [(hCA_eq j).2.1]
        exact disjoint_compl_left.mono_left ((image_subset_range _ _).trans hKA'_M0)
    · exact disjoint_compl_left.mono_left inter_subset_right
  -- First pick an outer collar radius `r_m ∈ (1/2, 1)` on `D_merid0` where `D_merid0.framing` already avoids `K_cin`:
  have hBdy_sub_pre : {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1} ⊆ D_merid0.disc.framing ⁻¹' K_cinᶜ := by
    intro p hp
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    change D_merid0.disc.framing p ∉ K_cin
    rw [D_merid0.disc.agrees_boundary q]
    exact fun hK => Set.disjoint_left.mp D_contr.open_disj_bdy (hKcin_sub_open hK) ⟨q, rfl⟩
  let S_att_H : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att_H :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
  have hPre_open : IsOpen (D_merid0.disc.framing ⁻¹' K_cinᶜ) :=
    hKcin_closed.isOpen_compl.preimage D_merid0.disc.framing.continuous
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hSatt_cpt.exists_thickening_subset_open hPre_open hBdy_sub_pre
  let R_m : ℝ := max (1 / 2) (1 - η_b / 2)
  have hRm0 : 0 < R_m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRm1 : R_m < 1 := max_lt (by norm_num) (by linarith)
  have hCol_avoid : ∀ p : StandardHandle, R_m ≤ ‖(p.1 : Euc2)‖ → D_merid0.disc.framing p ∉ K_cin := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith [hRm0]
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hq_mem : q ∈ S_att_H := hu₁
    have hdist : dist p q < η_b := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc2) - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one,
        abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have : 1 - η_b / 2 ≤ R_m := le_max_right _ _
      linarith
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨q, hq_mem, hdist⟩)
  -- Next pick normal thinning radius `ρ_m ∈ (0, 1]` over `{‖u‖ ≤ R_m}` avoiding `K_cin`:
  let L_m : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R_m ×ˢ {(0 : Euc2)})
  have hLm_cpt : IsCompact L_m :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLm_sub : L_m ⊆ D_merid0.disc.extMap ⁻¹' K_cinᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst v
    have hnorm : ‖u‖ ≤ R_m := mem_closedBall_zero_iff.mp hu
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hnorm.trans hRm1.le)⟩
    change D_merid0.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ K_cin
    rw [D_merid0.disc.extMap_eq]
    exact fun hK => Set.disjoint_left.mp hContrOpen_disj_M0core (hKcin_sub_open hK) ⟨a, rfl⟩
  obtain ⟨η_m, hηm_pos, hηm_sub⟩ := hLm_cpt.exists_thickening_subset_open
    (hKcin_closed.isOpen_compl.preimage D_merid0.disc.contMDiff_extMap.continuous) hLm_sub
  let ρ_m : ℝ := min 1 (η_m / 2)
  have hρm0 : 0 < ρ_m := lt_min zero_lt_one (by positivity)
  have hρm1 : ρ_m ≤ 1 := min_le_left _ _
  let D_merid : SmoothCap4D b_merid := D_merid0.thinNormal hρm0 hρm1 hRm0 hRm1
  have hM_rng : range D_merid.disc.framing ⊆ range D_merid0.disc.framing :=
    D_merid0.thinNormal_range_subset hρm0 hρm1 hRm0 hRm1
  have hM_open : D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    D_merid0.thinNormal_open_subset hρm0 hρm1 hRm0 hRm1
  have hM_coreEq : ∀ u : ClosedD2, D_merid.disc.core u = D_merid0.disc.core u :=
    D_merid0.thinNormal_core_eq hρm0 hρm1 hRm0 hRm1
  have hM_coreMap : discCoreMap4D D_merid.disc = discCoreMap4D D_merid0.disc := by
    funext u
    change D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  have hM_inj : Injective D_merid.disc.framing := by
    intro p₁ p₂ hEq
    have h1 : D_merid.disc.extMap (handleToEuc4 p₁) = D_merid.disc.extMap (handleToEuc4 p₂) := by
      rw [D_merid.disc.extMap_eq, D_merid.disc.extMap_eq, hEq]
    change D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₁)) =
      D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₂)) at h1
    let mkH : StandardHandle → StandardHandle := fun p =>
      let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
      (p.1, ⟨s • p.2.1, by
        have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hmk : ∀ p : StandardHandle, thinNormalMap4D ρ_m R_m (handleToEuc4 p) = handleToEuc4 (mkH p) := fun p => by
      simp [thinNormalMap4D, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hmk p₁, hmk p₂, D_merid0.disc.extMap_eq, D_merid0.disc.extMap_eq] at h1
    have hmkEq := hM0_inj h1
    have hT := (hmk p₁).trans ((congrArg handleToEuc4 hmkEq).trans (hmk p₂).symm)
    have hinv := congrArg (thinNormalInv4D ρ_m R_m) hT
    rw [thinNormalMap4D_leftInv hρm0 hρm1, thinNormalMap4D_leftInv hρm0 hρm1] at hinv
    exact isEmbedding_handleToEuc4.injective hinv
  have hM_disj_Kcin : Disjoint (range D_merid.disc.framing) K_cin := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R_m
    · rw [D_merid0.thinNormal_framing_of_le hρm0 hρm1 hRm0 hRm1 p hpr] at hK
      have hth : scaleV4D ρ_m (handleToEuc4 p) ∈ Metric.thickening η_m L_m := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        unfold scaleV4D handleToEuc4
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_m • p.2.1) p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρm0] at hle
        have hρle : ρ_m ≤ η_m / 2 := min_le_right _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact hηm_sub hth hK
    · let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      exact hCol_avoid q (le_of_not_ge hpr) hK
  have hM_open_disj_Contr_open : Disjoint
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    rw [Set.disjoint_left]
    rintro x hxM ⟨p, hp, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
    · exact Set.disjoint_left.mp hM_disj_Kcin (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
    · have hp_gt : r_cut < ‖(p.1 : Euc2)‖ := lt_of_not_ge hpr
      have hEqP2 : D_contr.disc.framing p = P₂.baseMap (handleToEuc4 p) :=
        hContr_col p ((le_max_right _ _).trans hp_gt.le)
      have hp_punc : p ∈ puncturedDiscBase P₂.toThickened.genus P₂.genus_pos := by
        intro j
        by_contra hlt
        have hlt14 := punctureBall_norm_lt_quarter P₂.genus_pos j (le_of_not_ge hlt)
        have hge12 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ := (le_max_left _ _).trans hp_gt.le
        linarith
      have hMemP2 : D_contr.disc.framing p ∈ P₂.toThickened.thickening := by
        rw [hEqP2, P₂.thickening_eq]
        exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hM0_disj_P2 (hM_open hxM) hMemP2
  obtain ⟨u_hit, hu_open, hu_iff, hu_tr, hu_sign⟩ := hHit0
  refine ⟨D_self_std, D_dual_std, δ_s, δ_d, b_merid, P₂, D_merid, D_contr,
    hδs0, hδs8, hδd0, hδd8, hSeIn, hDuIn, hSeOpenU, hDuOpenU, hSeBody, hDuBody,
    hSeAv, hDuAv, hSeDP, hDuDP, hSeSum P.orient, hDuSum P.orient,
    hP2_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left)),
    fun l => (hVext_sdiff_body l).mono_left hP2_sub,
    disjoint_compl_left.mono_left (hP2_sub.trans (sdiff_subset.trans inter_subset_right)),
    hM_rng.trans (hM0_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left))),
    fun l => (hVext_sdiff_body l).mono_left (hM_rng.trans hM0_sub),
    disjoint_compl_left.mono_left (hM_rng.trans (hM0_sub.trans (sdiff_subset.trans inter_subset_right))),
    hM_inj, hContr_U, hContr_body, hContr_Z, hM_open_disj_Contr_open, hP2_disj_self,
    ⟨u_hit, hu_open,
      fun u q => (Iff.of_eq (congrArg (D_self_std.disc.core u = ·) (hM_coreEq q))).trans (hu_iff u q),
      by
        have hEqTr : IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc)
            (discCoreMap4D D_merid.disc) u_hit.1 0 =
            IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc)
              (discCoreMap4D D_merid0.disc) u_hit.1 0 :=
          congrArg (fun f => IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) f u_hit.1 0)
            hM_coreMap
        exact hEqTr.mpr hu_tr,
      by
        have hEqSign : |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc)
            (discCoreMap4D D_merid.disc) u_hit.1 0| =
            |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc)
              (discCoreMap4D D_merid0.disc) u_hit.1 0| :=
          congrArg (fun f => |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) f u_hit.1 0|)
            hM_coreMap
        exact hEqSign.trans (hu_sign P.orient)⟩,
    hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩

end ExteriorDualContraction

/-! ## Part 4 — Minimal Clean Finite-Batch Local Surgery Interface (`V2AssemblyLocalBatchSepHyp`) -/

section LocalBatchInterface

/-- **Minimal Finite-Batch Local Exterior Separation & Balancing Interface
(`V2AssemblyLocalBatchSepHyp`)**:
The single local finite-batch geometric obligation consumed by the unconditional global
two-round shell scheduler (`OAI_SwarmSep_V2Assembly_GlobalSep4D`) to prove
`P1BHeight2CoreCapSeparationV3_v2`:

Given a finite set `E : Finset OG.κ` of active height-2 gropes and two finite sets
`L_minus, L_plus : Finset OG.κ` of neighboring gropes (disjoint from `E` and from each other),
an open ambient working room `U_amb` containing `extCoreBody (G_W k)` and every current cap
framing of every `k ∈ E` (and avoiding `OG.obstacleWExt`, all `Q.dual l`, and all bodies
`l ∉ E`), together with current smooth caps `C k i` on `E ∪ L_minus ∪ L_plus` (with
`L_minus` and `L_plus` cores already disjoint inside `U_amb`, and all open interiors avoiding
all bodies), produces updated smooth caps `C' k i` on `E ∪ L_minus ∪ L_plus` such that:
1. Active caps (`k ∈ E`) stay inside `U_amb` (with open interiors in `U_amb \ AllBodies`),
   are **pairwise disjoint** (cores), **disjoint from all `L_minus ∪ L_plus` cores**, and
   are **self-transverse, finite, triple-free, and balanced (`discSelfInterSignSum = 0`)**.
2. Neighbor caps (`k ∈ L_minus ∪ L_plus`) are **modified ONLY inside `U_amb`** (agreeing
   identically with `C k i` at every parameter `p` with `C k i p ∉ U_amb`, and mapping every
   modified parameter into `U_amb \ AllBodies`), preserve open-body clearance and dual
   clearance, preserve `L_minus`-vs-`L_plus` core disjointness, and remain self-transverse. -/
def V2AssemblyLocalBatchSepHyp : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (E L_minus L_plus : Set OG.κ)
    (_hE_fin : E.Finite) (_hLm_fin : L_minus.Finite) (_hLp_fin : L_plus.Finite)
    (_hE_Lm : Disjoint E L_minus)
    (_hE_Lp : Disjoint E L_plus)
    (_hLm_Lp : Disjoint L_minus L_plus)
    (U_amb : Set M) (_hU_open : IsOpen U_amb)
    (_hU_ext : Disjoint U_amb OG.obstacleWExt)
    (_hU_dual : ∀ l, Disjoint U_amb (range (Q.dual l).framing))
    (_hU_foreign : ∀ l, l ∉ E → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hU_coreBody : ∀ k ∈ E, extCoreBody (G_W k) ⊆ U_amb)
    (C : ∀ k : OG.κ, k ∈ E ∪ L_minus ∪ L_plus →
      ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i))
    (_hC_E_sub : ∀ k (hk : k ∈ E) i,
      range (C k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_amb)
    (_hC_open_body : ∀ k hk i l,
      Disjoint ((C k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hC_dual : ∀ k hk i l, Disjoint (range (C k hk i).disc.framing) (range (Q.dual l).framing))
    (_hC_self : ∀ k hk i (x y : ClosedD2), x ≠ y →
      (C k hk i).disc.core x = (C k hk i).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (C k hk i).disc)
        (discCoreMap4D (C k hk i).disc) x.1 y.1 ≠ 0)
    (_hC_L_disj : ∀ k₁ (hk₁ : k₁ ∈ L_minus) k₂ (hk₂ : k₂ ∈ L_plus) i₁ i₂,
      Disjoint
        (range (C k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
        (range (C k₂ (Or.inr hk₂) i₂).disc.core)),
    ∃ C' : ∀ k : OG.κ, k ∈ E ∪ L_minus ∪ L_plus →
        ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      -- Active caps stay in `U_amb`:
      (∀ k (hk : k ∈ E) i,
        range (C' k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_amb) ∧
      -- Neighbor caps are modified ONLY inside `U_amb`:
      (∀ k hk i (p : StandardHandle),
        k ∉ E → (C k hk i).disc.framing p ∉ U_amb →
          (C' k hk i).disc.framing p = (C k hk i).disc.framing p) ∧
      (∀ k hk i (p : StandardHandle),
        k ∉ E → (C' k hk i).disc.framing p ≠ (C k hk i).disc.framing p →
          (C' k hk i).disc.framing p ∈ U_amb) ∧
      -- Open-body & dual clearance for all updated caps:
      (∀ k hk i l,
        Disjoint ((C' k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k hk i l,
        Disjoint (range (C' k hk i).disc.framing) (range (Q.dual l).framing)) ∧
      -- Active caps are pairwise core-disjoint:
      (∀ k₁ (hk₁ : k₁ ∈ E) i₁ k₂ (hk₂ : k₂ ∈ E) i₂,
        (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
        Disjoint
          (range (C' k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
          (range (C' k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
      -- Active caps are core-disjoint from all neighbor caps:
      (∀ k₁ (hk₁ : k₁ ∈ E) i₁ k₂ hk₂ i₂, k₂ ∉ E →
        Disjoint
          (range (C' k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
          (range (C' k₂ hk₂ i₂).disc.core)) ∧
      -- `L_minus` and `L_plus` remain core-disjoint:
      (∀ k₁ (hk₁ : k₁ ∈ L_minus) k₂ (hk₂ : k₂ ∈ L_plus) i₁ i₂,
        Disjoint
          (range (C' k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
          (range (C' k₂ (Or.inr hk₂) i₂).disc.core)) ∧
      -- Self-transversality for ALL updated caps:
      (∀ k hk i (x y : ClosedD2), x ≠ y →
        (C' k hk i).disc.core x = (C' k hk i).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (C' k hk i).disc)
          (discCoreMap4D (C' k hk i).disc) x.1 y.1 ≠ 0) ∧
      -- Finiteness, triple-freeness, and exact zero sign sum for active caps (`k ∈ E`):
      (∀ k (hk : k ∈ E) i,
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (C' k (Or.inl (Or.inl hk)) i).disc.core p.1 =
          (C' k (Or.inl (Or.inl hk)) i).disc.core p.2}.Finite) ∧
      (∀ k (hk : k ∈ E) i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (C' k (Or.inl (Or.inl hk)) i).disc.core x =
          (C' k (Or.inl (Or.inl hk)) i).disc.core y →
        (C' k (Or.inl (Or.inl hk)) i).disc.core x ≠
          (C' k (Or.inl (Or.inl hk)) i).disc.core z) ∧
      (∀ k (hk : k ∈ E) i,
        discSelfInterSignSum P.orient
          (C' k (Or.inl (Or.inl hk)) i).disc = 0)

end LocalBatchInterface

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.extCoreBody_disjoint_dual
#print axioms Poincare4DModern.Core.exists_v3_standardized_extCollar_cap
#print axioms Poincare4DModern.Core.exists_v3_exterior_dual_contraction_ST

