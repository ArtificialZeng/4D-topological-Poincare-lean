import Poincare4DModern.Core.BKKPR15_16Stage4V3MeridianGeometry4D

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K K_ext : Set M} {b : FramedDiskBoundary M K}

/-- The full meridian product patch, not merely its central point or its
core, avoids all the original top-cap framings of its own two-stage grope.
An open cap avoids the body and a boundary cap point lies in a higher-stage
basis region, already avoided by the punctured-base patch. -/
theorem v3_meridian_patch_misses_own_caps
    (G : SmoothModelHeight2Grope4D b) (c : Euc2) {ρ : ℝ}
    (hρ : 0 < ρ) (hroom : ‖c‖+ρ<1)
    (hclear : ∀ j : Fin G.stage1.toThickened.genus,
      punctureRadius G.stage1.toThickened.genus + ρ <
        ‖c-punctureCenter G.stage1.toThickened.genus j‖)
    (u v : ClosedD2) :
    G.stage1.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1)) ∉
      G.toEmbeddedCappedGrope4D.capsCarrier := by
  let z := G.stage1.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1))
  have h := v3_meridian_patch_core_and_higher G c hρ hroom hclear u v
  have hzBody : z ∈ G.toEmbeddedCappedGrope4D.bodyCarrier := Or.inl (Or.inl h.1)
  let Body := G.toEmbeddedCappedGrope4D.bodyCarrier
  have hnotCap {b' : FramedDiskBoundary M K} (D : CInfFramedDisc b')
      (U : Set M) (hU : z ∉ U) (hB : range b'.map ⊆ U)
      (hOpen : Disjoint (D.framing '' {p : StandardHandle | (p.1:Euc 2)∈OpenD2}) Body) :
      z ∉ range D.framing := by
    rintro ⟨p,hp⟩
    by_cases hsmall : ‖(p.1:Euc 2)‖ < 1
    · exact Set.disjoint_left.mp hOpen ⟨p,mem_ball_zero_iff.mpr hsmall,hp⟩ hzBody
    · have heq : ‖(p.1:Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt hsmall)
      let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr heq⟩
      exact hU (hB ⟨q,(D.agrees_boundary q).symm.trans hp⟩)
  intro hz
  change z ∈ (⋃ j, (⋃ l,range (G.capAA j l).framing) ∪
        (⋃ l,range (G.capAB j l).framing)) ∪
      (⋃ j, (⋃ l,range (G.capBA j l).framing) ∪
        (⋃ l,range (G.capBB j l).framing)) at hz
  rcases hz with ha | hb
  · obtain ⟨j,hj⟩ := mem_iUnion.mp ha
    rcases hj with hAA | hAB
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hAA
      exact hnotCap (G.capAA j l) _ (h.2.2.1 j)
        ((G.stage2A j).toThickened.basisA_subset l) (G.cap_open_disjoint_body.1 j l) hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hAB
      exact hnotCap (G.capAB j l) _ (h.2.2.1 j)
        ((G.stage2A j).toThickened.basisB_subset l) (G.cap_open_disjoint_body.2.1 j l) hl
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    rcases hj with hBA | hBB
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hBA
      exact hnotCap (G.capBA j l) _ (h.2.2.2 j)
        ((G.stage2B j).toThickened.basisA_subset l) (G.cap_open_disjoint_body.2.2.1 j l) hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hBB
      exact hnotCap (G.capBB j l) _ (h.2.2.2 j)
        ((G.stage2B j).toThickened.basisB_subset l) (G.cap_open_disjoint_body.2.2.2 j l) hl

/-- For the selected family, full foreign-body and all cap avoidance of the
new duals follows from avoidance by the closing part alone. On the product
patch the existing V2 body/cap separations and the preceding own-cap
lemma suffice. This avoids demanding a new arbitrary adjustment of an
entire sphere framing after the root-meridian geometry has been fixed. -/
theorem v3_full_clearance_of_closing_parts
    {κ : Type} {b : κ → FramedDiskBoundary M K}
    (G : ∀ k, SmoothModelHeight2Grope4D (b k))
    (D : κ → CInfFramedSphere M K_ext)
    (c : κ → Euc2) (ρ : κ → ℝ)
    (hρ : ∀ k, 0 < ρ k) (hroom : ∀ k, ‖c k‖+ρ k<1)
    (hclear : ∀ k (j : Fin (G k).stage1.toThickened.genus),
      punctureRadius (G k).stage1.toThickened.genus + ρ k <
        ‖c k-punctureCenter (G k).stage1.toThickened.genus j‖)
    (hMer : ∀ k (u v : ClosedD2), (D k).framing (v3MeridianPatch (ρ k) u,v) =
      (G k).stage1.baseMap (euc2ProdToEuc4 (c k+ρ k • v.1,u.1)))
    (hBody : Pairwise (fun k l => Disjoint (G k).toEmbeddedCappedGrope4D.bodyCarrier
      (G l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody : ∀ k l, k ≠ l → Disjoint (G k).toEmbeddedCappedGrope4D.capsCarrier
      (G l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hCloseForeign : ∀ k l, k ≠ l → Disjoint
      ((D k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (v3MeridianPatch (ρ k))})
      (G l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hCloseCaps : ∀ k l, Disjoint
      ((D k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (v3MeridianPatch (ρ k))})
      (G l).toEmbeddedCappedGrope4D.capsCarrier) :
    (∀ k l, k ≠ l → Disjoint (range (D k).framing)
      (G l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
    (∀ k l, Disjoint (range (D k).framing) (G l).toEmbeddedCappedGrope4D.capsCarrier) := by
  have hPatchBody (k : κ) (u v : ClosedD2) :
      (G k).stage1.baseMap (euc2ProdToEuc4 (c k+ρ k • v.1,u.1)) ∈
        (G k).toEmbeddedCappedGrope4D.bodyCarrier :=
    Or.inl (Or.inl (v3_meridian_patch_core_and_higher (G k) (c k) (hρ k) (hroom k) (hclear k) u v).1)
  constructor
  · intro k l hkl
    rw [Set.disjoint_left]
    rintro z ⟨⟨s,v⟩,rfl⟩ hz
    by_cases hs : s ∈ range (v3MeridianPatch (ρ k))
    · obtain ⟨u,rfl⟩ := hs
      rw [hMer] at hz
      exact Set.disjoint_left.mp (hBody hkl) (hPatchBody k u v) hz
    · exact Set.disjoint_left.mp (hCloseForeign k l hkl) ⟨(s,v),hs,rfl⟩ hz
  · intro k l
    rw [Set.disjoint_left]
    rintro z ⟨⟨s,v⟩,rfl⟩ hz
    by_cases hs : s ∈ range (v3MeridianPatch (ρ k))
    · obtain ⟨u,rfl⟩ := hs
      rw [hMer] at hz
      by_cases hkl : k=l
      · subst l
        exact v3_meridian_patch_misses_own_caps (G k) (c k) (hρ k) (hroom k) (hclear k) u v hz
      · exact Set.disjoint_left.mp (hCapBody l k hkl.symm) hz (hPatchBody k u v)
    · exact Set.disjoint_left.mp (hCloseCaps k l) ⟨(s,v),hs,rfl⟩ hz

section Collar

variable [SecondCountableTopology M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Full avoidance of the prescribed old collar by the product meridian
patch follows from the actual common inward coordinate correspondence,
the existing exterior clearance, and an explicit central-room condition
on the patch in the ORIGINAL (before puncture normalization) base.
Thus the remaining geometric preparation is choosing the fresh dual point
in that central region and its closing part away from the collar. -/
theorem v3_meridian_patch_misses_old_collar
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ)
    (G : SmoothModelHeight2Grope4D (OG.b_W k)) (e : Euc2 ≃ₜ Euc2)
    (heClosed : e '' ClosedD2 = ClosedD2)
    (hMatch : ∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
      (OG.outerCollar k).collarMap p =
        G.stage1.baseMap (euc2ProdToEuc4 (e ((2:ℝ) • p.1.1.1),p.1.2.1)))
    (hInwardClear : ∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
      ∀ j : Fin G.stage1.toThickened.genus, punctureRadius G.stage1.toThickened.genus <
        ‖e ((2:ℝ) • p.1.1.1)-punctureCenter G.stage1.toThickened.genus j‖)
    (hExterior : Disjoint (G.toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map)
      ((OG.outerCollar k).collarMap '' outerCollarClosedHalf))
    (c : Euc2) {ρ : ℝ} (hρ : 0 < ρ) (hroom : ‖c‖+ρ<1)
    (hclear : ∀ j : Fin G.stage1.toThickened.genus,
      punctureRadius G.stage1.toThickened.genus + ρ <
        ‖c-punctureCenter G.stage1.toThickened.genus j‖)
    (hcentral : ∀ v : ClosedD2, ‖e.symm (c+ρ•v.1)‖ < 1/2)
    (u v : ClosedD2) :
    G.stage1.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1)) ∉
      range (OG.outerCollar k).collarMap := by
  let S := G.stage1
  let x := c+ρ • v.1
  have hv : ‖ρ • (v:Euc 2)‖ ≤ ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp v.2)
  have hx : ‖x‖ < 1 := by
    dsimp [x]
    linarith [norm_add_le c (ρ • v.1)]
  let q : StandardHandle := (⟨x,mem_closedBall_zero_iff.mpr hx.le⟩,u)
  have hq : q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := by
    intro j
    have ht := norm_sub_le (c+ρ • v.1-punctureCenter S.toThickened.genus j) (ρ • v.1)
    rw [show c+ρ • v.1-punctureCenter S.toThickened.genus j-ρ • v.1 =
      c-punctureCenter S.toThickened.genus j by abel] at ht
    change punctureRadius S.toThickened.genus ≤ ‖x-punctureCenter S.toThickened.genus j‖
    dsimp [x]
    linarith [hclear j]
  let z := S.baseMap (handleToEuc4 q)
  have hz : z ∈ G.toEmbeddedCappedGrope4D.carrier :=
    G.toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (Or.inl (Or.inl (v3_meridian_patch_core_and_higher G c hρ hroom hclear u v).1))
  have hNotBdry : z ∉ range (OG.b_W k).map := by
    rintro ⟨p,hp⟩
    have hpBase : p.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := by
      intro j
      have ht := norm_add_le ((p.1.1:Euc2)-punctureCenter S.toThickened.genus j)
        (punctureCenter S.toThickened.genus j)
      rw [sub_add_cancel,mem_sphere_zero_iff_norm.mp p.2] at ht
      linarith [punctureCenter_norm_add_radius_lt_quarter S.genus_pos j]
    have heq := (S.agrees_b p).trans hp
    have hpeq := isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨p.1,hpBase,rfl⟩ ⟨q,hq,rfl⟩ heq)
    have hn := mem_sphere_zero_iff_norm.mp p.2
    rw [hpeq] at hn
    exact (ne_of_lt hx) hn
  rintro ⟨p,hpz⟩
  by_cases hp : ‖(p.1.1:Euc 2)‖ ≤ 1/2
  · have hscaled : (2:ℝ) • p.1.1.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith
    have hn : e ((2:ℝ) • p.1.1.1) ∈ ClosedD2 :=
      heClosed ▸ ⟨_,hscaled,rfl⟩
    let p' : StandardHandle := (⟨e ((2:ℝ) • p.1.1.1),hn⟩,p.1.2)
    have hp' : p' ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
      fun j => (hInwardClear p hp j).le
    have heq : S.baseMap (handleToEuc4 p') = S.baseMap (handleToEuc4 q) :=
      (hMatch p hp).symm.trans hpz
    have hEqP := isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨p',hp',rfl⟩ ⟨q,hq,rfl⟩ heq)
    have hE : e ((2:ℝ) • p.1.1.1) = x := congrArg (fun p : StandardHandle => p.1.1) hEqP
    have heq' : (2:ℝ) • p.1.1.1 = e.symm x := e.injective (hE.trans (e.apply_symm_apply x).symm)
    have hnorm : ‖(2:ℝ) • p.1.1.1‖ < 1/2 := by rw [heq']; exact hcentral v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hnorm
    have hmin : (1/4:ℝ) ≤ ‖(p.1.1:Euc 2)‖ := p.2
    linarith
  · exact Set.disjoint_left.mp hExterior ⟨hz,hNotBdry⟩
      ⟨p,le_of_lt (lt_of_not_ge hp),hpz⟩

end Collar

#print axioms v3_meridian_patch_misses_own_caps
#print axioms v3_full_clearance_of_closing_parts
#print axioms v3_meridian_patch_misses_old_collar

end Poincare4DModern.Core
