import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropLoop4D

/-!
# Frontier #5 Final Seal — Multi-Kink `TowerStage` With Embedded Framed Outlet Disks (`MultiKinkOutlets4D`)

Closes the local core of Gap 1 (embedded framed `.second` outlet disks on resolved multi-kink
OAI stages) with **zero ambient isotopy** (`e = id`):
1. **`fs_controlled_embeddedResolution`**: Controlled mirror of `OAI.ReplaceDisks` substituting
   `fsResCyl t`, `fsThickRes t`, `fsCapParam t` (with arbitrarily shrunk `0 < t ≤ t₀`) while
   retaining the exact cylinder formula `g (C.cylinderMap p b) = χ p (fsResCyl t b)` and
   `ThickeningAt` along the entire `openStrip r_res`.
2. **`fsAffineMap` & `fsTeardropFlatThick`**: Affine rescaling `q ↦ (c + α q₁, α q₂)` and constant
   orthogonal-plane thickening `w₂(z, n) = d z + α (Re n, i sgn Im n)` with closed-form
   `normalCoordinate w₂ z v = α⁻¹ (Re v₁ + i sgn Im v₂)`.
3. **`fs_exists_wedge_thickening_site`**: Single-site blended wedge thickening
   `s(x, y) = α_cut x • s_cyl(x, y) + (1 - α_cut x) • s_out(x, y)` matching `d₁ p` on `.first`
   and `d₂ p` on `.second` near `unitCircleSet`, proving `ThickeningAt` along both axes via
   block-triangular linear independence and automatic `NullhomotopicIn (isomorphismLocus ℂ ℂ)`
   for BOTH `M = 1` and `M = conj` via `fs_nullhomotopic_pos_col1_det` (choosing `sgn = ε_im * m_im`).
4. **`fs_exists_multiKink_towerStage_with_outletDisks`**: For ANY `k : ℕ`, `σ : Fin k → Bool`, and
   open `U ⊇ multiKinkCore σ '' ball 0 1`, produces `stage : TowerStage .partiallyCapped` together
   with pairwise-disjoint embedded framed `.second` outlet disks `D_o : stage.surface.sites.sites → ambientSelfMap`
   contained in `ball 0 (1/2) ×ˢ ball 0 (1/2)` and with interiors disjoint from `stage.support`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open scoped ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-! ## Section 1 — Controlled `fsSmoothAbs` Simultaneous Resolution -/

section ControlledResolution

variable {C : HandleSites} {f : C.ambientSurface → complexTwoSpace}
  {χ : ScaledDisk → ambientSelfMap} {U : Set complexTwoSpace} {r_res t : ℝ}

open Classical in
/-- Controlled resolution map replacing `smoothedAbs` with `fsSmoothAbs t`. -/
def fsResMap (C : HandleSites) (f : C.ambientSurface → complexTwoSpace)
    (χ : ScaledDisk → ambientSelfMap) (t : ℝ) (x : C.ambientSurface) : complexTwoSpace :=
  if h : ∃ y : ScaledDisk × openCylinder,
      y.1 ∈ C.sites ∧ y.2 ∈ closedStrip t ∧ C.cylinderMap y.1 y.2 = x then
    χ h.choose.1 (fsResCyl t h.choose.2)
  else
    f x

/-- Controlled `.first` thimble cap chart using `fsCapParam t`. -/
def fsCapChart (χ : ScaledDisk → ambientSelfMap) (t : ℝ) (p : ScaledDisk) : ℂ → complexTwoSpace :=
  χ p ∘ fsCapParam t

/-- Shrink a `LocalResolution` to any smaller `0 < t ≤ t₀` and resolve simultaneously using
`fsResCyl t`, `fsThickRes t`, `fsCapParam t`, retaining exact cylinder germs on `openStrip r_res`. -/
theorem fs_controlled_embeddedResolution {t₀ : ℝ}
    (a₀ : LocalResolution f χ U r_res t₀) (ht0 : 0 < t) (htt : t ≤ t₀) :
    let g := fsResMap C f χ t
    let d₁ := fsCapChart χ t
    EmbeddedResolution f U g d₁ ∧
    (∀ p ∈ C.sites, ∀ b ∈ closedStrip r_res, g (C.cylinderMap p b) = χ p (fsResCyl t b)) ∧
    (∀ x ∉ LocalResolution.resolvedRegion C t, g =ᶠ[𝓝 x] f) ∧
    (∀ p ∈ C.sites, ∃ gc : C.ambientSurface → openCylinder,
      (∀ b ∈ openStrip r_res, InverseGerms (C.cylinderMap p) gc b) ∧
      (∀ b ∈ openStrip r_res,
        ThickeningAt ((χ p ∘ fsThickRes t) ∘ Prod.map gc id) g (C.cylinderMap p b)) ∧
      (∀ z : ℂ, ((χ p ∘ fsThickRes t) ∘ Prod.map gc id)
        (C.generatingCircle p .first (radialDirection z), ↑(1 - ‖z‖)) = d₁ p z)) := by
  classical
  have a : LocalResolution f χ U r_res t :=
    { toCrossingCharts := a₀.toCrossingCharts
      pos := ht0
      lt_radius := htt.trans_lt a₀.lt_radius
      avoids := fun p hp x hx z hz => a₀.avoids p hp x hx z (hz.trans (by linarith))
      embeddingAway := a₀.embeddingAway }
  let g := fsResMap C f χ t
  let d₁ := fsCapChart χ t
  have hcl_open : closedStrip t ⊆ openStrip r_res := fun x (h : |x.2| ≤ t) => h.trans_lt a.lt_radius
  have hcl_mono : closedStrip t ⊆ closedStrip r_res := fun x (h : |x.2| ≤ t) => h.trans a.lt_radius.le
  have hopen_cl : openStrip r_res ⊆ closedStrip r_res := fun x (h : |x.2| < r_res) => h.le
  have hoff : ∀ x ∉ LocalResolution.resolvedRegion C t, g =ᶠ[𝓝 x] f := fun x hx =>
    (a.isCompact_resolvedRegion.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy =>
      dite_eq_right fun ⟨_, i, j, e⟩ => hy (mem_iUnion₂.mpr ⟨_, i, _, j, e⟩)
  have hon_cyl : ∀ p ∈ C.sites, ∀ b ∈ closedStrip r_res,
      g (C.cylinderMap p b) = χ p (fsResCyl t b) := fun p hp b hb => by
    dsimp only [g, fsResMap]
    split
    next m =>
      obtain ⟨k, l, e⟩ := m.choose_spec
      obtain ⟨r, s⟩ := a.cylinderMap_eq k hp (hcl_mono l) hb e
      rw [r, s]
    next n =>
      have v : t < |b.2| := lt_of_not_ge fun w => n ⟨(p, b), hp, w, rfl⟩
      rw [(a.preimage _ hp _ hb).2 (abs_pos.mp (ht0.trans v)), fsResCyl_of_cone ht0 v.le]
  have hnhd_cyl : ∀ p ∈ C.sites, ∀ b ∈ openStrip r_res,
      g ∘ C.cylinderMap p =ᶠ[𝓝 b] χ p ∘ fsResCyl t := fun p hp b hb =>
    ((openStrip_open _).eventually_mem hb).mono fun _ hy => hon_cyl p hp _ (hopen_cl hy)
  have hcyl_ball : ∀ {b}, b ∈ closedStrip r_res → fsResCyl t b ∈ closedBall 0 (r_res + r_res) :=
    fun hb => mem_closedBall_zero_iff.mpr
      ((norm_fsResCyl_le ht0 _).trans (add_le_add hb a.lt_radius.le))
  have hcap_ball : ∀ {z}, z ∈ closedUnitDisk → fsCapParam t z ∈ closedBall 0 (r_res + r_res) :=
    fun hz => mem_closedBall_zero_iff.mpr
      ((norm_fsCapParam_le ht0 hz).trans (by linarith [a.pos, a.lt_radius]))
  have himm : ∀ x : C.ambientSurface, ImmersionAt g x := fun x => by
    by_cases u : x ∈ LocalResolution.resolvedRegion C t
    · obtain ⟨p, hp, b, hb, rfl⟩ := mem_iUnion₂.mp u
      have h : ImmersionAt (g ∘ C.cylinderMap p) b :=
        (((fsResCyl_embeddingOn ht0).immersionAt b trivial).join
          ((a.diffeoOn_charts _ hp).localDiffeoAt _ (hcyl_ball (hcl_mono hb))).toImmersionAt).congrNear
          (hnhd_cyl p hp b (hcl_open hb))
      obtain ⟨inv, j⟩ := ((a.cylinderMap_diffeoOn hp).localDiffeoAt _ (hcl_mono hb)).inverseGerms
      exact (j.flip.immersionAt.join
        (j.leftInverse_apply.symm ▸ h : ImmersionAt (g ∘ C.cylinderMap p) _)).congrNear
        (j.rightInverseNear.mono fun _ e => congrArg g e.symm)
    · exact (a.embeddingAway.immersionAt x (a.off_resolution_avoids_slits u)).congrNear (hoff x u)
  have hpre : ∀ {p}, p ∈ C.sites → ∀ {x w}, ‖w‖ ≤ t + t → g x = χ p w →
      ∃ b, x = C.cylinderMap p b ∧ fsResCyl t b = w := fun {p} hp {x w} hm he => by
    have v : x ∉ C.stripExterior r_res := fun h =>
      a.avoids _ hp _ h _ hm
        ((hoff x (a.stripExterior_avoids_resolution h)).eq_of_nhds.symm.trans he)
    obtain ⟨q, hq, b, hb, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp v)
    have n := hcyl_ball (hopen_cl hb)
    have u := mem_closedBall_zero_iff.mpr (hm.trans (add_le_add a.lt_radius.le a.lt_radius.le))
    rw [hon_cyl q hq _ (hopen_cl hb)] at he
    cases unique_closest_chart hq hp (a.mapsTo _ hq n).1 (he.symm ▸ (a.mapsTo _ hp u).1)
    exact ⟨_, rfl, (a.diffeoOn_charts _ hq).injOn n u he⟩
  have hinj_res : ∀ {x y}, y ∈ LocalResolution.resolvedRegion C t → g x = g y → x = y :=
    fun {x y} hy he => by
      obtain ⟨p, hp, b, hb, rfl⟩ := mem_iUnion₂.mp hy
      obtain ⟨_, rfl, hs⟩ := hpre hp ((norm_fsResCyl_le ht0 b).trans (add_le_add hb le_rfl))
        (he.trans (hon_cyl p hp b (hcl_mono hb)))
      cases (fsResCyl_embeddingOn ht0).injOn trivial trivial hs
      rfl
  have hemb : EmbeddingOn g univ := by
    refine ⟨fun x _ => himm x, fun x _ y _ he => ?_⟩
    by_cases vx : x ∈ LocalResolution.resolvedRegion C t
    · exact (hinj_res vx he.symm).symm
    by_cases vy : y ∈ LocalResolution.resolvedRegion C t
    · exact hinj_res vy he
    rw [(hoff x vx).eq_of_nhds, (hoff y vy).eq_of_nhds] at he
    exact a.embeddingAway.injOn (a.off_resolution_avoids_slits vx)
      (a.off_resolution_avoids_slits vy) he
  have hcap_emb : ∀ p ∈ C.sites, EmbeddingOn (d₁ p) closedUnitDisk := fun p hp =>
    ((fsCapParam_embeddingOn ht0).mono (subset_univ _)).join
      (a.diffeoOn_charts _ hp).embeddingOn (fun _ => hcap_ball)
  have hcap_maps : ∀ p ∈ C.sites, MapsTo (d₁ p) closedUnitDisk (closestChartRegion C χ p ∩ U) :=
    fun p hp _ hz => a.mapsTo _ hp (hcap_ball hz)
  have hcap_disj : C.sites.PairwiseDisjoint (fun p => d₁ p '' closedUnitDisk) :=
    fun _ hp _ hq hne => disjoint_left.mpr fun _ ⟨_, h1, e1⟩ ⟨_, h2, e2⟩ =>
      hne (unique_closest_chart hp hq (e1 ▸ (hcap_maps _ hp h1).1) (e2 ▸ (hcap_maps _ hq h2).1))
  have hinter : ∀ p ∈ C.sites, ∀ x, ∀ z ∈ closedUnitDisk, g x = d₁ p z →
      ∃ u : unitCircle, x = C.generatingCircle p .first u ∧ z = u.val := fun p hp x z hz he => by
    obtain ⟨⟨u, s⟩, rfl, hrc⟩ :=
      hpre hp ((norm_fsCapParam_le ht0 hz).trans (le_add_of_nonneg_right ht0.le)) he
    obtain ⟨hs0, rfl⟩ := (fsResCyl_eq_fsCapParam_iff ht0 (u, s) z).mp hrc
    change s = 0 at hs0; subst hs0
    exact ⟨u, C.cylinderMap_zero p u, rfl⟩
  have hgc_ex : ∀ p ∈ C.sites, ∃ gc : C.ambientSurface → openCylinder,
      (∀ b ∈ openStrip r_res, InverseGerms (C.cylinderMap p) gc b) ∧
      (∀ b ∈ openStrip r_res,
        ThickeningAt ((χ p ∘ fsThickRes t) ∘ Prod.map gc id) g (C.cylinderMap p b)) ∧
      (∀ z : ℂ, ((χ p ∘ fsThickRes t) ∘ Prod.map gc id)
        (C.generatingCircle p .first (radialDirection z), ↑(1 - ‖z‖)) = d₁ p z) := fun p hp => by
    obtain ⟨gc, hgc⟩ := (a.cylinderMap_diffeoOn hp).embeddingOn.exists_leftInverseGerms
      (isCompact_closedStrip r_res)
    have hinv : ∀ b ∈ openStrip r_res, InverseGerms (C.cylinderMap p) gc b := fun b hb =>
      (hgc b (hopen_cl hb)).inverseGerms_of_dim_eq
        ((a.cylinderMap_diffeoOn hp).localDiffeoAt b (hopen_cl hb)).same
    refine ⟨gc, hinv, fun b hb => ?_, fun z => ?_⟩
    · have x := ((fsThickRes_thickening ht0 b).join
        ((a.diffeoOn_charts _ hp).localDiffeoAt _ (hcyl_ball (hopen_cl hb)))).first
        (hnhd_cyl p hp b hb).symm
      have e := hinv b hb
      have hw : Prod.map gc id (C.cylinderMap p b, (0 : ℂ)) = (b, (0 : ℂ)) := by
        simp only [Prod.map_apply, e.leftInverse_apply, id]
      refine ⟨(LocalDiffeoAt.prodMap e.flip.localDiffeoAt (LocalDiffeoAt.id _)).join
        (hw.symm ▸ x.localDiffeoAt), ?_⟩
      have hs : Tendsto gc (𝓝 (C.cylinderMap p b)) (𝓝 b) := by
        simpa only [e.leftInverse_apply] using e.flip.smoothAt.continuousAt.tendsto
      filter_upwards [hs.eventually x.agreesOnZero, e.rightInverseNear] with y hy hd
      exact hy.trans (congrArg g hd)
    · have hu0 : (radialDirection z, (0 : ℝ)) ∈ openStrip r_res := by
        simpa [openStrip] using a.radius_pos
      have e := hinv (radialDirection z, 0) hu0
      simp only [comp_apply, Prod.map_apply, id_eq, ← C.cylinderMap_zero, e.leftInverse_apply,
        Complex.ofReal_sub, Complex.ofReal_one, fsThickRes_eq_fsCapParam t z]
      rfl
  refine ⟨⟨hemb, hcap_emb, hcap_disj, hinter, fun p hp => ?_, fun x hx => ?_, fun x _ => ?_,
    fun p hp _ hz => (hcap_maps p hp hz).2⟩, hon_cyl, hoff, hgc_ex⟩
  · obtain ⟨gc, _, hth, hcap⟩ := hgc_ex p hp
    exact ⟨(χ p ∘ fsThickRes t) ∘ Prod.map gc id, fun u => by
      rw [← C.cylinderMap_zero]
      exact hth (u, 0) (by simpa [openStrip] using a.radius_pos), hcap⟩
  · refine hoff x fun h => hx ?_
    obtain ⟨p, hp, z, hz, rfl⟩ := mem_iUnion₂.mp h
    exact a.cylinderMap_mapsTo_interior hp (hcl_mono hz)
  · by_cases e : x ∈ LocalResolution.resolvedRegion C t
    · obtain ⟨p, hp, z, hz, rfl⟩ := mem_iUnion₂.mp e
      change g (C.cylinderMap p z) ∈ U ∨ _
      rw [hon_cyl p hp z (hcl_mono hz)]
      exact Or.inl (a.mapsTo _ hp (hcyl_ball (hcl_mono hz))).2
    · exact Or.inr ⟨a.off_resolution_avoids_slits e, (hoff x e).eq_of_nhds⟩

end ControlledResolution

/-! ## Section 2 — Affine Scaling, Flat Teardrop Thickening & Block-Triangular Criterion -/

section AffineAndBlock

/-- Positive-scale affine map `(q₁, q₂) ↦ (c + α q₁, α q₂)` on `ℂ × ℂ`. -/
def fsAffineMap (c : ℂ) (α : ℝ) (q : complexTwoSpace) : complexTwoSpace :=
  (c + α • q.1, α • q.2)

lemma fsAffineMap_injective (c : ℂ) {α : ℝ} (hα : 0 < α) : Injective (fsAffineMap c α) := by
  intro p q h
  have h1 := add_left_cancel (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  exact Prod.ext (smul_right_injective ℂ hα.ne' h1) (smul_right_injective ℂ hα.ne' h2)

lemma fsAffineMap_localDiffeoAt (c : ℂ) {α : ℝ} (hα : 0 < α) (q : complexTwoSpace) :
    LocalDiffeoAt (fsAffineMap c α) q := by
  let inv : complexTwoSpace → complexTwoSpace := fun p => (α⁻¹ • (p.1 - c), α⁻¹ • p.2)
  have hsm1 : SmoothAt (fsAffineMap c α) q := by unfold fsAffineMap; fun_prop
  have hsm2 : SmoothAt inv (fsAffineMap c α q) := by dsimp only [inv]; fun_prop
  exact (LeftInverseGerm.immersionAt (g := inv) ⟨hsm1, hsm2, Eventually.of_forall fun p => by
    change (α⁻¹ • ((c + α • p.1) - c), α⁻¹ • (α • p.2)) = p
    apply Prod.ext
    · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    · rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]⟩).localDiffeoAt_of_dim_eq
        (by simp [localDim_eq_finrank])

lemma hasFDerivAt_fsAffineMap (c : ℂ) (α : ℝ) (q : complexTwoSpace) :
    HasFDerivAt (fsAffineMap c α) (α • ContinuousLinearMap.id ℝ complexTwoSpace) q := by
  have h1 : HasFDerivAt (fun p : complexTwoSpace => c + α • p.1)
      (α • ContinuousLinearMap.fst ℝ ℂ ℂ) q :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.const_smul α).const_add c
  have h2 : HasFDerivAt (fun p : complexTwoSpace => α • p.2)
      (α • ContinuousLinearMap.snd ℝ ℂ ℂ) q :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.const_smul α
  refine (h1.prodMk h2).congr_fderiv ?_
  ext ⟨u, v⟩ <;> simp

/-- Constant projection `v ↦ toComplex v.1.re v.2.im` onto `fsKinkNormalPlane ≅ ℂ`. -/
def fsNormalProjCLM : complexTwoSpace →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
     (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))

@[simp] lemma fsNormalProjCLM_re (v : complexTwoSpace) : (fsNormalProjCLM v).re = v.1.re := rfl
@[simp] lemma fsNormalProjCLM_im (v : complexTwoSpace) : (fsNormalProjCLM v).im = v.2.im := rfl

/-- Constant projection `v ↦ toComplex v.2.re v.1.im` onto `fsKinkTeardropPlane ≅ ℂ`. -/
def fsPlaneProjCLM : complexTwoSpace →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
     (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))

@[simp] lemma fsPlaneProjCLM_re (v : complexTwoSpace) : (fsPlaneProjCLM v).re = v.2.re := rfl
@[simp] lemma fsPlaneProjCLM_im (v : complexTwoSpace) : (fsPlaneProjCLM v).im = v.1.im := rfl

/-- Signed constant orthogonal-plane thickening of a teardrop disk `d = fsAffineMap c α ∘ fsToTeardropPlane ∘ d_raw`. -/
def fsTeardropFlatThick (α sgn : ℝ) (d : ℂ → complexTwoSpace) (p : complexTwoSpace) :
    complexTwoSpace :=
  d p.1 + (α • toComplex p.2.re 0, α • toComplex 0 (sgn * p.2.im))

/-- `fsTeardropFlatThick` is a `ThickeningAt` with closed-form constant `normalCoordinate`. -/
lemma fsTeardropFlatThick_spec {c : ℂ} {α sgn : ℝ} (hα : 0 < α) (hsgn : sgn = 1 ∨ sgn = -1)
    {d_raw : ℂ → ℂ} (hd : DiffeoOn d_raw closedUnitDisk) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    let d := fsAffineMap c α ∘ fsToTeardropPlane ∘ d_raw
    let w₂ := fsTeardropFlatThick α sgn d
    ThickeningAt w₂ d z ∧
    ∀ v : complexTwoSpace, normalCoordinate w₂ z v = α⁻¹ • toComplex v.1.re (sgn * v.2.im) := by
  intro d w₂
  have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  obtain ⟨d_inv, hd_inv⟩ := (hd.localDiffeoAt z hz).inverseGerms
  let winv : complexTwoSpace → complexTwoSpace := fun q =>
    (d_inv (fsFromTeardropPlane (α⁻¹ • (q.1 - c), α⁻¹ • q.2)),
     toComplex (α⁻¹ * (q.1 - c).re) (sgn * α⁻¹ * q.2.im))
  have hsm_d : SmoothAt d z :=
    ((hd.localDiffeoAt z hz).smoothAt.thenComp
      (SmoothAt.of_contDiff contDiff_fsToTeardropPlane)).thenComp
      (fsAffineMap_localDiffeoAt c hα _).smoothAt
  have hsm_w : SmoothAt w₂ (z, 0) := by
    have hd1 : SmoothAt (fun p : complexTwoSpace => d p.1) (z, 0) :=
      (SmoothAt.fst (z, (0 : ℂ))).thenComp hsm_d
    have hn : SmoothAt (fun p : complexTwoSpace =>
        (α • toComplex p.2.re 0, α • toComplex 0 (sgn * p.2.im))) (z, 0) := by
      fun_prop
    exact hd1.add hn
  have hproj_w : ∀ p : complexTwoSpace,
      fsFromTeardropPlane (α⁻¹ • ((w₂ p).1 - c), α⁻¹ • (w₂ p).2) = d_raw p.1 := fun p => by
    dsimp only [w₂, fsTeardropFlatThick, d, comp_apply, fsAffineMap, fsToTeardropPlane,
      fsFromTeardropPlane]
    apply Complex.ext <;> (simp [Complex.real_smul]; field_simp [hα.ne']; try ring)
  have hnorm_w : ∀ p : complexTwoSpace,
      toComplex (α⁻¹ * ((w₂ p).1 - c).re) (sgn * α⁻¹ * (w₂ p).2.im) = p.2 := fun p => by
    dsimp only [w₂, fsTeardropFlatThick, d, comp_apply, fsAffineMap, fsToTeardropPlane]
    apply Complex.ext
    · simp only [Prod.fst_add, toComplex_re, Complex.add_re, Complex.sub_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
        add_zero]
      field_simp [hα.ne']; ring
    · simp only [Prod.snd_add, toComplex_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul, zero_add]
      calc sgn * α⁻¹ * (α * (sgn * p.2.im)) = (sgn * sgn) * (α⁻¹ * α) * p.2.im := by ring
        _ = p.2.im := by rw [hsgn2, inv_mul_cancel₀ hα.ne', mul_one, one_mul]
  have hsm_inv : SmoothAt winv (w₂ (z, 0)) := by
    have h1 : SmoothAt (fun q : complexTwoSpace =>
        d_inv (fsFromTeardropPlane (α⁻¹ • (q.1 - c), α⁻¹ • q.2))) (w₂ (z, 0)) := by
      have ha : SmoothAt (fun q : complexTwoSpace =>
          fsFromTeardropPlane (α⁻¹ • (q.1 - c), α⁻¹ • q.2)) (w₂ (z, 0)) :=
        SmoothAt.of_contDiff (contDiff_fsFromTeardropPlane.comp
          (((contDiff_const (c := α⁻¹)).smul (contDiff_fst.sub contDiff_const)).prodMk
           ((contDiff_const (c := α⁻¹)).smul contDiff_snd)))
      exact ha.thenComp (by rw [hproj_w (z, 0)]; exact hd_inv.flip.smoothAt)
    have h2 : SmoothAt (fun q : complexTwoSpace =>
        toComplex (α⁻¹ * (q.1 - c).re) (sgn * α⁻¹ * q.2.im)) (w₂ (z, 0)) := by fun_prop
    exact h1.mk h2
  have hld : LocalDiffeoAt w₂ (z, 0) :=
    (LeftInverseGerm.immersionAt (g := winv) ⟨hsm_w, hsm_inv, by
      filter_upwards [(continuous_fst.continuousAt (x := (z, (0 : ℂ)))).eventually
        hd_inv.leftInverseNear] with p hp
      dsimp only [Function.comp_apply, winv]
      rw [hproj_w p, hnorm_w p]
      exact Prod.ext hp rfl⟩).localDiffeoAt_of_dim_eq (by simp [localDim_eq_finrank])
  have hth : ThickeningAt w₂ d z :=
    ⟨hld, Eventually.of_forall fun u => by
      dsimp only [w₂, fsTeardropFlatThick]
      apply Prod.ext <;> apply Complex.ext <;> simp⟩
  refine ⟨hth, fun v => ?_⟩
  have hP : ∀ u n : ℂ,
      α⁻¹ • toComplex (differential w₂ (z, 0) (u, n)).1.re
        (sgn * (differential w₂ (z, 0) (u, n)).2.im) = n := fun u n => by
    rw [differential_eq_fderiv]
    have hdiff_d := hsm_d.contDiffAt.differentiableAt (by simp)
    let L_n : ℂ →L[ℝ] complexTwoSpace :=
      (α • ((Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        (Complex.reCLM.prod (0 : ℂ →L[ℝ] ℝ))))).prod
      (α • ((Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((0 : ℂ →L[ℝ] ℝ).prod (sgn • Complex.imCLM)))))
    have hfw : HasFDerivAt w₂
        ((fderiv ℝ d z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
          L_n.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, 0) := by
      have h1 := hdiff_d.hasFDerivAt.comp (z, (0 : ℂ)) (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
      have h2 := L_n.hasFDerivAt.comp (z, (0 : ℂ)) (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
      refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      dsimp only [w₂, fsTeardropFlatThick, L_n, Pi.add_apply, Function.comp_apply]
      apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul]
    rw [hfw.fderiv]
    have hd_re : (fderiv ℝ d z u).1.re = 0 := by
      have hc : (fun x : ℂ => (d x).1.re) = fun _ => c.re := funext fun x => by
        simp [d, fsAffineMap, fsToTeardropPlane, Complex.real_smul]
      have hcomp := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp z
        hdiff_d.hasFDerivAt
      change ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (fderiv ℝ d z u)) = 0
      have h0 : fderiv ℝ (fun x : ℂ => (d x).1.re) z = 0 := by rw [hc]; exact fderiv_const_apply c.re
      have h1 := hcomp.fderiv
      change fderiv ℝ (fun x : ℂ => (d x).1.re) z = _ at h1
      rw [h0] at h1
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h1).symm
    have hd_im : (fderiv ℝ d z u).2.im = 0 := by
      have hc : (fun x : ℂ => (d x).2.im) = fun _ => (0 : ℝ) := funext fun x => by
        simp [d, fsAffineMap, fsToTeardropPlane, Complex.real_smul]
      have hcomp := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z
        hdiff_d.hasFDerivAt
      change ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (fderiv ℝ d z u)) = 0
      have h0 : fderiv ℝ (fun x : ℂ => (d x).2.im) z = 0 := by rw [hc]; exact fderiv_const_apply (0 : ℝ)
      have h1 := hcomp.fderiv
      change fderiv ℝ (fun x : ℂ => (d x).2.im) z = _ at h1
      rw [h0] at h1
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h1).symm
    have hadd : (fderiv ℝ d z ∘SL ContinuousLinearMap.fst ℝ ℂ ℂ +
        L_n ∘SL ContinuousLinearMap.snd ℝ ℂ ℂ) (u, n) = fderiv ℝ d z u + L_n n := rfl
    have hLn : L_n n = (α • toComplex n.re 0, α • toComplex 0 (sgn * n.im)) := by
      apply Prod.ext <;> apply Complex.ext <;> simp [L_n, Complex.real_smul]
    rw [hadd, hLn]
    apply Complex.ext
    · simp only [Prod.fst_add, Complex.add_re, hd_re, zero_add, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, toComplex_re, zero_mul, sub_zero]
      field_simp [hα.ne']
    · simp only [Prod.snd_add, Complex.add_im, hd_im, zero_add, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, toComplex_im, zero_mul, add_zero]
      calc α⁻¹ * (sgn * (α * (sgn * n.im))) = (sgn * sgn) * (α⁻¹ * α) * n.im := by ring
        _ = n.im := by rw [hsgn2, inv_mul_cancel₀ hα.ne', mul_one, one_mul]
  have hinv_r : differential w₂ (z, 0) (inverseDifferential w₂ (z, 0) v) = v := by
    have h := hld.inv_right v
    rwa [tangentProjection_eq_id] at h
  have := hP (inverseDifferential w₂ (z, 0) v).1 (inverseDifferential w₂ (z, 0) v).2
  rw [Prod.mk.eta, hinv_r] at this
  exact this.symm

/-- Block-triangular invertibility in `ℝ⁴ = fsKinkTeardropPlane ⊕ fsKinkNormalPlane` for a linear
map `L : (ℝ × ℝ) × ℂ →L[ℝ] complexTwoSpace`. -/
lemma fs_block_clm_injective (L : (ℝ × ℝ) × ℂ →L[ℝ] complexTwoSpace)
    (h1_norm : fsNormalProjCLM (L ((0, 1), 0)) = 0)
    (h2_norm : fsNormalProjCLM (L ((0, 0), 1)) = 0)
    (hdet_pl : (fsPlaneProjCLM (L ((0, 1), 0))).re * (fsPlaneProjCLM (L ((0, 0), 1))).im -
               (fsPlaneProjCLM (L ((0, 1), 0))).im * (fsPlaneProjCLM (L ((0, 0), 1))).re ≠ 0)
    (hdet_nm : (fsNormalProjCLM (L ((1, 0), 0))).re * (fsNormalProjCLM (L ((0, 0), Complex.I))).im -
               (fsNormalProjCLM (L ((1, 0), 0))).im * (fsNormalProjCLM (L ((0, 0), Complex.I))).re ≠ 0) :
    Injective L := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, b⟩, y⟩ hL0
  have hdec : ((a, b), y) =
      a • (((1 : ℝ), (0 : ℝ)), (0 : ℂ)) + b • (((0 : ℝ), (1 : ℝ)), (0 : ℂ)) +
      y.re • (((0 : ℝ), (0 : ℝ)), (1 : ℂ)) + y.im • (((0 : ℝ), (0 : ℝ)), Complex.I) := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · apply Complex.ext <;> simp [Complex.real_smul]
  have hnm0 : fsNormalProjCLM (L ((a, b), y)) = 0 := by rw [hL0, map_zero]
  rw [hdec] at hnm0
  simp only [map_add, map_smul, h1_norm, h2_norm, smul_zero, add_zero] at hnm0
  have hnr := congrArg Complex.re hnm0
  have hni := congrArg Complex.im hnm0
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.zero_im] at hnr hni
  have ha0 : a = 0 := by
    have hmul : a * ((fsNormalProjCLM (L ((1, 0), 0))).re * (fsNormalProjCLM (L ((0, 0), Complex.I))).im -
        (fsNormalProjCLM (L ((1, 0), 0))).im * (fsNormalProjCLM (L ((0, 0), Complex.I))).re) = 0 := by
      linear_combination (fsNormalProjCLM (L ((0, 0), Complex.I))).im * hnr -
        (fsNormalProjCLM (L ((0, 0), Complex.I))).re * hni
    exact (mul_eq_zero.mp hmul).resolve_right hdet_nm
  have hyi0 : y.im = 0 := by
    have hmul : y.im * ((fsNormalProjCLM (L ((1, 0), 0))).re * (fsNormalProjCLM (L ((0, 0), Complex.I))).im -
        (fsNormalProjCLM (L ((1, 0), 0))).im * (fsNormalProjCLM (L ((0, 0), Complex.I))).re) = 0 := by
      linear_combination -(fsNormalProjCLM (L ((1, 0), 0))).im * hnr +
        (fsNormalProjCLM (L ((1, 0), 0))).re * hni
    exact (mul_eq_zero.mp hmul).resolve_right hdet_nm
  have hpl0 : fsPlaneProjCLM (L ((a, b), y)) = 0 := by rw [hL0, map_zero]
  rw [hdec, ha0, hyi0, zero_smul, zero_smul, zero_add, add_zero,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul] at hpl0
  have hpr := congrArg Complex.re hpl0
  have hpi := congrArg Complex.im hpl0
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.zero_im] at hpr hpi
  have hb0 : b = 0 := by
    have hmul : b * ((fsPlaneProjCLM (L ((0, 1), 0))).re * (fsPlaneProjCLM (L ((0, 0), 1))).im -
        (fsPlaneProjCLM (L ((0, 1), 0))).im * (fsPlaneProjCLM (L ((0, 0), 1))).re) = 0 := by
      linear_combination (fsPlaneProjCLM (L ((0, 0), 1))).im * hpr -
        (fsPlaneProjCLM (L ((0, 0), 1))).re * hpi
    exact (mul_eq_zero.mp hmul).resolve_right hdet_pl
  have hyr0 : y.re = 0 := by
    have hmul : y.re * ((fsPlaneProjCLM (L ((0, 1), 0))).re * (fsPlaneProjCLM (L ((0, 0), 1))).im -
        (fsPlaneProjCLM (L ((0, 1), 0))).im * (fsPlaneProjCLM (L ((0, 0), 1))).re) = 0 := by
      linear_combination -(fsPlaneProjCLM (L ((0, 1), 0))).im * hpr +
        (fsPlaneProjCLM (L ((0, 1), 0))).re * hpi
    exact (mul_eq_zero.mp hmul).resolve_right hdet_pl
  apply Prod.ext
  · exact Prod.ext ha0 hb0
  · exact Complex.ext hyr0 hyi0

/-- Smooth map `(ℝ × ℝ) × ℂ → complexTwoSpace` with invertible block-triangular derivative is
`LocalDiffeoAt`. -/
lemma fs_block_localDiffeoAt {S : (ℝ × ℝ) × ℂ → complexTwoSpace} {q : (ℝ × ℝ) × ℂ}
    (hS : SmoothAt S q)
    (h1_norm : fsNormalProjCLM (fderiv ℝ S q ((0, 1), 0)) = 0)
    (h2_norm : fsNormalProjCLM (fderiv ℝ S q ((0, 0), 1)) = 0)
    (hdet_pl : (fsPlaneProjCLM (fderiv ℝ S q ((0, 1), 0))).re *
                 (fsPlaneProjCLM (fderiv ℝ S q ((0, 0), 1))).im -
               (fsPlaneProjCLM (fderiv ℝ S q ((0, 1), 0))).im *
                 (fsPlaneProjCLM (fderiv ℝ S q ((0, 0), 1))).re ≠ 0)
    (hdet_nm : (fsNormalProjCLM (fderiv ℝ S q ((1, 0), 0))).re *
                 (fsNormalProjCLM (fderiv ℝ S q ((0, 0), Complex.I))).im -
               (fsNormalProjCLM (fderiv ℝ S q ((1, 0), 0))).im *
                 (fsNormalProjCLM (fderiv ℝ S q ((0, 0), Complex.I))).re ≠ 0) :
    LocalDiffeoAt S q := by
  have hinj : Injective (fderiv ℝ S q) :=
    fs_block_clm_injective (fderiv ℝ S q) h1_norm h2_norm hdet_pl hdet_nm
  have himm : ImmersionAt S q :=
    ⟨hS, InjectiveDifferential.iff_injective_of_vectorSource.mpr (by rwa [differential_eq_fderiv])⟩
  exact himm.localDiffeoAt_of_dim_eq (by
    simp [localDim_eq_finrank, Module.finrank_prod, Complex.finrank_real_complex])

/-- 2D real determinant on `ℂ × ℂ`. -/
def fsDet2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma fsDet2_add_right (u v w : ℂ) : fsDet2 u (v + w) = fsDet2 u v + fsDet2 u w := by
  unfold fsDet2; simp; ring

lemma fsDet2_smul_right (u v : ℂ) (c : ℝ) : fsDet2 u (c • v) = c * fsDet2 u v := by
  unfold fsDet2; simp [Complex.real_smul]; ring

end AffineAndBlock

/-! ## Section 3 — Single-Site Blended Wedge Thickening -/

section WedgeThickening

set_option maxHeartbeats 0 in
/-- Single-site blended wedge thickening `s : C.ambientSurface × ℂ → complexTwoSpace` matching
`d₁` on `.first` and `d₂ = fsAffineMap c α ∘ fsToTeardropPlane ∘ d_raw` on `.second`, with
automatic nullhomotopic `frameTransition` for BOTH `M = 1` and `M = conj`! -/
theorem fs_exists_wedge_thickening_site
    {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {g : C.ambientSurface → complexTwoSpace}
    {d₁ : ℂ → complexTwoSpace} {c : ℂ} {α : ℝ} (hα : 0 < α)
    {r_res t ε : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 64) (htr : t < r_res) (_hr_lt : r_res < 1 / 4)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    {s_cyl : C.ambientSurface × ℂ → complexTwoSpace}
    (hcyl_dif : DiffeoOn (C.cylinderMap p) (closedStrip r_res))
    (hcyl_th : ∀ b ∈ openStrip r_res, ThickeningAt s_cyl g (C.cylinderMap p b))
    (hcyl_d1 : ∀ z : ℂ, s_cyl (C.generatingCircle p .first (radialDirection z), ↑(1 - ‖z‖)) = d₁ z)
    {d_raw : ℂ → ℂ} (hd_dif : DiffeoOn d_raw closedUnitDisk)
    (hcol_eq : ∀ s ρ : ℝ, |s| ≤ t / 2 → |ρ - 1| ≤ ε →
      s_cyl (C.cylinderMap p (1, s), toComplex (-(1 - ρ)) 0) =
        fsAffineMap c α (fsToTeardropPlane (d_raw (ρ • (circleParam s).val))))
    (hg_bdy : ∀ v : unitCircle,
      g (C.generatingCircle p .second v) = fsAffineMap c α (fsToTeardropPlane (d_raw v.val)))
    (hg_sm : ∀ v : unitCircle, SmoothAt g (C.generatingCircle p .second v))
    (hg_u_pos : ∀ v : unitCircle,
      0 < (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0).1.re) :
    let d₂ := fsAffineMap c α ∘ fsToTeardropPlane ∘ d_raw
    ∃ s : C.ambientSurface × ℂ → complexTwoSpace,
      (∀ u, ThickeningAt s g (C.generatingCircle p .first u)) ∧
      (∀ v, ThickeningAt s g (C.generatingCircle p .second v)) ∧
      (∀ᶠ z : ℂ in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .first (radialDirection z), ↑(1 - ‖z‖)) = d₁ z) ∧
      (∀ᶠ z : ℂ in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .second (radialDirection z), ↑(-(1 - ‖z‖))) = d₂ z) ∧
      (∀ M ∈ ({1, Complex.conjCLE.toContinuousLinearMap} : Set (ℂ →L[ℝ] ℂ)),
        ∃ w₂ : ambientSelfMap,
          (∀ z ∈ closedUnitDisk, ThickeningAt w₂ d₂ z) ∧
          NullhomotopicIn (isomorphismLocus ℂ ℂ)
            (fun v : unitCircle =>
              frameTransition (changeNormalFrame s (fun _ => M) ∘ C.outletChart p .second 1)
                w₂ v.val)) := by
  classical
  intro d₂
  -- Left-inverse germ `τ` of `C.torusInclusion p` along `range (TorusFactor.second.coordinateCircle)`:
  have hK_tor_sub : range (TorusFactor.second.coordinateCircle) ⊆ torusChartSource := by
    rintro _ ⟨v, rfl⟩
    exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v))
  have hK_tor_comp : IsCompact (range (TorusFactor.second.coordinateCircle)) :=
    isCompact_range (continuous_const.prodMk continuous_id)
  obtain ⟨τ, hτ⟩ := ((C.diffeoOn_torusInclusion hp).embeddingOn.mono hK_tor_sub).exists_leftInverseGerms
    hK_tor_comp
  have hτ_inv : ∀ v : unitCircle, InverseGerms (C.torusInclusion p) τ (1, v) := fun v =>
    (hτ (1, v) (mem_range_self v)).inverseGerms_of_dim_eq
      ((C.diffeoOn_torusInclusion hp).localDiffeoAt (1, v) (hK_tor_sub (mem_range_self v))).same
  -- Smoothness and 2D-plane Jacobian of `d₂` on `closedUnitDisk`:
  have hd2_sm : ∀ z ∈ closedUnitDisk, SmoothAt d₂ z := fun z hz =>
    ((hd_dif.localDiffeoAt z hz).smoothAt.thenComp
      (SmoothAt.of_contDiff contDiff_fsToTeardropPlane)).thenComp
      (fsAffineMap_localDiffeoAt c hα _).smoothAt
  have hd2_polar_det : ∀ θ : ℝ,
      fsDet2
        (fsPlaneProjCLM (deriv (fun u : ℝ => d₂ (circleParam u).val) θ))
        (fsPlaneProjCLM (deriv (fun ρ : ℝ => d₂ (ρ • (circleParam θ).val)) 1)) ≠ 0 := fun θ => by
    let P : ℝ × ℝ → ℂ := fun q => q.2 • (circleParam q.1).val
    have hP_ld : LocalDiffeoAt P (θ, 1) := by
      have h1 : LocalDiffeoAt (fun q : ℝ × ℝ => (circleParam q.1, q.2)) (θ, 1) :=
        (localDiffeoAt_circleParam θ).prodMap (LocalDiffeoAt.id 1)
      exact h1.join (localDiffeoAt_fromPolar (q := (circleParam θ, (1 : ℝ))) zero_lt_one)
    have hv_mem : (circleParam θ).val ∈ closedUnitDisk := by
      rw [mem_closedUnitDisk_iff, unitSphere.unit]
    have hcomp_ld : LocalDiffeoAt (d_raw ∘ P) (θ, 1) :=
      hP_ld.join (by
        have : P (θ, 1) = (circleParam θ).val := by simp [P]
        rw [this]; exact hd_dif.localDiffeoAt _ hv_mem)
    have hdiff := hcomp_ld.smoothAt.contDiffAt.differentiableAt (by simp)
    have hinj : Injective (fderiv ℝ (d_raw ∘ P) (θ, 1)) := by
      have hi := InjectiveDifferential.iff_injective_of_vectorSource.mp
        hcomp_ld.toImmersionAt.injectiveDifferential
      rwa [differential_eq_fderiv] at hi
    have hpl_eq : ∀ z : ℂ, fsPlaneProjCLM (d₂ z) = toComplex (α * (3 / 4)) c.im + α • d_raw z :=
      fun z => by
        dsimp only [d₂, comp_apply, fsAffineMap, fsToTeardropPlane]
        apply Complex.ext <;> simp [Complex.real_smul]
    have hd_u : fsPlaneProjCLM (deriv (fun u : ℝ => d₂ (circleParam u).val) θ) =
        α • fderiv ℝ (d_raw ∘ P) (θ, 1) (1, 0) := by
      have h1 : HasDerivAt (fun u : ℝ => (d_raw ∘ P) (u, 1))
          (fderiv ℝ (d_raw ∘ P) (θ, 1) (1, 0)) θ :=
        hdiff.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (1 : ℝ)))
      have h2 := (h1.const_smul α).const_add (toComplex (α * (3 / 4)) c.im)
      have hcp_d := (((smoothAt_circleParam θ).thenComp (SmoothAt.sphere_inclusion _)).contDiffAt.differentiableAt
        (by simp)).hasDerivAt
      have hd2_u : HasDerivAt (fun u : ℝ => d₂ (circleParam u).val)
          (fderiv ℝ d₂ (circleParam θ).val (deriv (fun u : ℝ => (circleParam u).val) θ)) θ :=
        ((hd2_sm _ hv_mem).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ hcp_d
      have h3 : HasDerivAt (fun u : ℝ => fsPlaneProjCLM (d₂ (circleParam u).val))
          (fsPlaneProjCLM (deriv (fun u : ℝ => d₂ (circleParam u).val) θ)) θ := by
        rw [hd2_u.deriv]; exact fsPlaneProjCLM.hasFDerivAt.comp_hasDerivAt θ hd2_u
      have hfeq : (fun u : ℝ => fsPlaneProjCLM (d₂ (circleParam u).val)) =
          fun u : ℝ => toComplex (α * (3 / 4)) c.im + α • (d_raw ∘ P) (u, 1) :=
        funext fun u => by simp [hpl_eq, P]
      exact h3.unique (hfeq ▸ h2)
    have hd_r : fsPlaneProjCLM (deriv (fun ρ : ℝ => d₂ (ρ • (circleParam θ).val)) 1) =
        α • fderiv ℝ (d_raw ∘ P) (θ, 1) (0, 1) := by
      have h1 : HasDerivAt (fun ρ : ℝ => (d_raw ∘ P) (θ, ρ))
          (fderiv ℝ (d_raw ∘ P) (θ, 1) (0, 1)) 1 :=
        hdiff.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
          ((hasDerivAt_const (1 : ℝ) θ).prodMk (hasDerivAt_id (1 : ℝ)))
      have h2 := (h1.const_smul α).const_add (toComplex (α * (3 / 4)) c.im)
      have hpr_d : HasDerivAt (fun ρ : ℝ => ρ • (circleParam θ).val) (circleParam θ).val 1 := by
        have h := (hasDerivAt_id (1 : ℝ)).smul_const (circleParam θ).val
        simpa only [id_eq, one_smul] using h
      have h1_eq : (1 : ℝ) • (circleParam θ).val = (circleParam θ).val := one_smul _ _
      have hd2_r : HasDerivAt (fun ρ : ℝ => d₂ (ρ • (circleParam θ).val))
          (fderiv ℝ d₂ ((1 : ℝ) • (circleParam θ).val) (circleParam θ).val) 1 :=
        ((hd2_sm _ (h1_eq.symm ▸ hv_mem)).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          (1 : ℝ) hpr_d
      have h3 : HasDerivAt (fun ρ : ℝ => fsPlaneProjCLM (d₂ (ρ • (circleParam θ).val)))
          (fsPlaneProjCLM (deriv (fun ρ : ℝ => d₂ (ρ • (circleParam θ).val)) 1)) 1 := by
        rw [hd2_r.deriv]; exact fsPlaneProjCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hd2_r
      have hfeq : (fun ρ : ℝ => fsPlaneProjCLM (d₂ (ρ • (circleParam θ).val))) =
          fun ρ : ℝ => toComplex (α * (3 / 4)) c.im + α • (d_raw ∘ P) (θ, ρ) :=
        funext fun ρ => by simp [hpl_eq, P]
      exact h3.unique (hfeq ▸ h2)
    rw [hd_u, hd_r]
    intro h0
    set w1 := fderiv ℝ (d_raw ∘ P) (θ, 1) (1, 0)
    set w2 := fderiv ℝ (d_raw ∘ P) (θ, 1) (0, 1)
    have hdet0 : fsDet2 w1 w2 = 0 := by
      have heq : fsDet2 (α • w1) (α • w2) = α ^ 2 * fsDet2 w1 w2 := by
        unfold fsDet2; simp [Complex.real_smul]; ring
      rw [heq] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hα.ne')
    by_cases hw1 : w1 = 0
    · have := hinj (hw1.trans (map_zero _).symm); simp at this
    · have hdep : ∃ a b : ℝ, (a, b) ≠ (0, 0) ∧ a • w1 + b • w2 = 0 := by
        by_cases hre : w1.re ≠ 0
        · refine ⟨-w2.re, w1.re, fun h => hre (congrArg Prod.snd h), ?_⟩
          apply Complex.ext
          · simp [Complex.real_smul]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
            unfold fsDet2 at hdet0; linarith
        · push Not at hre
          have him : w1.im ≠ 0 := fun h => hw1 (Complex.ext hre h)
          refine ⟨-w2.im, w1.im, fun h => him (congrArg Prod.snd h), ?_⟩
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
            unfold fsDet2 at hdet0; linarith
          · simp [Complex.real_smul]; ring
      obtain ⟨a, b, hab, hlin⟩ := hdep
      have hker : fderiv ℝ (d_raw ∘ P) (θ, 1) (a, b) = 0 := by
        have hdec : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hdec, map_add, map_smul, map_smul]; exact hlin
      exact hab (hinj (hker.trans (map_zero _).symm))
  -- Constant sign `ε_im ∈ {+1, -1}` of `fsDet2 (normalProj ∂_φ g, normalProj ∂_{y.im} s_cyl)` on `|s| ≤ t/2`:
  let S_cyl : (ℝ × ℝ) × ℂ → complexTwoSpace := fun q =>
    s_cyl (C.cylinderMap p (circleParam q.1.1, q.1.2), q.2)
  have hScyl_ld : ∀ s : ℝ, |s| < r_res → LocalDiffeoAt S_cyl ((0, s), 0) := fun s hs => by
    have h1 : LocalDiffeoAt (fun q : ℝ × ℝ => (circleParam q.1, q.2)) (0, s) :=
      (localDiffeoAt_circleParam 0).prodMap (LocalDiffeoAt.id s)
    have h2 : LocalDiffeoAt (C.cylinderMap p) (1, s) :=
      hcyl_dif.localDiffeoAt (1, s) (show |s| ≤ r_res from hs.le)
    have h3 : LocalDiffeoAt (fun q : (ℝ × ℝ) × ℂ =>
        (C.cylinderMap p (circleParam q.1.1, q.1.2), q.2)) ((0, s), (0 : ℂ)) :=
      (h1.join (by simpa only [circleParam_zero] using h2)).prodMap (LocalDiffeoAt.id (0 : ℂ))
    exact h3.join (by
      simpa only [circleParam_zero] using (hcyl_th (1, s) hs).localDiffeoAt)
  let detCyl : ℝ → ℝ := fun s =>
    fsDet2
      (fsNormalProjCLM (fderiv ℝ S_cyl ((0, s), 0) ((1, 0), 0)))
      (fsNormalProjCLM (fderiv ℝ S_cyl ((0, s), 0) ((0, 0), Complex.I)))
  have hdetCyl_ne : ∀ s : ℝ, |s| ≤ t / 2 → detCyl s ≠ 0 := fun s hs => by
    have hsr : |s| < r_res := by linarith
    have hld := hScyl_ld s hsr
    have hdiff := hld.smoothAt.contDiffAt.differentiableAt (by simp)
    have hsurj : Surjective (fderiv ℝ S_cyl ((0, s), 0)) := by
      have hs' := SurjectiveDifferential.iff_surjective_of_vectorTarget.mp hld.surjectiveDifferential
      rwa [differential_eq_fderiv] at hs'
    have h1n : fsNormalProjCLM (fderiv ℝ S_cyl ((0, s), 0) ((0, 1), 0)) = 0 := by
      have hev : (fun u : ℝ => fsNormalProjCLM (S_cyl ((0, u), 0))) =ᶠ[𝓝 s]
          fun _ => toComplex c.re 0 :=
        Filter.eventually_of_mem (Ioo_mem_nhds (show -r_res < s by linarith [(abs_le.mp hs).1])
          (show s < r_res by linarith [(abs_le.mp hs).2])) fun u hu => by
            have hu' : (1, u) ∈ openStrip r_res := abs_lt.mpr hu
            have h0 : S_cyl ((0, u), 0) = g (C.generatingCircle p .second (circleParam u)) := by
              dsimp only [S_cyl]; rw [circleParam_zero, (hcyl_th (1, u) hu').apply_zero]; rfl
            dsimp only; rw [h0, hg_bdy]
            apply Complex.ext <;> simp [fsAffineMap, fsToTeardropPlane, Complex.real_smul]
      have hd := (fsNormalProjCLM.hasFDerivAt.comp _ hdiff.hasFDerivAt).comp_hasDerivAt s
        (((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)).prodMk (hasDerivAt_const s (0 : ℂ)))
      have hd0 : deriv (fun u : ℝ => fsNormalProjCLM (S_cyl ((0, u), 0))) s = 0 := by
        rw [hev.deriv_eq, deriv_const]
      exact hd.deriv.symm.trans hd0
    have h2n : fsNormalProjCLM (fderiv ℝ S_cyl ((0, s), 0) ((0, 0), 1)) = 0 := by
      have hev : (fun x : ℝ => fsNormalProjCLM (S_cyl ((0, s), (x : ℂ)))) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => toComplex c.re 0 :=
        Filter.eventually_of_mem (Ioo_mem_nhds (show -ε < 0 by linarith) hε0) fun x hx => by
          have hρ : |(1 + x) - 1| ≤ ε := by
            rw [add_sub_cancel_left]; exact (abs_lt.mpr hx).le
          have hx_tc : (x : ℂ) = toComplex (-(1 - (1 + x))) 0 := by
            apply Complex.ext <;> simp
          have h0 : S_cyl ((0, s), (x : ℂ)) = d₂ ((1 + x) • (circleParam s).val) := by
            dsimp only [S_cyl]; rw [circleParam_zero, hx_tc]; exact hcol_eq s (1 + x) hs hρ
          dsimp only; rw [h0]
          apply Complex.ext <;> simp [d₂, fsAffineMap, fsToTeardropPlane, Complex.real_smul]
      have htc_d : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
      have hd := (fsNormalProjCLM.hasFDerivAt.comp _ hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), s)).prodMk htc_d)
      have hd0 : deriv (fun x : ℝ => fsNormalProjCLM (S_cyl ((0, s), (x : ℂ)))) 0 = 0 := by
        rw [hev.deriv_eq, deriv_const]
      exact hd.deriv.symm.trans hd0
    intro hd0
    set u := fsNormalProjCLM (fderiv ℝ S_cyl ((0, s), 0) ((1, 0), 0))
    set v := fsNormalProjCLM (fderiv ℝ S_cyl ((0, s), 0) ((0, 0), Complex.I))
    have hsurj_n : ∀ w : ℂ, ∃ a d : ℝ, a • u + d • v = w := fun w => by
      obtain ⟨⟨⟨a, b⟩, y⟩, hq⟩ := hsurj (toComplex w.re 0, toComplex 0 w.im)
      refine ⟨a, y.im, ?_⟩
      have hdec : ((a, b), y) =
          a • (((1 : ℝ), (0 : ℝ)), (0 : ℂ)) + b • (((0 : ℝ), (1 : ℝ)), (0 : ℂ)) +
          y.re • (((0 : ℝ), (0 : ℝ)), (1 : ℂ)) + y.im • (((0 : ℝ), (0 : ℝ)), Complex.I) := by
        apply Prod.ext
        · apply Prod.ext <;> simp
        · apply Complex.ext <;> simp [Complex.real_smul]
      have hfn := congrArg fsNormalProjCLM hq
      rw [hdec] at hfn
      simp only [map_add, map_smul, h1n, h2n, smul_zero, add_zero] at hfn
      exact hfn.trans (by apply Complex.ext <;> simp)
    obtain ⟨a1, d1, h1⟩ := hsurj_n 1
    obtain ⟨a2, d2, h2⟩ := hsurj_n Complex.I
    have hd_calc : fsDet2 1 Complex.I = (a1 * d2 - a2 * d1) * fsDet2 u v := by
      rw [← h1, ← h2]
      unfold fsDet2
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have h1i : fsDet2 1 Complex.I = 1 := by unfold fsDet2; simp
    have hduv : fsDet2 u v = 0 := hd0
    rw [h1i, hduv, mul_zero] at hd_calc
    norm_num at hd_calc
  have hdetCyl_cont : ContinuousOn detCyl (Icc (-(t / 2)) (t / 2)) := by
    intro s hs
    have hsr : |s| < r_res := by rcases hs with ⟨h1, h2⟩; rw [abs_lt]; constructor <;> linarith
    have hcd2 : ContDiffAt ℝ (2 : ℕ∞) S_cyl ((0, s), 0) :=
      (hScyl_ld s hsr).smoothAt.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := _root_.mem_nhds_iff.mp (hcd2.eventually (by simp))
    have hfd_at : ContinuousAt (fderiv ℝ S_cyl) ((0, s), 0) :=
      ((ContDiffOn.continuousOn_fderivWithin
        (fun q hq => (show ContDiffAt ℝ (2 : ℕ∞) S_cyl q from hV_sub hq).contDiffWithinAt)
        hV_open.uniqueDiffOn (by simp)).congr
        fun q hq => (fderivWithin_of_isOpen hV_open hq).symm).continuousAt (hV_open.mem_nhds hV_mem)
    have hfd_comp : ContinuousAt (fun x : ℝ => fderiv ℝ S_cyl ((0, x), 0)) s :=
      hfd_at.comp (f := fun x : ℝ => (((0 : ℝ), x), (0 : ℂ))) (by fun_prop)
    have hu_c : ContinuousAt (fun x : ℝ =>
        fsNormalProjCLM (fderiv ℝ S_cyl ((0, x), 0) ((1, 0), 0))) s :=
      fsNormalProjCLM.continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ complexTwoSpace (((1 : ℝ), (0 : ℝ)), (0 : ℂ))).continuous.continuousAt.comp
          hfd_comp)
    have hv_c : ContinuousAt (fun x : ℝ =>
        fsNormalProjCLM (fderiv ℝ S_cyl ((0, x), 0) ((0, 0), Complex.I))) s :=
      fsNormalProjCLM.continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ complexTwoSpace (((0 : ℝ), (0 : ℝ)), Complex.I)).continuous.continuousAt.comp
          hfd_comp)
    exact (((Complex.continuous_re.continuousAt.comp hu_c).mul
      (Complex.continuous_im.continuousAt.comp hv_c)).sub
      ((Complex.continuous_im.continuousAt.comp hu_c).mul
      (Complex.continuous_re.continuousAt.comp hv_c))).continuousWithinAt
  let ε_im : ℝ := if 0 < detCyl 0 then 1 else -1
  have hεim_sign : ε_im = 1 ∨ ε_im = -1 := by dsimp only [ε_im]; split_ifs <;> simp
  have hdetCyl_pos : ∀ s : ℝ, |s| ≤ t / 2 → 0 < ε_im * detCyl s := fun s hs => by
    have h0_pos : 0 < ε_im * detCyl 0 := by
      have hne0 := hdetCyl_ne 0 (by rw [abs_zero]; positivity)
      dsimp only [ε_im]
      split_ifs with hp0
      · linarith
      · push Not at hp0; nlinarith [lt_of_le_of_ne hp0 hne0]
    by_contra hle; push Not at hle
    have hne := hdetCyl_ne s hs
    have hneg : ε_im * detCyl s < 0 := by
      apply lt_of_le_of_ne hle
      exact mul_ne_zero (by rcases hεim_sign with h | h <;> rw [h] <;> norm_num) hne
    have hcont' : ContinuousOn (fun x => ε_im * detCyl x) (Icc (-(t / 2)) (t / 2)) :=
      continuousOn_const.mul hdetCyl_cont
    rcases abs_le.mp hs with ⟨hs1, hs2⟩
    rcases le_or_gt 0 s with hord | hord
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hord
        (hcont'.mono (Icc_subset_Icc (by linarith) hs2)) ⟨hneg.le, h0_pos.le⟩
      exact (mul_ne_zero (by rcases hεim_sign with h | h <;> rw [h] <;> norm_num)
        (hdetCyl_ne x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))) hx0
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hord.le
        (hcont'.mono (Icc_subset_Icc hs1 (by linarith))) ⟨hneg.le, h0_pos.le⟩
      exact (mul_ne_zero (by rcases hεim_sign with h | h <;> rw [h] <;> norm_num)
        (hdetCyl_ne x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))) hx0
  -- Outer thickening `s_out`:
  let s_out : C.ambientSurface × ℂ → complexTwoSpace := fun q =>
    g q.1 + (d₂ ((1 + q.2.re) • (τ q.1).2.val) - d₂ (τ q.1).2.val) +
      (0, toComplex 0 (ε_im * α * q.2.im))
  have hsout_zero : ∀ x, s_out (x, 0) = g x := fun x => by
    dsimp only [s_out]
    apply Prod.ext <;> apply Complex.ext <;> simp
  have hsout_bdy : ∀ (v : unitCircle) (ρ : ℝ),
      s_out (C.generatingCircle p .second v, toComplex (-(1 - ρ)) 0) = d₂ (ρ • v.val) :=
    fun v ρ => by
      dsimp only [s_out]
      have hτv : τ (C.generatingCircle p .second v) = (1, v) := (hτ_inv v).leftInverse_apply
      rw [hτv, hg_bdy v, toComplex_re, toComplex_im, show 1 + -(1 - ρ) = ρ by ring]
      change d₂ v.val + (d₂ (ρ • v.val) - d₂ v.val) + (0, toComplex 0 (ε_im * α * 0)) = d₂ (ρ • v.val)
      rw [mul_zero, show toComplex 0 0 = (0 : ℂ) from by apply Complex.ext <;> simp,
        show ((0 : ℂ), (0 : ℂ)) = (0 : complexTwoSpace) from rfl, add_zero, add_sub_cancel]
  have hsout_sm : ∀ v : unitCircle, SmoothAt s_out (C.generatingCircle p .second v, 0) := fun v => by
    have hτ_sm : SmoothAt τ (C.generatingCircle p .second v) := (hτ_inv v).flip.smoothAt
    have hτv : τ (C.generatingCircle p .second v) = (1, v) := (hτ_inv v).leftInverse_apply
    have hv_mem : v.val ∈ closedUnitDisk := by rw [mem_closedUnitDisk_iff, unitSphere.unit]
    have hg1 : SmoothAt (fun q : C.ambientSurface × ℂ => g q.1)
        (C.generatingCircle p .second v, 0) := (SmoothAt.fst _).thenComp (hg_sm v)
    have hτ2 : SmoothAt (fun q : C.ambientSurface × ℂ => (τ q.1).2.val)
        (C.generatingCircle p .second v, 0) :=
      (((SmoothAt.fst _).thenComp hτ_sm).thenComp (SmoothAt.snd _)).thenComp
        (SmoothAt.sphere_inclusion _)
    have h1r : SmoothAt (fun q : C.ambientSurface × ℂ => (1 + q.2.re) • (τ q.1).2.val)
        (C.generatingCircle p .second v, 0) :=
      ((SmoothAt.const _ (1 : ℝ)).add ((SmoothAt.snd _).thenComp
        (SmoothAt.of_contDiff Complex.reCLM.contDiff))).smul hτ2
    have hd_a : SmoothAt (fun q : C.ambientSurface × ℂ => d₂ ((1 + q.2.re) • (τ q.1).2.val))
        (C.generatingCircle p .second v, 0) :=
      h1r.thenComp (by simpa only [hτv, Complex.zero_re, add_zero, one_smul] using hd2_sm v.val hv_mem)
    have hd_b : SmoothAt (fun q : C.ambientSurface × ℂ => d₂ (τ q.1).2.val)
        (C.generatingCircle p .second v, 0) :=
      hτ2.thenComp (by simpa only [hτv] using hd2_sm v.val hv_mem)
    have him : SmoothAt (fun q : C.ambientSurface × ℂ =>
        ((0 : ℂ), toComplex 0 (ε_im * α * q.2.im))) (C.generatingCircle p .second v, 0) := by
      fun_prop
    exact (hg1.add (hd_a.sub hd_b)).add him
  -- Smooth cutoff `α_cut` equal to `1` near `K₀` and supported inside `K₁ᶜ ∩ C.cylinderMap p '' openStrip r_res`:
  let K₀ : Set C.ambientSurface :=
    range (C.generatingCircle p .first) ∪
      (fun s : ℝ => C.cylinderMap p (1, s)) '' Icc (-(t / 4)) (t / 4)
  let S₁ : Set unitCircle := {v : unitCircle | t / 2 ≤ |argumentLift (-1 / 2) v|}
  let K₁ : Set C.ambientSurface := C.generatingCircle p .second '' S₁
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn hp .first).cont)).union
      (isCompact_Icc.image_of_continuousOn
        (hcyl_dif.cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => show |s| ≤ r_res from abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  have hS₁_closed : IsClosed S₁ := by
    rw [← isOpen_compl_iff]
    have heq : S₁ᶜ = circleParam '' Ioo (-(t / 2)) (t / 2) := by
      ext v; simp only [S₁, mem_compl_iff, mem_ofPred_eq, not_le, mem_image, mem_Ioo]
      constructor
      · intro h
        exact ⟨argumentLift (-1 / 2) v, abs_lt.mp h, circleParam_argumentLift (-1 / 2) v⟩
      · rintro ⟨s, hs, rfl⟩
        rw [argumentLift_circleParam ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        exact abs_lt.mpr hs
    rw [heq]
    have hd_cp : DiffeoOn circleParam (Ioo (-(t / 2)) (t / 2)) :=
      ⟨fun s _ => localDiffeoAt_circleParam s, fun s1 h1 s2 h2 he =>
        (circleParam_eq_of_close (abs_lt.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)).mp he⟩
    exact hd_cp.image isOpen_Ioo
  have hK₁_comp : IsCompact K₁ :=
    hS₁_closed.isCompact.image_of_continuousOn
      (continuousOn_univ.mp (C.generatingCircle_embeddingOn hp .second).cont).continuousOn
  have hcyl_img_open : IsOpen (C.cylinderMap p '' openStrip r_res) :=
    (hcyl_dif.mono (fun b (h : |b.2| < r_res) => h.le)).image (openStrip_open r_res)
  let W₀ : Set C.ambientSurface := K₁ᶜ ∩ (C.cylinderMap p '' openStrip r_res)
  have hW₀_open : IsOpen W₀ := hK₁_comp.isClosed.isOpen_compl.inter hcyl_img_open
  have hK₀_sub : K₀ ⊆ W₀ := by
    rintro x (⟨u, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨?_, (u, 0), by simpa [openStrip] using ht0.trans htr, C.cylinderMap_zero p u⟩
      rintro ⟨v, hv, he⟩
      have h1 := (C.torusInclusion_eq hp hp
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v)))
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u)))
        he).2
      have hv1 : v = 1 := congrArg Prod.snd h1
      subst hv1
      have harg : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
        rw [← circleParam_zero]; exact argumentLift_circleParam ⟨by norm_num, by norm_num⟩
      have : t / 2 ≤ |argumentLift (-1 / 2) (1 : unitCircle)| := hv
      rw [harg, abs_zero] at this; linarith
    · have hsr : |s| < r_res := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨?_, (1, s), hsr, rfl⟩
      rintro ⟨v, hv, he⟩
      have htc : cylinderParam (1, s) ∈ torusChartSource :=
        puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second (circleParam s)))
      have h1 := (C.torusInclusion_eq hp hp
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v)))
        htc he).2
      have hvs : v = circleParam s := congrArg Prod.snd h1
      subst hvs
      have harg : argumentLift (-1 / 2) (circleParam s) = s :=
        argumentLift_circleParam ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have : t / 2 ≤ |argumentLift (-1 / 2) (circleParam s)| := hv
      rw [harg] at this; linarith [(abs_le.mpr ⟨hs.1, hs.2⟩ : |s| ≤ t / 4)]
  obtain ⟨α_cut, hα_cut, hα_one, hα_supp⟩ :=
    exists_smooth_cutoff hK₀_comp (fun x hx => hW₀_open.mem_nhds (hK₀_sub hx))
  -- Blended wedge thickening `s`:
  let s : C.ambientSurface × ℂ → complexTwoSpace := fun q =>
    α_cut q.1 • s_cyl q + (1 - α_cut q.1) • s_out q
  have hs_on_K0 : ∀ x ∈ K₀, s =ᶠ[𝓝 (x, (0 : ℂ))] s_cyl := fun x hx =>
    (continuous_fst.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp hα_one x hx)).mono fun q hq => by
        dsimp only [s]; rw [hq, one_smul, sub_self, zero_smul, add_zero]
  have hs_off_supp : ∀ x, x ∉ tsupport α_cut → s =ᶠ[𝓝 (x, (0 : ℂ))] s_out := fun x hx =>
    (continuous_fst.continuousAt (x := (x, (0 : ℂ))) |>.eventually
      ((isClosed_tsupport α_cut).isOpen_compl.eventually_mem hx)).mono fun q hq => by
        dsimp only [s]
        rw [image_eq_zero_of_notMem_tsupport hq, zero_smul, sub_zero, one_smul, zero_add]
  have hs_bdy_2 : ∀ z : ℂ, |‖z‖ - 1| ≤ ε →
      s (C.generatingCircle p .second (radialDirection z), ↑(-(1 - ‖z‖))) = d₂ z := fun z hz => by
    have hz_pos : 0 < ‖z‖ := by linarith [(abs_le.mp hz).1]
    set v := radialDirection z
    set ρ := ‖z‖
    have hzv : ρ • v.val = z := scale_radialDirection z
    have htc : ((-(1 - ρ) : ℝ) : ℂ) = toComplex (-(1 - ρ)) 0 := by apply Complex.ext <;> simp
    rw [htc]
    by_cases hmem : C.generatingCircle p .second v ∈ tsupport α_cut
    · have hnot1 : C.generatingCircle p .second v ∉ K₁ := (hα_supp _ hmem).1
      have harg_lt : |argumentLift (-1 / 2) v| < t / 2 := by
        by_contra hge; push Not at hge; exact hnot1 ⟨v, hge, rfl⟩
      set s₀ := argumentLift (-1 / 2) v
      have hv_eq : circleParam s₀ = v := circleParam_argumentLift (-1 / 2) v
      have hsc : s_cyl (C.generatingCircle p .second v, toComplex (-(1 - ρ)) 0) = d₂ z := by
        rw [← hv_eq]
        change s_cyl (C.cylinderMap p (1, s₀), toComplex (-(1 - ρ)) 0) = _
        have heq := hcol_eq s₀ ρ harg_lt.le hz
        rw [hv_eq, hzv] at heq; exact heq
      have hso : s_out (C.generatingCircle p .second v, toComplex (-(1 - ρ)) 0) = d₂ z := by
        rw [hsout_bdy v ρ, hzv]
      dsimp only [s]; rw [hsc, hso, ← add_smul, add_sub_cancel, one_smul]
    · dsimp only [s]
      rw [image_eq_zero_of_notMem_tsupport hmem, zero_smul, sub_zero, one_smul, zero_add,
        hsout_bdy v ρ, hzv]
  -- Simultaneous verification of `ThickeningAt s g (g₂ v)` AND `0 < ε_im * det(normalProj ∂_φ g, normalProj ∂_{y.im} s)`:
  have hs_second_all : ∀ v : unitCircle,
      ThickeningAt s g (C.generatingCircle p .second v) ∧
      0 < ε_im * fsDet2
        (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
        (fsNormalProjCLM (deriv (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 ψ)) 0)) := by
    intro v
    set x := C.generatingCircle p .second v
    set θ := argumentLift (-1 / 2) v
    have hv_eq : circleParam θ = v := circleParam_argumentLift (-1 / 2) v
    let S : (ℝ × ℝ) × ℂ → complexTwoSpace := fun q =>
      s (C.torusInclusion p (circleParam q.1.1, circleParam q.1.2), q.2)
    have htor_ld : LocalDiffeoAt (fun q : ℝ × ℝ =>
        C.torusInclusion p (circleParam q.1, circleParam q.2)) (0, θ) :=
      ((localDiffeoAt_circleParam 0).prodMap (localDiffeoAt_circleParam θ)).join (by
        change LocalDiffeoAt (C.torusInclusion p) (circleParam 0, circleParam θ)
        rw [circleParam_zero, hv_eq]
        exact (C.diffeoOn_torusInclusion hp).localDiffeoAt _ (hK_tor_sub (mem_range_self v)))
    have hsm_s : SmoothAt s (x, 0) := by
      by_cases hmem : x ∈ tsupport α_cut
      · obtain ⟨b, hb, hbx⟩ := (hα_supp x hmem).2
        have hsc_sm : SmoothAt s_cyl (x, 0) := by rw [← hbx]; exact (hcyl_th b hb).smoothAt
        have ha_sm : SmoothAt (fun q : C.ambientSurface × ℂ => α_cut q.1) (x, 0) :=
          (SmoothAt.fst _).thenComp (hα_cut.smoothAt x)
        exact (ha_sm.smul hsc_sm).add (((SmoothAt.const _ (1 : ℝ)).sub ha_sm).smul (hsout_sm v))
      · exact (hsout_sm v).congrOfEqOnNhd (hs_off_supp x hmem)
    have hs_zero_ev : (fun y : C.ambientSurface => s (y, 0)) =ᶠ[𝓝 x] g := by
      by_cases hmem : x ∈ tsupport α_cut
      · obtain ⟨b, hb, hbx⟩ := (hα_supp x hmem).2
        filter_upwards [(hbx ▸ (hcyl_th b hb).agreesOnZero)] with y hy
        dsimp only [s]; rw [hy, hsout_zero, ← add_smul, add_sub_cancel, one_smul]
      · filter_upwards [(isClosed_tsupport α_cut).isOpen_compl.eventually_mem hmem] with y hy
        dsimp only [s]
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, sub_zero, one_smul, zero_add, hsout_zero]
    have hS_sm : SmoothAt S ((0, θ), (0 : ℂ)) :=
      (htor_ld.prodMap (LocalDiffeoAt.id (0 : ℂ))).smoothAt.thenComp (by
        change SmoothAt s (C.torusInclusion p (circleParam 0, circleParam θ), (0 : ℂ))
        rw [circleParam_zero, hv_eq]; exact hsm_s)
    have hS_diff := hS_sm.contDiffAt.differentiableAt (by simp)
    have hdu_eq : fderiv ℝ S ((0, θ), 0) ((1, 0), 0) =
        deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0 := by
      have hd := hS_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ)).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
      have hev : (fun φ : ℝ => S ((φ, θ), 0)) =ᶠ[𝓝 (0 : ℝ)]
          fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v)) := by
        have hc : ContinuousAt (fun φ : ℝ => C.torusInclusion p (circleParam φ, v)) 0 := by
          have := htor_ld.smoothAt.continuousAt.comp
            (continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))
          simpa only [Function.comp_def, id_eq, hv_eq] using this
        have h0 : C.torusInclusion p (circleParam 0, v) = x := by rw [circleParam_zero]; rfl
        exact (hc.eventually (h0 ▸ hs_zero_ev)).mono fun φ hφ => by
          dsimp only [S]; rw [hv_eq]; exact hφ
      exact hd.deriv.symm.trans hev.deriv_eq
    have hdv_eq : fderiv ℝ S ((0, θ), 0) ((0, 1), 0) =
        deriv (fun u : ℝ => d₂ (circleParam u).val) θ := by
      have hd := hS_diff.hasFDerivAt.comp_hasDerivAt θ
        (((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_id θ)).prodMk (hasDerivAt_const θ (0 : ℂ)))
      have hev : (fun u : ℝ => S ((0, u), 0)) =ᶠ[𝓝 θ] fun u : ℝ => d₂ (circleParam u).val := by
        have hc : ContinuousAt (fun u : ℝ => C.generatingCircle p .second (circleParam u)) θ := by
          have := htor_ld.smoothAt.continuousAt.comp
            (continuous_const.prodMk continuous_id).continuousAt (x := θ)
          change ContinuousAt (fun u : ℝ => C.torusInclusion p (1, circleParam u)) θ
          simpa only [Function.comp_def, id_eq, circleParam_zero] using this
        have h0 : C.generatingCircle p .second (circleParam θ) = x := by rw [hv_eq]
        exact (hc.eventually (h0 ▸ hs_zero_ev)).mono fun u hu => by
          dsimp only [S]; rw [circleParam_zero]; exact hu.trans (hg_bdy (circleParam u))
      exact hd.deriv.symm.trans hev.deriv_eq
    have hdr_eq : fderiv ℝ S ((0, θ), 0) ((0, 0), 1) =
        deriv (fun ρ : ℝ => d₂ (ρ • (circleParam θ).val)) 1 := by
      have htc_d : HasDerivAt (fun ρ : ℝ => ((ρ - 1 : ℝ) : ℂ)) (1 : ℂ) 1 := by
        have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
          ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ))
        exact this.congr_deriv (by simp)
      have hS_at1 : HasFDerivAt S (fderiv ℝ S ((0, θ), 0)) (((0 : ℝ), θ), ((1 - 1 : ℝ) : ℂ)) := by
        rw [sub_self, Complex.ofReal_zero]; exact hS_diff.hasFDerivAt
      have hd := hS_at1.comp_hasDerivAt (1 : ℝ)
        ((hasDerivAt_const (1 : ℝ) ((0 : ℝ), θ)).prodMk htc_d)
      have hev : (fun ρ : ℝ => S ((0, θ), ((ρ - 1 : ℝ) : ℂ))) =ᶠ[𝓝 (1 : ℝ)]
          fun ρ : ℝ => d₂ (ρ • (circleParam θ).val) :=
        Filter.eventually_of_mem (Ioo_mem_nhds (show 1 - ε < 1 by linarith)
          (show 1 < 1 + ε by linarith)) fun ρ hρ => by
            have hρ_pos : 0 < ρ := by linarith [hρ.1]
            have hnm : ‖ρ • v.val‖ = ρ := by
              rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, unitSphere.unit, mul_one]
            have hrad : radialDirection (ρ • v.val) = v := radialDirection_fromPolar (q := (v, ρ)) hρ_pos
            have hb := hs_bdy_2 (ρ • v.val) (by rw [hnm]; exact (abs_lt.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩).le)
            rw [hnm, hrad] at hb
            dsimp only [S]; rw [circleParam_zero, hv_eq, show ρ - 1 = -(1 - ρ) by ring]
            exact hb
      have hd' := hd.deriv
      dsimp only [Function.comp_def] at hd'
      exact hd'.symm.trans hev.deriv_eq
    have hdi_eq : fderiv ℝ S ((0, θ), 0) ((0, 0), Complex.I) =
        deriv (fun ψ : ℝ => s (x, toComplex 0 ψ)) 0 := by
      have htc_d : HasDerivAt (fun ψ : ℝ => toComplex 0 ψ) Complex.I 0 := by
        have := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
        exact this.congr_deriv (by apply Complex.ext <;> simp)
      have h0_eq : toComplex 0 0 = (0 : ℂ) := by apply Complex.ext <;> simp
      have hS_at0 : HasFDerivAt S (fderiv ℝ S ((0, θ), 0)) (((0 : ℝ), θ), toComplex 0 0) := by
        rw [h0_eq]; exact hS_diff.hasFDerivAt
      have hd := hS_at0.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), θ)).prodMk htc_d)
      have hfeq : (fun ψ : ℝ => S ((0, θ), toComplex 0 ψ)) =
          fun ψ : ℝ => s (x, toComplex 0 ψ) := funext fun ψ => by
            dsimp only [S]; rw [circleParam_zero, hv_eq]; rfl
      have hd' := hd.deriv
      dsimp only [Function.comp_def] at hd'
      rw [hfeq] at hd'
      exact hd'.symm
    -- Normal projections of `∂_v` and `∂_{y.re}` vanish identically (both lie in `fsKinkTeardropPlane`):
    have h1_norm : fsNormalProjCLM (fderiv ℝ S ((0, θ), 0) ((0, 1), 0)) = 0 := by
      rw [hdv_eq]
      have hv_mem : (circleParam θ).val ∈ closedUnitDisk := by
        rw [mem_closedUnitDisk_iff, unitSphere.unit]
      have hd_d2 : DifferentiableAt ℝ (fun u : ℝ => d₂ (circleParam u).val) θ :=
        (((smoothAt_circleParam θ).thenComp (SmoothAt.sphere_inclusion _)).thenComp
          (hd2_sm _ hv_mem)).contDiffAt.differentiableAt (by simp)
      have hc := (fsNormalProjCLM.hasFDerivAt.comp_hasDerivAt θ hd_d2.hasDerivAt).deriv
      dsimp only [Function.comp_def] at hc
      have hconst : (fun u : ℝ => fsNormalProjCLM (d₂ (circleParam u).val)) = fun _ => toComplex c.re 0 :=
        funext fun u => by apply Complex.ext <;> simp [d₂, fsAffineMap, fsToTeardropPlane, Complex.real_smul]
      exact hc.symm.trans (by rw [hconst, deriv_const])
    have h2_norm : fsNormalProjCLM (fderiv ℝ S ((0, θ), 0) ((0, 0), 1)) = 0 := by
      rw [hdr_eq]
      have hv_mem : (circleParam θ).val ∈ closedUnitDisk := by
        rw [mem_closedUnitDisk_iff, unitSphere.unit]
      have hd_d2 : DifferentiableAt ℝ (fun ρ : ℝ => d₂ (ρ • (circleParam θ).val)) 1 := by
        have hs1 : SmoothAt (fun ρ : ℝ => ρ • (circleParam θ).val) (1 : ℝ) := by fun_prop
        have hs2 : SmoothAt d₂ ((1 : ℝ) • (circleParam θ).val) := by rw [one_smul]; exact hd2_sm _ hv_mem
        exact (hs1.thenComp hs2).contDiffAt.differentiableAt (by simp)
      have hc := (fsNormalProjCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hd_d2.hasDerivAt).deriv
      dsimp only [Function.comp_def] at hc
      have hconst : (fun ρ : ℝ => fsNormalProjCLM (d₂ (ρ • (circleParam θ).val))) =
          fun _ => toComplex c.re 0 :=
        funext fun ρ => by apply Complex.ext <;> simp [d₂, fsAffineMap, fsToTeardropPlane, Complex.real_smul]
      exact hc.symm.trans (by rw [hconst, deriv_const])
    -- Positivity of `ε_im * fsDet2 (normalProj ∂_φ g, normalProj ∂_{y.im} s)`:
    have hdet_pos : 0 < ε_im * fsDet2
        (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
        (fsNormalProjCLM (deriv (fun ψ : ℝ => s (x, toComplex 0 ψ)) 0)) := by
      have hsout_di : HasDerivAt (fun ψ : ℝ => s_out (x, toComplex 0 ψ))
          ((0 : ℂ), toComplex 0 (ε_im * α)) 0 := by
        have hfeq : (fun ψ : ℝ => s_out (x, toComplex 0 ψ)) =
            fun ψ : ℝ => g x + ((0 : ℂ), toComplex 0 (ε_im * α * ψ)) := funext fun ψ => by
              dsimp only [s_out]; simp
        rw [hfeq]
        have h2 : HasDerivAt (fun ψ : ℝ => toComplex 0 (ε_im * α * ψ))
            (toComplex 0 (ε_im * α)) 0 := by
          have hm : HasDerivAt (fun ψ : ℝ => ε_im * α * ψ) (ε_im * α) 0 := by
            simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (ε_im * α)
          have := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hm)
          exact this.congr_deriv (by apply Complex.ext <;> simp)
        exact ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk h2).const_add (g x)
      have hdet_out : 0 < ε_im * fsDet2
          (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
          (fsNormalProjCLM ((0 : ℂ), toComplex 0 (ε_im * α))) := by
        have hval : ε_im * fsDet2
            (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
            (fsNormalProjCLM ((0 : ℂ), toComplex 0 (ε_im * α))) =
            (ε_im * ε_im) * α * (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0).1.re := by
          unfold fsDet2; simp; ring
        have hsq1 : ε_im * ε_im = 1 := by rcases hεim_sign with h | h <;> rw [h] <;> norm_num
        rw [hval, hsq1, one_mul]
        exact mul_pos hα (hg_u_pos v)
      by_cases hmem : x ∈ tsupport α_cut
      · have hnot1 : x ∉ K₁ := (hα_supp x hmem).1
        have hθ_lt : |θ| < t / 2 := by
          by_contra hge; push Not at hge; exact hnot1 ⟨v, hge, rfl⟩
        have hθ_r : |θ| < r_res := by linarith
        have hsc_diff := (hScyl_ld θ hθ_r).smoothAt.contDiffAt.differentiableAt (by simp)
        have hsc_di : HasDerivAt (fun ψ : ℝ => s_cyl (x, toComplex 0 ψ))
            (fderiv ℝ S_cyl ((0, θ), 0) ((0, 0), Complex.I)) 0 := by
          have htc_d : HasDerivAt (fun ψ : ℝ => toComplex 0 ψ) Complex.I 0 := by
            have := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
            exact this.congr_deriv (by apply Complex.ext <;> simp)
          have h0_eq : toComplex 0 0 = (0 : ℂ) := by apply Complex.ext <;> simp
          have hsc_at0 : HasFDerivAt S_cyl (fderiv ℝ S_cyl ((0, θ), 0))
              (((0 : ℝ), θ), toComplex 0 0) := by
            rw [h0_eq]; exact hsc_diff.hasFDerivAt
          have hd := hsc_at0.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), θ)).prodMk htc_d)
          refine hd.congr_of_eventuallyEq (Eventually.of_forall fun ψ => ?_)
          dsimp only [Function.comp_def, S_cyl]; rw [circleParam_zero, show C.cylinderMap p (1, θ) = x by
            change C.torusInclusion p (1, circleParam θ) = _; rw [hv_eq]; rfl]
        have hsc_du : fderiv ℝ S_cyl ((0, θ), 0) ((1, 0), 0) =
            deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0 := by
          have hd := hsc_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ)).prodMk
              (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
          have hev : (fun φ : ℝ => S_cyl ((φ, θ), 0)) =ᶠ[𝓝 (0 : ℝ)]
              fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v)) :=
            Eventually.of_forall fun φ => by
              dsimp only [S_cyl]
              rw [(hcyl_th (circleParam φ, θ) hθ_r).apply_zero]
              change g (C.torusInclusion p (circleParam φ, circleParam θ)) = _
              rw [hv_eq]
          exact hd.deriv.symm.trans hev.deriv_eq
        have hsum_d : HasDerivAt (fun ψ : ℝ => s (x, toComplex 0 ψ))
            (α_cut x • fderiv ℝ S_cyl ((0, θ), 0) ((0, 0), Complex.I) +
              (1 - α_cut x) • ((0 : ℂ), toComplex 0 (ε_im * α))) 0 :=
          (hsc_di.const_smul (α_cut x)).add (hsout_di.const_smul (1 - α_cut x))
        rw [hsum_d.deriv, map_add, map_smul, map_smul, fsDet2_add_right, fsDet2_smul_right,
          fsDet2_smul_right, mul_add]
        have hcyl_p : 0 < ε_im * fsDet2
            (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
            (fsNormalProjCLM (fderiv ℝ S_cyl ((0, θ), 0) ((0, 0), Complex.I))) := by
          rw [← hsc_du]; exact hdetCyl_pos θ hθ_lt.le
        have hvals := hα_cut.values x
        have h1 : ε_im * (α_cut x * fsDet2
            (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
            (fsNormalProjCLM (fderiv ℝ S_cyl ((0, θ), 0) ((0, 0), Complex.I)))) =
            α_cut x * (ε_im * fsDet2
              (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
              (fsNormalProjCLM (fderiv ℝ S_cyl ((0, θ), 0) ((0, 0), Complex.I)))) := by ring
        have h2 : ε_im * ((1 - α_cut x) * fsDet2
            (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
            (fsNormalProjCLM ((0 : ℂ), toComplex 0 (ε_im * α)))) =
            (1 - α_cut x) * (ε_im * fsDet2
              (fsNormalProjCLM (deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0))
              (fsNormalProjCLM ((0 : ℂ), toComplex 0 (ε_im * α)))) := by ring
        rw [h1, h2]
        by_cases ha0 : α_cut x = 0
        · rw [ha0]; linarith
        · nlinarith [lt_of_le_of_ne hvals.1 (Ne.symm ha0), hvals.2]
      · have hfeq : (fun ψ : ℝ => s (x, toComplex 0 ψ)) = fun ψ : ℝ => s_out (x, toComplex 0 ψ) :=
          funext fun ψ => by
            dsimp only [s]
            rw [image_eq_zero_of_notMem_tsupport hmem, zero_smul, sub_zero, one_smul, zero_add]
        rw [hfeq, hsout_di.deriv]
        exact hdet_out
    have hdet_nm_ne : fsDet2
        (fsNormalProjCLM (fderiv ℝ S ((0, θ), 0) ((1, 0), 0)))
        (fsNormalProjCLM (fderiv ℝ S ((0, θ), 0) ((0, 0), Complex.I))) ≠ 0 := by
      rw [hdu_eq, hdi_eq]
      intro h0; rw [h0, mul_zero] at hdet_pos; exact lt_irrefl 0 hdet_pos
    have hS_ld : LocalDiffeoAt S ((0, θ), 0) :=
      fs_block_localDiffeoAt hS_sm h1_norm h2_norm (by rw [hdv_eq, hdr_eq]; exact hd2_polar_det θ)
        hdet_nm_ne
    obtain ⟨t_inv, ht_inv⟩ := htor_ld.inverseGerms
    have ht0 : C.torusInclusion p (circleParam 0, circleParam θ) = x := by
      rw [circleParam_zero, hv_eq]; rfl
    have hs_ld : LocalDiffeoAt s (x, 0) := by
      have h1 : LocalDiffeoAt (S ∘ Prod.map t_inv id)
          (C.torusInclusion p (circleParam 0, circleParam θ), (0 : ℂ)) :=
        (ht_inv.flip.localDiffeoAt.prodMap (LocalDiffeoAt.id (0 : ℂ))).join (by
          change LocalDiffeoAt S (t_inv (C.torusInclusion p (circleParam 0, circleParam θ)), (0 : ℂ))
          have heq : (t_inv (C.torusInclusion p (circleParam 0, circleParam θ)), (0 : ℂ)) =
              ((0, θ), 0) := Prod.ext ht_inv.leftInverse_apply rfl
          rw [heq]; exact hS_ld)
      rw [ht0] at h1
      exact h1.congrNear (by
        filter_upwards [(continuous_fst.continuousAt (x := (x, (0 : ℂ)))).eventually
          (ht0 ▸ ht_inv.rightInverseNear)] with q hq
        exact congrArg (fun y => s (y, q.2)) hq.symm)
    exact ⟨⟨hs_ld, hs_zero_ev⟩, hdet_pos⟩
  refine ⟨s, fun u => ?_, fun v => (hs_second_all v).1, ?_, ?_, ?_⟩
  · have hmem : C.generatingCircle p .first u ∈ K₀ := Or.inl (mem_range_self u)
    have h0 := hcyl_th (u, 0) (by simpa [openStrip] using ht0.trans htr)
    rw [C.cylinderMap_zero] at h0
    exact h0.congrNear (hs_on_K0 _ hmem)
  · refine Eventually.of_forall fun z => ?_
    have h1 := eventually_nhdsSet_iff_forall.mp hα_one
      (C.generatingCircle p .first (radialDirection z)) (Or.inl (mem_range_self _))
    dsimp only [s]
    rw [h1.self_of_nhds, one_smul, sub_self, zero_smul, add_zero, hcyl_d1 z]
  · have hop : IsOpen {z : ℂ | |‖z‖ - 1| < ε} :=
      isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const
    refine Filter.eventually_of_mem (hop.mem_nhdsSet.mpr fun z hz => ?_) fun z hz =>
      hs_bdy_2 z hz.le
    show |‖z‖ - 1| < ε
    rw [mem_unitCircleSet.mp hz, sub_self, abs_zero]; exact hε0
  · intro M hM
    let m_im : ℝ := if M = 1 then 1 else -1
    have hm_sign : m_im = 1 ∨ m_im = -1 := by dsimp only [m_im]; split_ifs <;> simp
    have hM_I : M Complex.I = toComplex 0 m_im := by
      rcases hM with rfl | rfl
      · simp [m_im]; apply Complex.ext <;> simp
      · have hne : Complex.conjCLE.toContinuousLinearMap ≠ (1 : ℂ →L[ℝ] ℂ) := fun h => by
          have := congrArg (fun L : ℂ →L[ℝ] ℂ => (L Complex.I).im) h; norm_num at this
        simp only [m_im, ite_eq_right hne]
        apply Complex.ext <;> simp
    let sgn : ℝ := ε_im * m_im
    have hsgn : sgn = 1 ∨ sgn = -1 := by
      rcases hεim_sign with h1 | h1 <;> rcases hm_sign with h2 | h2 <;> simp [sgn, h1, h2]
    let w₂ := fsTeardropFlatThick α sgn d₂
    refine ⟨w₂, fun z hz => (fsTeardropFlatThick_spec hα hsgn hd_dif hz).1, ?_⟩
    have hM_iso : M.IsInvertible := by
      rcases hM with rfl | rfl
      · exact iso_one ℂ
      · exact make_iso Complex.conjCLE.bijective
    let j_s := changeNormalFrame s (fun _ => M) ∘ C.outletChart p .second 1
    have hj_th : ∀ v : unitCircle, ThickeningAt j_s d₂ v.val := fun v => by
      have hth_M : ThickeningAt (changeNormalFrame s (fun _ => M)) g (C.generatingCircle p .second v) :=
        (hs_second_all v).1.tilt (SmoothAt.const _ M) hM_iso
      have hld_o := (C.outletChart_diffeoOn (a := (1 : unitCircle → unitCircle)) .second hp
        (fun _ => SmoothAt.const _ (1 : unitCircle))).localDiffeoAt
        (circleInPlane v) (circleInPlane_attachingCircle v)
      have hbase_o : C.outletChart p .second 1 (circleInPlane v) =
          (C.generatingCircle p .second v, 0) := C.outletChart_on_circle .second p 1 v
      have hth_at : LocalDiffeoAt (changeNormalFrame s (fun _ => M))
          (C.outletChart p .second 1 (circleInPlane v)) := by
        rw [hbase_o]; exact hth_M.localDiffeoAt
      refine ⟨hld_o.join hth_at, ?_⟩
      have hop : IsOpen {z : ℂ | |‖z‖ - 1| < ε} :=
        isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const
      refine Filter.eventually_of_mem (hop.mem_nhds (by
        show |‖v.val‖ - 1| < ε; rw [unitSphere.unit, sub_self, abs_zero]; exact hε0)) fun z hz => ?_
      change changeNormalFrame s (fun _ => M) (C.outletChart p .second 1 (z, 0)) = d₂ z
      rw [C.outletChart_base .second p 1 z]
      change s (C.generatingCircle p .second (radialDirection z), M ↑(-(1 - ‖z‖))) = d₂ z
      have hM_real : M ↑(-(1 - ‖z‖)) = ↑(-(1 - ‖z‖)) := by
        rcases hM with rfl | rfl <;> simp
      rw [hM_real]
      exact hs_bdy_2 z hz.le
    have hft_cont : Continuous (fun v : unitCircle => frameTransition j_s w₂ v.val) :=
      continuous_iff_continuousAt.mpr fun v =>
        (SmoothAt.sphere_inclusion v).thenComp
          ((hj_th v).frameTransition_smoothAt
            (fsTeardropFlatThick_spec hα hsgn hd_dif
              (by rw [mem_closedUnitDisk_iff, unitSphere.unit])).1) |>.continuousAt
    have hcol1 : ∀ v : unitCircle,
        verticalDifferential j_s v.val 1 =
          deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0 := fun v => by
      have hsm_j := (hj_th v).smoothAt
      have hdiff_j := hsm_j.contDiffAt.differentiableAt (by simp)
      have h1 : HasDerivAt (fun φ : ℝ => j_s (v.val, (φ : ℂ)))
          (verticalDifferential j_s v.val 1) 0 := by
        rw [verticalDifferential_eq hsm_j, differential_eq_fderiv]
        have htc : HasDerivAt (fun φ : ℝ => (φ : ℂ)) (1 : ℂ) 0 :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
        exact hdiff_j.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) v.val).prodMk htc)
      have hev : (fun φ : ℝ => j_s (v.val, (φ : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
          fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v)) := by
        have hc : ContinuousAt (fun φ : ℝ => C.torusInclusion p (circleParam φ, v)) 0 :=
          (((localDiffeoAt_circleParam 0).smoothAt.mk (SmoothAt.const 0 v)).thenComp (by
            change SmoothAt (C.torusInclusion p) (circleParam 0, v)
            rw [circleParam_zero]
            exact ((C.diffeoOn_torusInclusion hp).localDiffeoAt _
              (hK_tor_sub (mem_range_self v))).smoothAt)).continuousAt
        have h0 : C.torusInclusion p (circleParam 0, v) = C.generatingCircle p .second v := by
          rw [circleParam_zero]; rfl
        exact (hc.eventually (h0 ▸ (hs_second_all v).1.agreesOnZero)).mono fun φ hφ => by
          have hp1 : planeRotation (1 : unitCircle) (φ : ℂ) = (φ : ℂ) := by
            simp [planeRotation]
          dsimp only [j_s, comp_apply, changeNormalFrame, HandleSites.outletChart,
            TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance,
            rotateNormal]
          rw [Pi.one_apply, hp1, radialDirection_at, unitSphere.unit, sub_self, neg_zero,
            Complex.ofReal_re, Complex.ofReal_im,
            show toComplex 0 0 = (0 : ℂ) from by apply Complex.ext <;> simp,
            Prod.map_apply, id_eq, Prod.swap_prod_mk, map_zero]
          exact hφ
      exact h1.deriv.symm.trans hev.deriv_eq
    have hcol2 : ∀ v : unitCircle,
        verticalDifferential j_s v.val Complex.I =
          m_im • deriv (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 ψ)) 0 := fun v => by
      have hsm_j := (hj_th v).smoothAt
      have hdiff_j := hsm_j.contDiffAt.differentiableAt (by simp)
      have h1 : HasDerivAt (fun ψ : ℝ => j_s (v.val, toComplex 0 ψ))
          (verticalDifferential j_s v.val Complex.I) 0 := by
        rw [verticalDifferential_eq hsm_j, differential_eq_fderiv]
        have htc : HasDerivAt (fun ψ : ℝ => toComplex 0 ψ) Complex.I 0 := by
          have := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
          exact this.congr_deriv (by apply Complex.ext <;> simp)
        have hpair : HasDerivAt (fun ψ : ℝ => (v.val, toComplex 0 ψ)) ((0 : ℂ), Complex.I) 0 :=
          (hasDerivAt_const (0 : ℝ) v.val).prodMk htc
        have h0_eq : (v.val, toComplex 0 0) = (v.val, (0 : ℂ)) :=
          Prod.ext rfl (by apply Complex.ext <;> simp)
        exact (h0_eq.symm ▸ hdiff_j.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hpair
      have hfeq : (fun ψ : ℝ => j_s (v.val, toComplex 0 ψ)) =
          fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 (m_im * ψ)) :=
        funext fun ψ => by
          have hp1 : planeRotation (1 : unitCircle) (toComplex 0 ψ) = toComplex 0 ψ := by
            simp [planeRotation]
          dsimp only [j_s, comp_apply, changeNormalFrame, HandleSites.outletChart,
            TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance,
            rotateNormal]
          rw [Pi.one_apply, hp1, radialDirection_at, unitSphere.unit, sub_self, neg_zero,
            toComplex_re, toComplex_im, circleParam_zero]
          have hM_arg : M (toComplex 0 ψ) = toComplex 0 (m_im * ψ) := by
            rw [show toComplex 0 ψ = ψ • Complex.I by apply Complex.ext <;> simp [Complex.real_smul],
              map_smul, hM_I]
            apply Complex.ext <;> (simp [Complex.real_smul]; try ring)
          rw [Prod.map_apply, id_eq, Prod.swap_prod_mk, hM_arg]; rfl
      have hsm_sv : SmoothAt (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 ψ)) 0 := by
        have h0_eq : toComplex 0 0 = (0 : ℂ) := by apply Complex.ext <;> simp
        have htc_s : SmoothAt (fun ψ : ℝ => toComplex 0 ψ) 0 := by fun_prop
        exact ((SmoothAt.const 0 (C.generatingCircle p .second v)).mk htc_s).thenComp
          (by rw [h0_eq]; exact (hs_second_all v).1.smoothAt)
      have hlin_d : HasDerivAt (fun ψ : ℝ => m_im * ψ) m_im 0 := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul m_im
      have hsv_at0 : HasDerivAt (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 ψ))
          (deriv (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 ψ)) 0)
          (m_im * (0 : ℝ)) := by
        rw [mul_zero]; exact (hsm_sv.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have h2 := hsv_at0.scomp (0 : ℝ) hlin_d
      have h2' : HasDerivAt (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 (m_im * ψ)))
          (m_im • deriv (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 ψ)) 0) 0 := by
        simpa only [Function.comp_def, mul_zero] using h2
      rw [hfeq] at h1
      exact h1.unique h2'
    refine fs_nullhomotopic_pos_col1_det hft_cont (fun v => ?_) (fun v => ?_)
    · rw [frameTransition_eq, (fsTeardropFlatThick_spec hα hsgn hd_dif
        (by rw [mem_closedUnitDisk_iff, unitSphere.unit])).2, hcol1 v]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        toComplex_re, zero_mul, sub_zero]
      exact mul_pos (inv_pos.mpr hα) (hg_u_pos v)
    · rw [frameTransition_eq, frameTransition_eq,
        (fsTeardropFlatThick_spec hα hsgn hd_dif
          (by rw [mem_closedUnitDisk_iff, unitSphere.unit])).2,
        (fsTeardropFlatThick_spec hα hsgn hd_dif
          (by rw [mem_closedUnitDisk_iff, unitSphere.unit])).2,
        hcol1 v, hcol2 v]
      set u := deriv (fun φ : ℝ => g (C.torusInclusion p (circleParam φ, v))) 0
      set w := deriv (fun ψ : ℝ => s (C.generatingCircle p .second v, toComplex 0 ψ)) 0
      have hcalc :
          (α⁻¹ • toComplex u.1.re (sgn * u.2.im)).re *
            (α⁻¹ • toComplex (m_im • w).1.re (sgn * (m_im • w).2.im)).im -
          (α⁻¹ • toComplex u.1.re (sgn * u.2.im)).im *
            (α⁻¹ • toComplex (m_im • w).1.re (sgn * (m_im • w).2.im)).re =
          (α⁻¹) ^ 2 * (m_im * m_im) * (ε_im * fsDet2 (fsNormalProjCLM u) (fsNormalProjCLM w)) := by
        unfold fsDet2
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero,
          add_zero, fsNormalProjCLM_re, fsNormalProjCLM_im, sgn]
        ring
      have hm2 : m_im * m_im = 1 := by rcases hm_sign with h | h <;> rw [h] <;> norm_num
      rw [hcalc, hm2, mul_one]
      exact mul_pos (sq_pos_of_pos (inv_pos.mpr hα)) (hs_second_all v).2

end WedgeThickening

/-! ## Section 4 — Multi-Kink `TowerStage .partiallyCapped` With Framed Outlet Disks -/

section MultiKinkStageWithOutlets

/-- Exact handle site placement `⟨c_i, (3/4) r⟩` aligning `± I / 3` with `multiKinkDP k i ±`. -/
def fsMultiKinkSite (k : ℕ) (i : Fin k) : ScaledDisk :=
  ⟨OAIBridge.multiKinkCenter k i, (3 / 4) * OAIBridge.multiKinkRadius k,
    mul_pos (by norm_num) (OAIBridge.multiKinkRadius_pos k)⟩

lemma fsMultiKinkSite_injective (k : ℕ) : Injective (fsMultiKinkSite k) := fun i j h => by
  by_contra hne
  have hc : OAIBridge.multiKinkCenter k i = OAIBridge.multiKinkCenter k j :=
    congrArg ScaledDisk.center h
  have hd := OAIBridge.multiKinkCenter_dist_ge hne
  rw [hc, sub_self, norm_zero] at hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  linarith [show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity]

lemma fsMultiKinkSite_doubleDisk_sub (k : ℕ) (i : Fin k) :
    (fsMultiKinkSite k i).doubleDisk ⊆
      closedBall (OAIBridge.multiKinkCenter k i) (2 * OAIBridge.multiKinkRadius k) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_closedBall, dist_eq_norm, ScaledDisk.parametrize]
  change ‖OAIBridge.multiKinkCenter k i + ((3 / 4) * OAIBridge.multiKinkRadius k) • u -
    OAIBridge.multiKinkCenter k i‖ ≤ 2 * OAIBridge.multiKinkRadius k
  rw [add_sub_cancel_left]
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (OAIBridge.multiKinkRadius_pos k).le)]
  have hu2 : ‖u‖ ≤ 2 := closedDisk_mem.mp hu
  nlinarith [OAIBridge.multiKinkRadius_pos k]

/-- Exact `HandleSites` for `k` kinks, with zero ambient isotopy needed! -/
def fsMultiKinkHandleSites (k : ℕ) : HandleSites where
  sites := range (fsMultiKinkSite k)
  finite := finite_range _
  disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact (OAIBridge.multiKink_disks_disjoint hij).mono
      (fsMultiKinkSite_doubleDisk_sub k i) (fsMultiKinkSite_doubleDisk_sub k j)
  contained := by
    rintro _ ⟨i, rfl⟩ z hz
    have h1 := fsMultiKinkSite_doubleDisk_sub k i hz
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - OAIBridge.multiKinkCenter k i) + OAIBridge.multiKinkCenter k i‖ := by ring_nf
      _ ≤ ‖z - OAIBridge.multiKinkCenter k i‖ + ‖OAIBridge.multiKinkCenter k i‖ := norm_add_le _ _
      _ < 1 := by linarith [OAIBridge.multiKinkCenter_norm_le k i, OAIBridge.multiKinkRadius_le_eighth k]

lemma fsMultiKinkSite_parametrize_core {k : ℕ} (σ : Fin k → Bool) (i : Fin k) {u : ℂ}
    (hu : ‖u‖ ≤ 4 / 3) :
    OAIBridge.multiKinkCore σ ((fsMultiKinkSite k i).parametrize u) =
      fsAffineMap (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k / 4)
        (OAIBridge.kinkCoreRaw (σ i) (3 * u)) := by
  set c := OAIBridge.multiKinkCenter k i
  set r := OAIBridge.multiKinkRadius k
  have hr : 0 < r := OAIBridge.multiKinkRadius_pos k
  have hmem : (fsMultiKinkSite k i).parametrize u ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, ScaledDisk.parametrize]
    change ‖c + ((3 / 4) * r) • u - c‖ ≤ r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  rw [OAIBridge.multiKinkCore_on_disk σ hmem]
  have hsc : (4 : ℝ) • (r⁻¹ • ((fsMultiKinkSite k i).parametrize u - c)) = 3 * u := by
    change (4 : ℝ) • (r⁻¹ • (c + ((3 / 4) * r) • u - c)) = 3 * u
    rw [add_sub_cancel_left, smul_smul, smul_smul, Complex.real_smul]
    have hcoeff : (4 : ℝ) * r⁻¹ * ((3 / 4) * r) = 3 := by field_simp [hr.ne']
    rw [hcoeff]; push_cast; rfl
  unfold OAIBridge.kinkCore fsAffineMap
  dsimp only
  rw [hsc, smul_smul, smul_smul]
  have hq : r * (1 / 4 : ℝ) = r / 4 := by ring
  rw [hq]

set_option maxHeartbeats 0 in
/-- **Main Gap-1 Core Theorem (`fs_exists_multiKink_towerStage_with_outletDisks`)**:
For ANY `k : ℕ`, sign assignment `σ : Fin k → Bool`, and open `U ⊆ ℂ × ℂ` containing
`multiKinkCore σ '' ball 0 1`, produces an OAI `stage : TowerStage .partiallyCapped` with:
- exact untwisted attaching boundary germ `id`,
- `stage.interiorSupport ⊆ U`,
- `stage.surface.sites.sites.ncard = k`,
- **simultaneous pairwise-disjoint embedded framed `.second` outlet disks**
  `D_o : stage.surface.sites.sites → ambientSelfMap` matching
  `stage.surface.outgoingBoundary (p, .second)` verbatim (with `outletRotation = 1`),
  whose open interiors are disjoint from `stage.support`, AND whose closed images lie inside
  `ball 0 (1/2) ×ˢ ball 0 (1/2)`! -/
theorem fs_exists_multiKink_towerStage_with_outletDisks {k : ℕ} (σ : Fin k → Bool)
    {U : Set complexTwoSpace} (hU_open : IsOpen U)
    (hU_sub : MapsTo (OAIBridge.multiKinkCore σ) (ball 0 1) U) :
    ∃ (stage : TowerStage .partiallyCapped)
      (D_o : stage.surface.sites.sites → ambientSelfMap),
      SameBoundaryGerm stage.surface.attachingBoundary.chart id ∧
      stage.interiorSupport ⊆ U ∧
      stage.surface.sites.sites.ncard = k ∧
      (∀ p : stage.surface.sites.sites,
        DiffeoOn (D_o p) (zeroSlice closedUnitDisk) ∧
        SameBoundaryGerm (D_o p) (stage.surface.outgoingBoundary (p, .second)).chart ∧
        Disjoint (D_o p '' zeroSlice (ball 0 1)) stage.support ∧
        D_o p '' zeroSlice closedUnitDisk ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) (1 / 2)) ∧
      Pairwise (fun p q : stage.surface.sites.sites =>
        Disjoint (D_o p '' zeroSlice closedUnitDisk) (D_o q '' zeroSlice closedUnitDisk)) := by
  classical
  set r := OAIBridge.multiKinkRadius k
  have hr : 0 < r := OAIBridge.multiKinkRadius_pos k
  have hr8 : r ≤ 1 / 8 := OAIBridge.multiKinkRadius_le_eighth k
  have hα : 0 < r / 4 := by positivity
  -- Step 1: Tall flat southern-capped immersion `F : modelSphere → ℂ × ℂ` (as in `exists_multiKink_towerStage`):
  obtain ⟨J, hJ_emb, hJ_eq, hJ_tall⟩ := OAIBridge.exists_tall_flat_sphere
  let F : modelSphere → complexTwoSpace := fun x =>
    if x ∈ openHemisphere then OAIBridge.multiKinkCore σ (splitSphere.projection x) else J x
  let E : Set modelSphere := (splitSphere.stereographic '' closedBall (0 : ℂ) (1 / 2))ᶜ
  have hE_open : IsOpen E :=
    ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      (splitSphere.diffeoOn_stereographic.cont.mono (subset_univ _))).isClosed.isOpen_compl
  have hcomp_sub_E : complementaryDisk ⊆ E := fun x hx ⟨z, hz, he⟩ =>
    hx (he ▸ mem_image_of_mem _ (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz])))
  have hF_eq_J_on_E : EqOn F J E := fun x hx => by
    dsimp only [F]; split_ifs with hoh
    · obtain ⟨z, hz, rfl⟩ := hoh
      rw [splitSphere.projection_stereographic]
      have hz_ge : 1 / 2 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        exact hx (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hlt.le))
      rw [OAIBridge.multiKinkCore_eq_plane_of_half σ hz_ge]
      exact (hJ_eq.self_of_nhdsSet (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz).le)).symm
    · rfl
  have hF_stereo : ∀ z ∈ ball (0 : ℂ) 1,
      F (splitSphere.stereographic z) = OAIBridge.multiKinkCore σ z := fun z hz => by
    dsimp only [F]
    rw [ite_eq_left (show splitSphere.stereographic z ∈ openHemisphere from mem_image_of_mem _ hz),
      splitSphere.projection_stereographic]
  have hno_cross : ∀ u ∈ complementaryDisk, ∀ v ∈ openHemisphere, F u ≠ F v := by
    intro u hu v hv heq
    obtain ⟨z, hz, rfl⟩ := hv
    have hFu : F u = J u := by dsimp only [F]; rw [ite_eq_right hu]
    rw [hFu, hF_stereo z hz] at heq
    by_cases hd : ∃ i : Fin k, z ∈ closedBall (OAIBridge.multiKinkCenter k i) r
    · obtain ⟨i, hi⟩ := hd
      obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
      have h1 : ‖(J u).1‖ ≤ 1 / 2 := by
        rw [heq]; exact (mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i hfst)).le
      have h2 := hJ_tall u hu h1
      rw [heq] at h2; linarith
    · push Not at hd
      have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
        unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hd)]
      rw [hpl] at heq
      have hJz := hJ_eq.self_of_nhdsSet (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz).le)
      exact hu ((hJ_emb.injOn trivial trivial (heq.trans hJz.symm)) ▸ mem_image_of_mem _ hz)
  have hImm : ImmersionWithDoublePoints F := by
    refine ⟨fun x => ?_, fun x y hne hxy => ?_⟩
    · by_cases hoh : x ∈ openHemisphere
      · obtain ⟨z, hz, rfl⟩ := hoh
        have hev : F =ᶠ[𝓝 (splitSphere.stereographic z)]
            (OAIBridge.multiKinkCore σ ∘ splitSphere.projection) :=
          Filter.eventually_of_mem (isOpen_hemisphere.mem_nhds (mem_image_of_mem _ hz)) fun w hw => by
            dsimp only [F]; rw [ite_eq_left hw]; rfl
        exact ((splitSphere.inverseGerms_stereographic z).flip.localDiffeoAt.toImmersionAt.join
          (by rw [splitSphere.projection_stereographic]
              exact (OAIBridge.multiKinkFramed_thickeningAt σ z).immersionAt)).congrNear hev
      · exact (hJ_emb.immersionAt x trivial).congrNear
          (Filter.eventually_of_mem (hE_open.mem_nhds (hcomp_sub_E hoh)) hF_eq_J_on_E)
    · have hx_oh : x ∈ openHemisphere := by
        by_contra hxc
        by_cases hyo : y ∈ openHemisphere
        · exact hno_cross x hxc y hyo hxy
        · have h1 : F x = J x := by dsimp only [F]; rw [ite_eq_right hxc]
          have h2 : F y = J y := by dsimp only [F]; rw [ite_eq_right hyo]
          exact hne (hJ_emb.injOn trivial trivial (h1.symm.trans (hxy.trans h2)))
      have hy_oh : y ∈ openHemisphere := by
        by_contra hyc; exact hno_cross y hyc x hx_oh hxy.symm
      obtain ⟨z₁, hz₁, rfl⟩ := hx_oh
      obtain ⟨z₂, hz₂, rfl⟩ := hy_oh
      have hz_ne : z₁ ≠ z₂ := fun h => hne (by rw [h])
      have hce : OAIBridge.multiKinkCore σ z₁ = OAIBridge.multiKinkCore σ z₂ := by
        rwa [hF_stereo z₁ hz₁, hF_stereo z₂ hz₂] at hxy
      rw [OAIBridge.multiKinkCore_eq_iff σ hz_ne] at hce
      obtain ⟨i, hpair⟩ := hce
      refine ⟨mem_image_of_mem _ hz₁, ?_, ?_⟩
      · have hev1 : F =ᶠ[𝓝 (splitSphere.stereographic z₁)]
            (OAIBridge.multiKinkCore σ ∘ splitSphere.projection) :=
          Filter.eventually_of_mem (isOpen_hemisphere.mem_nhds (mem_image_of_mem _ hz₁)) fun w hw => by
            dsimp only [F]; rw [ite_eq_left hw]; rfl
        have hev2 : F =ᶠ[𝓝 (splitSphere.stereographic z₂)]
            (OAIBridge.multiKinkCore σ ∘ splitSphere.projection) :=
          Filter.eventually_of_mem (isOpen_hemisphere.mem_nhds (mem_image_of_mem _ hz₂)) fun w hw => by
            dsimp only [F]; rw [ite_eq_left hw]; rfl
        have htr : TransverseAt (OAIBridge.multiKinkCore σ) (OAIBridge.multiKinkCore σ)
            (splitSphere.projection (splitSphere.stereographic z₁))
            (splitSphere.projection (splitSphere.stereographic z₂)) := by
          rw [splitSphere.projection_stereographic, splitSphere.projection_stereographic]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact OAIBridge.multiKinkCore_transverseAt σ i
          · exact (OAIBridge.multiKinkCore_transverseAt σ i).swap
        have hp1 := (splitSphere.inverseGerms_stereographic z₁).flip.localDiffeoAt
        have hp2 := (splitSphere.inverseGerms_stereographic z₂).flip.localDiffeoAt
        exact ((htr.front hp1.smoothAt hp1.surjectiveDifferential).swap.front
          hp2.smoothAt hp2.surjectiveDifferential).swap.congrNear hev1 hev2
      · intro w hwx
        by_cases hwo : w ∈ openHemisphere
        · obtain ⟨z₃, hz₃, rfl⟩ := hwo
          by_cases h13 : z₃ = z₁
          · left; rw [h13]
          · right
            have h31 : OAIBridge.multiKinkCore σ z₃ = OAIBridge.multiKinkCore σ z₁ := by
              rwa [hF_stereo z₃ hz₃, hF_stereo z₁ hz₁] at hwx
            rw [OAIBridge.multiKinkCore_eq_iff σ h13] at h31
            obtain ⟨j, hp3⟩ := h31
            have hji : j = i := by
              by_contra hne'
              have mj : z₁ ∈ closedBall (OAIBridge.multiKinkCenter k j) r := by
                rcases hp3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                  exact ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j _)
              have mi : z₁ ∈ closedBall (OAIBridge.multiKinkCenter k i) r := by
                rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  exact ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i _)
              exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne') mj mi
            subst hji
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp3 with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact (OAIBridge.multiKinkDP_ne j h).elim
            · rfl
            · rfl
            · exact (OAIBridge.multiKinkDP_ne j h.symm).elim
        · exact (hno_cross w hwo _ (mem_image_of_mem _ hz₁) hwx).elim
  -- Step 2: Teardrop-aligned `SlitCompactification` `(l, r_slit)` & zero-isotopy `HandleSites` `C`:
  obtain ⟨l, r_slit, hr_inc, hr_0, hr_1, hpos_germ, hneg_germ, hseg, hseg_box⟩ :=
    fs_exists_teardropSlit
  let C : HandleSites := fsMultiKinkHandleSites k
  have hC_ncard : C.sites.ncard = k := by
    change (range (fsMultiKinkSite k)).ncard = k
    rw [Set.ncard_range_of_injective (fsMultiKinkSite_injective k), Nat.card_fin]
  have hdp_pos : ∀ i : Fin k,
      (fsMultiKinkSite k i).parametrize (l.positiveSide 0) = OAIBridge.multiKinkDP k i true := fun i => by
    rw [hpos_germ.self_of_nhds]
    have h0 : fsMobiusPos 0 = ((1 / 3 : ℝ) : ℂ) * Complex.I := by
      have h3 : 3 * fsMobiusPos 0 = Complex.I := by simpa using three_mul_fsMobiusPos 0
      push_cast; linear_combination (1 / 3 : ℂ) * h3
    rw [ScaledDisk.parametrize, h0]
    unfold fsMultiKinkSite OAIBridge.multiKinkDP
    simp only [↓reduceIte, one_smul, Complex.real_smul]
    push_cast; ring
  have hdp_neg : ∀ i : Fin k,
      (fsMultiKinkSite k i).parametrize (l.negativeSide 0) = OAIBridge.multiKinkDP k i false := fun i => by
    rw [hneg_germ.self_of_nhds]
    have h0 : fsMobiusNeg 0 = -(((1 / 3 : ℝ) : ℂ) * Complex.I) := by
      have h3 : 3 * fsMobiusNeg 0 = -Complex.I := by simpa using three_mul_fsMobiusNeg 0
      push_cast; linear_combination (1 / 3 : ℂ) * h3
    rw [ScaledDisk.parametrize, h0]
    unfold fsMultiKinkSite OAIBridge.multiKinkDP
    simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, Complex.real_smul]
    push_cast; ring
  -- Cleanly avoid `Fin 0` default by defining `κ` and `χ` via `dite (p ∈ C.sites)`:
  let κ : ScaledDisk → complexTwoSpace := fun p =>
    if h : ∃ i : Fin k, fsMultiKinkSite k i = p then
      OAIBridge.multiKinkCore σ (OAIBridge.multiKinkDP k h.choose true)
    else 0
  let χ : ScaledDisk → ambientSelfMap := fun p =>
    if h : ∃ i : Fin k, fsMultiKinkSite k i = p then
      fsAffineMap (OAIBridge.multiKinkCenter k h.choose) (r / 4) ∘ fsKinkSymChart (σ h.choose)
    else id
  have hκ_site : ∀ i : Fin k,
      κ (fsMultiKinkSite k i) = OAIBridge.multiKinkCore σ (OAIBridge.multiKinkDP k i true) := fun i => by
    have hex : ∃ j : Fin k, fsMultiKinkSite k j = fsMultiKinkSite k i := ⟨i, rfl⟩
    dsimp only [κ]; rw [dite_eq_left hex, fsMultiKinkSite_injective k hex.choose_spec]
  have hχ_site : ∀ i : Fin k,
      χ (fsMultiKinkSite k i) =
        fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4) ∘ fsKinkSymChart (σ i) := fun i => by
    have hex : ∃ j : Fin k, fsMultiKinkSite k j = fsMultiKinkSite k i := ⟨i, rfl⟩
    dsimp only [χ]; rw [dite_eq_left hex, fsMultiKinkSite_injective k hex.choose_spec]
  have hχ_zero : ∀ i : Fin k, χ (fsMultiKinkSite k i) 0 = κ (fsMultiKinkSite k i) := fun i => by
    rw [hχ_site i, hκ_site i, comp_apply, fsKinkSymChart_zero, ← hdp_pos i, hpos_germ.self_of_nhds]
    have hnm : ‖fsMobiusPos 0‖ ≤ 4 / 3 := by
      have h0 : fsMobiusPos 0 = ((1 / 3 : ℝ) : ℂ) * Complex.I := by
        have h3 : 3 * fsMobiusPos 0 = Complex.I := by simpa using three_mul_fsMobiusPos 0
        push_cast; linear_combination (1 / 3 : ℂ) * h3
      rw [h0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    rw [fsMultiKinkSite_parametrize_core σ i hnm, three_mul_fsMobiusPos]
    have hk : OAIBridge.kinkCoreRaw (σ i) (Complex.I * (1 - 0) / (1 + 0)) = (0, (1 / 2 : ℂ)) := by
      simpa using kinkCoreRaw_I (σ i)
    rw [hk]
  have hMatched : MatchedSites F l C κ (Homeomorph.refl modelSphere) := by
    refine ⟨IsAmbientIsotopyEnd.refl openHemisphere, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [hκ_site i]
      have hpair := (OAIBridge.multiKinkCore_eq_iff σ (OAIBridge.multiKinkDP_ne i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨splitSphere.stereographic (OAIBridge.multiKinkDP k i true),
        splitSphere.stereographic (OAIBridge.multiKinkDP k i false),
        fun h => OAIBridge.multiKinkDP_ne i (splitSphere.stereographic_inj h),
        hF_stereo _ (OAIBridge.multiKinkDP_mem_unitBall i true),
        (hF_stereo _ (OAIBridge.multiKinkDP_mem_unitBall i false)).trans hpair.symm⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      rw [hκ_site i, hκ_site j] at h
      rw [OAIBridge.multiKinkCore_DP_injective σ h]
    · rintro q ⟨x, y, hne, rfl, hxy⟩
      obtain ⟨z₁, hz₁, hx₁⟩ := (hImm.transversePairs x y hne hxy.symm).1
      obtain ⟨z₂, hz₂, hy₂⟩ := (hImm.transversePairs y x hne.symm hxy).1
      subst hx₁ hy₂
      have hce : OAIBridge.multiKinkCore σ z₁ = OAIBridge.multiKinkCore σ z₂ := by
        rw [← hF_stereo z₁ hz₁, ← hF_stereo z₂ hz₂]; exact hxy.symm
      rw [OAIBridge.multiKinkCore_eq_iff σ (fun h => hne (by rw [h]))] at hce
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hce
      · exact ⟨fsMultiKinkSite k i, mem_range_self i, (hκ_site i).trans (hF_stereo _ hz₁).symm⟩
      · have hpair := (OAIBridge.multiKinkCore_eq_iff σ (OAIBridge.multiKinkDP_ne i)).mpr
          ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        exact ⟨fsMultiKinkSite k i, mem_range_self i,
          (hκ_site i).trans (hpair.trans (hF_stereo _ hz₁).symm)⟩
    · rintro _ ⟨i, rfl⟩ b
      rw [Homeomorph.refl_apply, hκ_site i]
      cases b
      · change F (splitSphere.stereographic ((fsMultiKinkSite k i).parametrize (l.negativeSide 0))) = _
        rw [hdp_neg i, hF_stereo _ (OAIBridge.multiKinkDP_mem_unitBall i false)]
        exact ((OAIBridge.multiKinkCore_eq_iff σ (OAIBridge.multiKinkDP_ne i)).mpr
          ⟨i, Or.inl ⟨rfl, rfl⟩⟩).symm
      · change F (splitSphere.stereographic ((fsMultiKinkSite k i).parametrize (l.positiveSide 0))) = _
        rw [hdp_pos i, hF_stereo _ (OAIBridge.multiKinkDP_mem_unitBall i true)]
    · rintro _ ⟨i, rfl⟩ x hx
      rw [hκ_site i] at hx
      have hx_oh : x ∈ openHemisphere := by
        by_contra hxc
        exact hno_cross x hxc _ (mem_image_of_mem _ (OAIBridge.multiKinkDP_mem_unitBall i true))
          (hx.trans (hF_stereo _ (OAIBridge.multiKinkDP_mem_unitBall i true)).symm)
      obtain ⟨z, hz, rfl⟩ := hx_oh
      rw [hF_stereo z hz] at hx
      by_cases hzt : z = OAIBridge.multiKinkDP k i true
      · exact ⟨true, by
          change splitSphere.stereographic ((fsMultiKinkSite k i).parametrize (l.positiveSide 0)) = _
          rw [hdp_pos i, hzt]⟩
      · rw [OAIBridge.multiKinkCore_eq_iff σ hzt] at hx
        obtain ⟨j, hpair⟩ := hx
        have hji : j = i := by
          by_contra hne
          have mj : OAIBridge.multiKinkDP k i true ∈ closedBall (OAIBridge.multiKinkCenter k j) r := by
            rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;>
              exact ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j _)
          exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne) mj
            (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true))
        subst hji
        rcases hpair with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact (OAIBridge.multiKinkDP_ne j h).elim
        · exact ⟨false, by
            change splitSphere.stereographic ((fsMultiKinkSite k j).parametrize (l.negativeSide 0)) = _
            rw [hdp_neg j]⟩
  have hF_maps : MapsTo F openHemisphere U := by
    rintro _ ⟨z, hz, rfl⟩; rw [hF_stereo z hz]; exact hU_sub hz
  -- Step 3: Exact `SlitEmbedding` with `χ (fsMultiKinkSite k i) = A_i ∘ fsKinkSymChart (σ i)`:
  have hSlit : SlitEmbedding (F ∘ Homeomorph.refl modelSphere ∘ l.gluedMap C) χ U := by
    refine ⟨hMatched.embeddingOn_compl_slits hImm, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [hχ_site i]
      exact (localDiffeoAt_fsKinkSymChart (σ i)).join (fsAffineMap_localDiffeoAt _ hα _)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      dsimp only at h
      rw [hχ_zero i, hχ_zero j] at h
      exact hMatched.bijOn.injOn (mem_range_self i) (mem_range_self j) h
    · rintro _ ⟨i, rfl⟩ x hx
      rw [hχ_zero i]; exact hMatched.avoids_doublePoints_off_slits hx (mem_range_self i)
    · rintro _ ⟨i, rfl⟩
      rw [hχ_zero i, hκ_site i]
      exact hU_open.mem_nhds (hU_sub (OAIBridge.multiKinkDP_mem_unitBall i true))
    · rintro _ ⟨i, rfl⟩
      have hpg : ∀ᶠ s : ℝ in 𝓝 0, ∀ u : unitCircle,
          l.positiveSide (s • u.val) = fsMobiusPos (s • u.val) ∧ ‖fsMobiusPos (s • u.val)‖ ≤ 4 / 3 := by
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hpos_germ
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))] with s hs u
        have hs1 : |s| < min δ (1 / 2) := by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp hs
        have hsu : ‖s • u.val‖ = |s| := by rw [norm_smul, Real.norm_eq_abs, unitSphere.unit, mul_one]
        refine ⟨hb (by rw [dist_zero_right, hsu]; exact hs1.trans_le (min_le_left _ _)), ?_⟩
        have h3 := three_mul_fsMobiusPos (s • u.val)
        have hden : 1 / 2 ≤ ‖(1 : ℂ) + s • u.val‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-(s • u.val))
          simp only [sub_neg_eq_add, norm_one, norm_neg, hsu] at this
          linarith [hs1.trans_le (min_le_right _ _)]
        have hnum : ‖Complex.I * (1 - s • u.val)‖ ≤ 3 / 2 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          calc ‖(1 : ℂ) - s • u.val‖ ≤ ‖(1 : ℂ)‖ + ‖s • u.val‖ := norm_sub_le _ _
            _ = 1 + |s| := by rw [norm_one, hsu]
            _ ≤ 3 / 2 := by linarith [hs1.trans_le (min_le_right _ _)]
        have hn3 : ‖3 * fsMobiusPos (s • u.val)‖ ≤ 3 := by
          rw [h3, norm_div]
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num] at hn3
        linarith
      have hng : ∀ᶠ s : ℝ in 𝓝 0, ∀ u : unitCircle,
          l.negativeSide ((-s) • u.val) = fsMobiusNeg ((-s) • u.val) ∧
            ‖fsMobiusNeg ((-s) • u.val)‖ ≤ 4 / 3 := by
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hneg_germ
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))] with s hs u
        have hs1 : |s| < min δ (1 / 2) := by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp hs
        have hsu : ‖(-s) • u.val‖ = |s| := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, unitSphere.unit, mul_one]
        refine ⟨hb (by rw [dist_zero_right, hsu]; exact hs1.trans_le (min_le_left _ _)), ?_⟩
        have h3 := three_mul_fsMobiusNeg ((-s) • u.val)
        have hsc : ‖starRingEnd ℂ ((-s) • u.val)‖ = |s| := by rw [Complex.norm_conj, hsu]
        have hden : 1 / 2 ≤ ‖starRingEnd ℂ ((-s) • u.val) + 1‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-(starRingEnd ℂ ((-s) • u.val)))
          simp only [sub_neg_eq_add, norm_one, norm_neg, hsc] at this
          rw [add_comm]; linarith [hs1.trans_le (min_le_right _ _)]
        have hnum : ‖Complex.I * (starRingEnd ℂ ((-s) • u.val) - 1)‖ ≤ 3 / 2 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          calc ‖starRingEnd ℂ ((-s) • u.val) - 1‖ ≤ ‖starRingEnd ℂ ((-s) • u.val)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = |s| + 1 := by rw [norm_one, hsc]
            _ ≤ 3 / 2 := by linarith [hs1.trans_le (min_le_right _ _)]
        have hn3 : ‖3 * fsMobiusNeg ((-s) • u.val)‖ ≤ 3 := by
          rw [h3, norm_div]
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num] at hn3
        linarith
      filter_upwards [l.gluedMap_cylinder_formula C (mem_range_self i), hpg, hng] with s hgl hp' hn' u hne
      simp only [comp_apply, Homeomorph.refl_apply, hχ_site i]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [(hgl u).2.2 hlt]
        change F (splitSphere.stereographic ((fsMultiKinkSite k i).parametrize (l.negativeSide ((-s) • u.val)))) = _
        rw [(hn' u).1]
        have hmem_b : (fsMultiKinkSite k i).parametrize (fsMobiusNeg ((-s) • u.val)) ∈ ball (0 : ℂ) 1 :=
          C.contained _ (mem_range_self i)
            ((fsMultiKinkSite k i).parametrize_mem_doubleDisk ((hn' u).2.trans (by norm_num)))
        rw [hF_stereo _ hmem_b, fsMultiKinkSite_parametrize_core σ i (hn' u).2,
          fsKinkSymChart_cone_neg (σ i) u hlt.le]; rfl
      · rw [(hgl u).2.1 hgt]
        change F (splitSphere.stereographic ((fsMultiKinkSite k i).parametrize (l.positiveSide (s • u.val)))) = _
        rw [(hp' u).1]
        have hmem_b : (fsMultiKinkSite k i).parametrize (fsMobiusPos (s • u.val)) ∈ ball (0 : ℂ) 1 :=
          C.contained _ (mem_range_self i)
            ((fsMultiKinkSite k i).parametrize_mem_doubleDisk ((hp' u).2.trans (by norm_num)))
        rw [hF_stereo _ hmem_b, fsMultiKinkSite_parametrize_core σ i (hp' u).2,
          fsKinkSymChart_cone_pos (σ i) u hgt.le]; rfl
  -- Step 4: Obtain `LocalResolution` and shrink `t` for `fsKinkSymChart` injectivity, box bound, & `r_slit` ends:
  obtain ⟨r_res, t₀, a₀⟩ := hSlit.exists_localResolution
  have hsym_inj : ∀ b : Bool, ∃ r_b > 0,
      InjOn (fsKinkSymChart b) (ball (0 : complexTwoSpace) r_b) ∧
      ∀ w ∈ ball (0 : complexTwoSpace) r_b, ‖(fsKinkSymChart b w).1‖ < 1 / 2 := fun b => by
    have hld := localDiffeoAt_fsKinkSymChart b
    obtain ⟨V, hV_open, hV_sub, hV_dif⟩ :=
      (show DiffeoOn (fsKinkSymChart b) {0} from ⟨by simpa using hld, injOn_singleton ..⟩).extends_to_open
        isCompact_singleton
    have hcont1 : ContinuousAt (fun w => (fsKinkSymChart b w).1) 0 :=
      continuous_fst.continuousAt.comp hld.smoothAt.continuousAt
    have h0_1 : (fsKinkSymChart b 0).1 = 0 := by rw [fsKinkSymChart_zero]
    have hnhd_b : {w : complexTwoSpace | ‖(fsKinkSymChart b w).1‖ < 1 / 2} ∈ 𝓝 (0 : complexTwoSpace) :=
      (continuous_norm.continuousAt.comp hcont1).eventually
        (show ∀ᶠ y : ℝ in 𝓝 ‖(fsKinkSymChart b 0).1‖, y < 1 / 2 by
          rw [h0_1, norm_zero]; exact Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hnhd : V ∩ {w | ‖(fsKinkSymChart b w).1‖ < 1 / 2} ∈ 𝓝 (0 : complexTwoSpace) :=
      inter_mem (hV_open.mem_nhds (hV_sub rfl)) hnhd_b
    obtain ⟨rb, hrb, hsub⟩ := Metric.mem_nhds_iff.mp hnhd
    exact ⟨rb, hrb, hV_dif.injOn.mono fun w hw => (hsub hw).1, fun w hw => (hsub hw).2⟩
  obtain ⟨r_t, hrt, hInj_t, hbox_t⟩ := hsym_inj true
  obtain ⟨r_f, hrf, hInj_f, hbox_f⟩ := hsym_inj false
  let r_inj : ℝ := min r_t r_f
  have hrinj : 0 < r_inj := lt_min hrt hrf
  obtain ⟨δ₀, hδ₀, hlo_b⟩ := Metric.eventually_nhds_iff.mp hr_0
  obtain ⟨δ₁, hδ₁, hhi_b⟩ := Metric.eventually_nhds_iff.mp hr_1
  let t : ℝ := min (min t₀ (1 / 64)) (min (r_inj / 5) (min (δ₀ / 4) (δ₁ / 4)))
  have ht0 : 0 < t := lt_min (lt_min a₀.pos (by norm_num))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have htt : t ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have ht64 : t ≤ 1 / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have ht_rinj : 4 * t < r_inj := by
    have : t ≤ r_inj / 5 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr_lo : ∀ u ∈ Ioo (0 : ℝ) (3 * t), r_slit u = u := fun u hu => by
    apply hlo_b
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    have : t ≤ δ₀ / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith [hu.2]
  have hr_hi : ∀ u ∈ Ioo (1 - 3 * t) 1, r_slit u = (1 - u)⁻¹ := fun u hu => by
    apply hhi_b
    rw [Real.dist_eq, abs_of_neg (by linarith [hu.2])]
    have : t ≤ δ₁ / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith [hu.1]
  have hInj_b : ∀ b : Bool, InjOn (fsKinkSymChart b) (ball 0 r_inj) := fun b => by
    cases b
    · exact hInj_f.mono (ball_subset_ball (min_le_right _ _))
    · exact hInj_t.mono (ball_subset_ball (min_le_left _ _))
  have hbox_b : ∀ b : Bool, ∀ w ∈ closedBall (0 : complexTwoSpace) (2 * t),
      ‖(fsKinkSymChart b w).1‖ < 1 / 2 := fun b w hw => by
    have hmem : w ∈ ball (0 : complexTwoSpace) r_inj :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by linarith))
    cases b
    · exact hbox_f w (ball_subset_ball (min_le_right _ _) hmem)
    · exact hbox_t w (ball_subset_ball (min_le_left _ _) hmem)
  -- Step 5: Controlled `fsResCyl t` simultaneous resolution!
  obtain ⟨hRes, hon_cyl, hoff_res, hgc_ex⟩ := fs_controlled_embeddedResolution a₀ ht0 htt
  let g := fsResMap C (F ∘ Homeomorph.refl modelSphere ∘ l.gluedMap C) χ t
  let d₁ := fsCapChart χ t
  have hcaps : EmbeddedCaps F U (C := C) g d₁ :=
    hRes.embeddedCaps_of_resolution hMatched.isotopy hF_maps
  -- Step 6: Single-kink rounded teardrop disk `d_raw b` for `b ∈ {false, true}`:
  choose d_raw ε_raw hε_pos hε_lt hd_dif hd_bdy hγ_neck hγ_outer hd_col hd_int hd_box using
    fun b : Bool => fs_exists_singleKink_teardrop b hr_inc hr_0 hr_1 hseg ht0 ht64 ht_rinj
      (hInj_b b) hr_lo hr_hi
  let d₂ : ScaledDisk → ℂ → complexTwoSpace := fun p =>
    if h : ∃ i : Fin k, fsMultiKinkSite k i = p then
      fsAffineMap (OAIBridge.multiKinkCenter k h.choose) (r / 4) ∘
        fsToTeardropPlane ∘ d_raw (σ h.choose)
    else fun _ => 0
  have hd₂_site : ∀ i : Fin k,
      d₂ (fsMultiKinkSite k i) =
        fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4) ∘
          fsToTeardropPlane ∘ d_raw (σ i) := fun i => by
    have hex : ∃ j : Fin k, fsMultiKinkSite k j = fsMultiKinkSite k i := ⟨i, rfl⟩
    dsimp only [d₂]; rw [dite_eq_left hex, fsMultiKinkSite_injective k hex.choose_spec]
  have hd₂_box_site : ∀ i : Fin k, ∀ z ∈ closedUnitDisk,
      let q := d₂ (fsMultiKinkSite k i) z;
      q.1 ∈ ball (OAIBridge.multiKinkCenter k i) (r / 8) ∧
      r / 8 < q.2.re ∧ q.2.re ≤ r / 4 ∧ q.2.im = 0 ∧
      ‖q.1‖ < 1 / 2 ∧ ‖q.2‖ ≤ r / 4 := fun i z hz => by
    have hb := hd_box (σ i) z hz
    rw [hd₂_site i]
    dsimp only [comp_apply, fsAffineMap]
    have hq1 : ‖(r / 4) • (fsToTeardropPlane (d_raw (σ i) z)).1‖ < r / 8 := by
      rw [norm_smul, Real.norm_of_nonneg hα.le]; nlinarith [hb.1]
    have hq2_re : ((r / 4) • (fsToTeardropPlane (d_raw (σ i) z)).2).re =
        (r / 4) * (fsToTeardropPlane (d_raw (σ i) z)).2.re := by simp [Complex.real_smul]
    have hq2_im : ((r / 4) • (fsToTeardropPlane (d_raw (σ i) z)).2).im = 0 := by
      simp [Complex.real_smul, hb.2.2.2]
    have hq2_nm : ‖(r / 4) • (fsToTeardropPlane (d_raw (σ i) z)).2‖ =
        (r / 4) * (fsToTeardropPlane (d_raw (σ i) z)).2.re := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        hq2_re, hq2_im, mul_zero, add_zero, ← sq, Real.sqrt_sq (by nlinarith [hb.2.1])]
    refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hq1,
      by rw [hq2_re]; nlinarith [hb.2.1], by rw [hq2_re]; nlinarith [hb.2.2.1], hq2_im, ?_,
      by rw [hq2_nm]; nlinarith [hb.2.2.1]⟩
    calc ‖OAIBridge.multiKinkCenter k i + (r / 4) • (fsToTeardropPlane (d_raw (σ i) z)).1‖
        ≤ ‖OAIBridge.multiKinkCenter k i‖ + ‖(r / 4) • (fsToTeardropPlane (d_raw (σ i) z)).1‖ :=
          norm_add_le _ _
      _ < 1 / 2 := by linarith [OAIBridge.multiKinkCenter_norm_le k i]
  have hχ_fst_ball : ∀ j : Fin k, ∀ w ∈ closedBall (0 : complexTwoSpace) (2 * t),
      (χ (fsMultiKinkSite k j) w).1 ∈ ball (OAIBridge.multiKinkCenter k j) (r / 8) := fun j w hw => by
    rw [hχ_site j, comp_apply, fsAffineMap, mem_ball, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hα.le]
    nlinarith [hbox_b (σ j) w hw]
  -- Disjointness facts for `fs_exists_towerStage_with_secondDisks`:
  have hd₂_emb : ∀ p ∈ C.sites, EmbeddingOn (d₂ p) closedUnitDisk := by
    rintro _ ⟨i, rfl⟩
    rw [hd₂_site i]
    have hpl_emb : EmbeddingOn fsToTeardropPlane univ :=
      ⟨fun w _ => LeftInverseGerm.immersionAt (g := fsFromTeardropPlane)
        ⟨SmoothAt.of_contDiff contDiff_fsToTeardropPlane,
         SmoothAt.of_contDiff contDiff_fsFromTeardropPlane,
         Eventually.of_forall fsFromTeardropPlane_left⟩,
       fun x _ y _ h => by simpa [fsFromTeardropPlane_left] using congrArg fsFromTeardropPlane h⟩
    have haf_emb : EmbeddingOn (fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4)) univ :=
      ⟨fun q _ => (fsAffineMap_localDiffeoAt _ hα q).toImmersionAt,
       (fsAffineMap_injective _ hα).injOn⟩
    exact ((hd_dif (σ i)).embeddingOn.join hpl_emb (mapsTo_univ _ _)).join haf_emb (mapsTo_univ _ _)
  have hd₂_disj : C.sites.PairwiseDisjoint (fun p => d₂ p '' closedUnitDisk) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    refine disjoint_left.mpr ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, he⟩
    have h1 := (hd₂_box_site i z₁ hz₁).1
    have h2 := (hd₂_box_site j z₂ hz₂).1
    rw [he] at h2
    exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hij)
      (ball_subset_closedBall (ball_subset_ball (by linarith) h1))
      (ball_subset_closedBall (ball_subset_ball (by linarith) h2))
  have hd₂_disj_d1 : ∀ p ∈ C.sites, ∀ q ∈ C.sites,
      Disjoint (d₂ p '' ball (0 : ℂ) 1) (d₁ q '' closedUnitDisk) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine disjoint_left.mpr ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, he⟩
    by_cases hij : i = j
    · subst hij
      rw [hd₂_site i] at he
      dsimp only [d₁, fsCapChart, comp_apply] at he
      rw [hχ_site i, comp_apply] at he
      have hinj := fsAffineMap_injective (OAIBridge.multiKinkCenter k i) hα he.symm
      exact (hd_int (σ i) z₁ hz₁).2.2.1 ⟨fsCapParam t z₂, mem_image_of_mem _ hz₂, hinj.symm⟩
    · have h1 := (hd₂_box_site i z₁ (ball_subset_closedBall hz₁)).1
      have h2 := hχ_fst_ball j (fsCapParam t z₂)
        (mem_closedBall_zero_iff.mpr ((norm_fsCapParam_le ht0 hz₂).trans (by linarith)))
      change (d₁ (fsMultiKinkSite k j) z₂).1 ∈ _ at h2
      rw [he] at h2
      exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hij)
        (ball_subset_closedBall (ball_subset_ball (by linarith) h1))
        (ball_subset_closedBall (ball_subset_ball (by linarith) h2))
  have hd₂_inter_g : ∀ p ∈ C.sites, ∀ x, ∀ z ∈ ball (0 : ℂ) 1, g x ≠ d₂ p z := by
    rintro _ ⟨i, rfl⟩ x z hz he
    have hb := hd₂_box_site i z (ball_subset_closedBall hz)
    by_cases hx : x ∈ LocalResolution.resolvedRegion C t
    · obtain ⟨_, ⟨j, rfl⟩, b, hbst, rfl⟩ := mem_iUnion₂.mp hx
      dsimp only [g] at he
      rw [hon_cyl _ (mem_range_self j) b (show |b.2| ≤ r_res from hbst.trans (htt.trans_lt a₀.lt_radius).le)] at he
      by_cases hij : i = j
      · subst hij
        rw [hχ_site i, hd₂_site i] at he
        have hinj := fsAffineMap_injective (OAIBridge.multiKinkCenter k i) hα he
        exact (hd_int (σ i) z hz).2.2.2
          ⟨fsResCyl t b, mem_image_of_mem _ (show |b.2| ≤ 2 * t by linarith [show |b.2| ≤ t from hbst]), hinj⟩
      · have h2 := hχ_fst_ball j (fsResCyl t b)
          (mem_closedBall_zero_iff.mpr ((norm_fsResCyl_le ht0 b).trans (by linarith [show |b.2| ≤ t from hbst])))
        rw [he] at h2
        exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hij)
          (ball_subset_closedBall (ball_subset_ball (by linarith) hb.1))
          (ball_subset_closedBall (ball_subset_ball (by linarith) h2))
    · dsimp only [g] at he
      rw [(hoff_res x hx).self_of_nhds] at he
      simp only [comp_apply, Homeomorph.refl_apply, id_eq] at he
      set y := l.gluedMap C x
      by_cases hy : y ∈ openHemisphere
      · obtain ⟨w, hw, hyw⟩ := hy
        rw [← hyw, hF_stereo w hw] at he
        by_cases hdisk : ∃ j : Fin k, w ∈ closedBall (OAIBridge.multiKinkCenter k j) r
        · obtain ⟨j, hj⟩ := hdisk
          by_cases hij : i = j
          · subst hij
            rw [OAIBridge.multiKinkCore_on_disk σ hj, hd₂_site i] at he
            have hq : OAIBridge.multiKinkRadius k * (1 / 4 : ℝ) = r / 4 := by dsimp [r]; ring
            have he' : fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4)
                (OAIBridge.kinkCoreRaw (σ i) ((4 : ℝ) • (r⁻¹ • (w - OAIBridge.multiKinkCenter k i)))) =
                fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4) (fsToTeardropPlane (d_raw (σ i) z)) := by
              simpa only [fsAffineMap, OAIBridge.kinkCore, smul_smul, hq, comp_apply] using he
            exact (hd_int (σ i) z hz).2.1 ⟨_, fsAffineMap_injective _ hα he'⟩
          · have h2 := (OAIBridge.multiKinkCore_maps_disk σ hj).1
            rw [he] at h2
            exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hij)
              (ball_subset_closedBall (ball_subset_ball (by linarith) hb.1)) h2
        · push Not at hdisk
          have hpl : OAIBridge.multiKinkCore σ w = (w, 0) := by
            unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hdisk)]
          rw [hpl] at he
          have h0 : (0 : ℝ) = (d₂ (fsMultiKinkSite k i) z).2.re :=
            congrArg (fun q : complexTwoSpace => q.2.re) he
          linarith [hb.2.1]
      · have hFy : F y = J y := by dsimp only [F]; rw [ite_eq_right hy]
        rw [hFy] at he
        have htall := hJ_tall y hy (by rw [he]; exact hb.2.2.2.2.1.le)
        rw [he] at htall; linarith [hb.2.2.2.2.2]
  -- Step 7: Apply `fs_exists_wedge_thickening_site` to every site `p_i`:
  have hwedge : ∀ p ∈ C.sites, ∃ s : C.ambientSurface × ℂ → complexTwoSpace,
      (∀ u, ThickeningAt s g (C.generatingCircle p .first u)) ∧
      (∀ v, ThickeningAt s g (C.generatingCircle p .second v)) ∧
      (∀ᶠ z : ℂ in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .first (radialDirection z), ↑(1 - ‖z‖)) = d₁ p z) ∧
      (∀ᶠ z : ℂ in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .second (radialDirection z), ↑(-(1 - ‖z‖))) = d₂ p z) ∧
      (∀ M ∈ ({1, Complex.conjCLE.toContinuousLinearMap} : Set (ℂ →L[ℝ] ℂ)),
        ∃ w₂ : ambientSelfMap,
          (∀ z ∈ closedUnitDisk, ThickeningAt w₂ (d₂ p) z) ∧
          NullhomotopicIn (isomorphismLocus ℂ ℂ)
            (fun v : unitCircle =>
              frameTransition (changeNormalFrame s (fun _ => M) ∘ C.outletChart p .second 1)
                w₂ v.val)) := by
    rintro _ ⟨i, rfl⟩
    set pi := fsMultiKinkSite k i
    have hpi : pi ∈ C.sites := mem_range_self i
    obtain ⟨gc, hgc_inv, hgc_th, hgc_d1⟩ := hgc_ex pi hpi
    have hnot_res_far : ∀ v : unitCircle, t < |argumentLift (-1 / 2) v| →
        C.generatingCircle pi .second v ∉ LocalResolution.resolvedRegion C t := fun v hv hmem => by
      obtain ⟨_, ⟨j, rfl⟩, b, hbst, he⟩ := mem_iUnion₂.mp hmem
      have htb : cylinderParam b ∈ torusChartSource :=
        (a₀.preimage _ (mem_range_self j) b (show |b.2| ≤ r_res from
          hbst.trans (htt.trans_lt a₀.lt_radius).le)).1
      have htv : (1, v) ∈ torusChartSource :=
        puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v))
      have heq := C.torusInclusion_eq (mem_range_self j) hpi htb htv he
      have hvs : v = circleParam b.2 := (congrArg Prod.snd heq.2).symm
      rw [hvs, argumentLift_circleParam ⟨by linarith [(abs_le.mp (show |b.2| ≤ t from hbst)).1],
        by linarith [(abs_le.mp (show |b.2| ≤ t from hbst)).2]⟩] at hv
      linarith [show |b.2| ≤ t from hbst]
    have hg_bdy : ∀ v : unitCircle,
        g (C.generatingCircle pi .second v) =
          fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4)
            (fsToTeardropPlane (d_raw (σ i) v.val)) := fun v => by
      rw [hd_bdy (σ i) v]
      set s₀ := argumentLift (-1 / 2) v
      have hv_eq : circleParam s₀ = v := circleParam_argumentLift (-1 / 2) v
      by_cases hs : |s₀| ≤ t
      · rw [← hv_eq, hγ_neck (σ i) s₀ (by linarith)]
        change fsResMap C (F ∘ Homeomorph.refl modelSphere ∘ l.gluedMap C) χ t (C.cylinderMap pi (1, s₀)) = _
        rw [hon_cyl pi hpi (1, s₀) (show |s₀| ≤ r_res from hs.trans (htt.trans_lt a₀.lt_radius).le),
          show pi = fsMultiKinkSite k i from rfl, hχ_site i]; rfl
      · push Not at hs
        have hv1 : v ≠ 1 := fun h => by
          have : s₀ = 0 := by
            dsimp only [s₀]; rw [h, ← circleParam_zero]
            exact argumentLift_circleParam ⟨by norm_num, by norm_num⟩
          rw [this, abs_zero] at hs; linarith
        dsimp only [g]
        rw [hγ_outer (σ i) v hv1 hs.le, (hoff_res _ (hnot_res_far v hs)).self_of_nhds]
        simp only [comp_apply, Homeomorph.refl_apply]
        change F (l.gluedMap C (C.torusInclusion pi (1, v))) = _
        rw [l.from_torusInclusion hpi (fs_second_mem_slitDomain hv1)]
        have hbox_l := hseg_box v hv1
        have hnm : ‖l.chart (1, v)‖ ≤ 4 / 3 := by
          have hsq : ‖l.chart (1, v)‖ = |(l.chart (1, v)).im| := by
            rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              hbox_l.1, zero_mul, zero_add, ← sq, Real.sqrt_sq_eq_abs]
          rw [hsq]; exact (abs_lt.mpr ⟨by linarith [hbox_l.2.1], hbox_l.2.2⟩).le.trans (by norm_num)
        have hmb : pi.parametrize (l.chart (1, v)) ∈ ball (0 : ℂ) 1 :=
          C.contained pi hpi (pi.parametrize_mem_doubleDisk (hnm.trans (by norm_num)))
        rw [hF_stereo _ hmb]
        exact fsMultiKinkSite_parametrize_core σ i hnm
    have hg_u_pos : ∀ v : unitCircle,
        0 < (deriv (fun φ : ℝ => g (C.torusInclusion pi (circleParam φ, v))) 0).1.re := fun v => by
      set s₀ := argumentLift (-1 / 2) v
      have hv_eq : circleParam s₀ = v := circleParam_argumentLift (-1 / 2) v
      by_cases hs : |s₀| ≤ t
      · have hsr : |s₀| ≤ r_res := hs.trans (htt.trans_lt a₀.lt_radius).le
        have hfeq : (fun φ : ℝ => g (C.torusInclusion pi (circleParam φ, v))) =
            fun φ : ℝ => fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4)
              (fsKinkSymChart (σ i) (fsResCyl t (circleParam φ, s₀))) := funext fun φ => by
          rw [← hv_eq]
          change fsResMap C (F ∘ Homeomorph.refl modelSphere ∘ l.gluedMap C) χ t
            (C.cylinderMap pi (circleParam φ, s₀)) = _
          rw [hon_cyl pi hpi (circleParam φ, s₀) hsr,
            show pi = fsMultiKinkSite k i from rfl, hχ_site i]; rfl
        rw [hfeq]
        obtain ⟨hd, hpos⟩ := fsKinkSymChart_resCyl_u_deriv (σ i) ht0 ht64 (by linarith)
        have hd_a := (hasFDerivAt_fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4) _).comp_hasDerivAt
          (0 : ℝ) hd
        have hd_a' := hd_a.deriv
        dsimp only [Function.comp_def] at hd_a'
        rw [hd_a']
        simp only [smul_apply, ContinuousLinearMap.id_apply, Prod.smul_fst, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, toComplex_re, zero_mul, sub_zero]
        exact mul_pos hα hpos
      · push Not at hs
        have hv1 : v ≠ 1 := fun h => by
          have : s₀ = 0 := by
            dsimp only [s₀]; rw [h, ← circleParam_zero]
            exact argumentLift_circleParam ⟨by norm_num, by norm_num⟩
          rw [this, abs_zero] at hs; linarith
        have hbox_l := hseg_box v hv1
        have hnm0 : ‖l.chart (1, v)‖ < 4 / 3 := by
          have hsq : ‖l.chart (1, v)‖ = |(l.chart (1, v)).im| := by
            rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              hbox_l.1, zero_mul, zero_add, ← sq, Real.sqrt_sq_eq_abs]
          rw [hsq]; exact (abs_lt.mpr ⟨by linarith [hbox_l.2.1], hbox_l.2.2⟩).trans (by norm_num : (1 / 3 : ℝ) < 4 / 3)
        have hlc_sm : SmoothAt (fun φ : ℝ => l.chart (circleParam φ, v)) 0 :=
          ((localDiffeoAt_circleParam 0).smoothAt.mk (SmoothAt.const 0 v)).thenComp (by
            change SmoothAt l.chart (circleParam 0, v)
            rw [circleParam_zero]
            exact (l.embedding.localDiffeoAt _ (fs_second_mem_slitDomain hv1)).smoothAt)
        have htor_c : ContinuousAt (fun φ : ℝ => C.torusInclusion pi (circleParam φ, v)) 0 :=
          (((localDiffeoAt_circleParam 0).smoothAt.mk (SmoothAt.const 0 v)).thenComp (by
            change SmoothAt (C.torusInclusion pi) (circleParam 0, v)
            rw [circleParam_zero]
            exact ((C.diffeoOn_torusInclusion hpi).localDiffeoAt _
              (puncturedTorus_subset_chart (axes_subset_puncturedTorus
                (coordinateCircle_axes .second v)))).smoothAt)).continuousAt
        have hev : (fun φ : ℝ => g (C.torusInclusion pi (circleParam φ, v))) =ᶠ[𝓝 (0 : ℝ)]
            fun φ : ℝ => fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4)
              (OAIBridge.kinkCoreRaw (σ i) (3 * l.chart (circleParam φ, v))) := by
          have h0_tor : C.torusInclusion pi (circleParam 0, v) = C.generatingCircle pi .second v := by
            rw [circleParam_zero]; rfl
          have hpair_c : ContinuousAt (fun φ : ℝ => (circleParam φ, v)) 0 :=
            ((localDiffeoAt_circleParam 0).smoothAt.mk (SmoothAt.const 0 v)).continuousAt
          have hslit_open : IsOpen slitDomain :=
            open_torusChartSource.sdiff (isClosed_eq continuous_snd continuous_const)
          filter_upwards [htor_c.eventually (h0_tor ▸ hoff_res _ (hnot_res_far v hs)),
            hpair_c.eventually (hslit_open.mem_nhds (by
              change (circleParam 0, v) ∈ slitDomain; rw [circleParam_zero]
              exact fs_second_mem_slitDomain hv1)),
            (continuous_norm.continuousAt.comp hlc_sm.continuousAt).eventually
              (show ∀ᶠ y : ℝ in 𝓝 ‖l.chart (circleParam 0, v)‖, y < 4 / 3 by
                rw [circleParam_zero]; exact Iio_mem_nhds hnm0)] with φ hg_eq hsl hnm
          change fsResMap C (F ∘ Homeomorph.refl modelSphere ∘ l.gluedMap C) χ t
            (C.torusInclusion pi (circleParam φ, v)) = _
          rw [hg_eq]
          simp only [comp_apply, Homeomorph.refl_apply, id_eq]
          rw [l.from_torusInclusion hpi hsl]
          have hmb : pi.parametrize (l.chart (circleParam φ, v)) ∈ ball (0 : ℂ) 1 :=
            C.contained pi hpi (pi.parametrize_mem_doubleDisk (hnm.le.trans (by norm_num)))
          rw [hF_stereo _ hmb]
          exact fsMultiKinkSite_parametrize_core σ i hnm.le
        rw [hev.deriv_eq]
        set b := (3 * l.chart (1, v)).im
        have hb_eq : 3 * l.chart (1, v) = toComplex 0 b := by
          apply Complex.ext <;> simp [b, hbox_l.1]
        have hb_sq : b ^ 2 < 4 := by
          have : b = 3 * (l.chart (1, v)).im := by simp [b]
          rw [this]; nlinarith [hbox_l.2.1, hbox_l.2.2]
        have hkc_diff := (OAIBridge.contDiff_kinkCoreRaw (σ i)).contDiffAt.differentiableAt (by simp)
          (x := toComplex 0 b)
        have hlc_diff := hlc_sm.contDiffAt.differentiableAt (by simp)
        have h3lc_d : HasDerivAt (fun φ : ℝ => 3 * l.chart (circleParam φ, v))
            (3 * deriv (fun φ : ℝ => l.chart (circleParam φ, v)) 0) 0 :=
          hlc_diff.hasDerivAt.const_mul (3 : ℂ)
        have hkc_at0 : 3 * l.chart (circleParam 0, v) = toComplex 0 b := by
          rw [circleParam_zero, hb_eq]
        have hcomp := ((hasFDerivAt_fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4) _).comp _
          (hkc_at0 ▸ hkc_diff.hasFDerivAt)).comp_hasDerivAt (0 : ℝ) h3lc_d
        have hcomp' := hcomp.deriv
        dsimp only [Function.comp_def] at hcomp'
        rw [hcomp']
        have hda : fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (toComplex 0 b) 1 =
            ((1 : ℂ), toComplex 0 ((if σ i then (1 : ℝ) else -1) * b / (b ^ 2 + 1))) := by
          have ht : HasDerivAt (fun a : ℝ => toComplex a b) 1 0 := by
            have := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) b))
            exact this.congr_deriv (by apply Complex.ext <;> simp)
          have hkc_d := (hkc_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ht).deriv
          change deriv (fun a : ℝ => OAIBridge.kinkCoreRaw (σ i) (toComplex a b)) 0 = _ at hkc_d
          exact hkc_d.symm.trans (fs_kinkCoreRaw_a_deriv_on_teardrop (σ i) hb_sq).deriv
        have hdb_re : (fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (toComplex 0 b) Complex.I).1.re = 0 := by
          have ht : HasDerivAt (fun u : ℝ => toComplex 0 u) Complex.I b := by
            have := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt b
              ((hasDerivAt_const b (0 : ℝ)).prodMk (hasDerivAt_id b))
            exact this.congr_deriv (by apply Complex.ext <;> simp)
          have h1 := ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp _
            hkc_diff.hasFDerivAt).comp_hasDerivAt b ht
          have hev_b : (fun u : ℝ => (OAIBridge.kinkCoreRaw (σ i) (toComplex 0 u)).1.re) =ᶠ[𝓝 b]
              fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem ((continuous_id.pow 2).continuousAt.eventually
              (Iio_mem_nhds hb_sq)) fun u hu => by
                have hu2 : u ^ 2 ≤ 4 := le_of_lt hu
                dsimp only; rw [fsTeardrop_eq_kinkCoreRaw (σ i) hu2]; simp
          have h1' := h1.deriv
          change deriv (fun u : ℝ => (OAIBridge.kinkCoreRaw (σ i) (toComplex 0 u)).1.re) b = _ at h1'
          exact h1'.symm.trans (by rw [hev_b.deriv_eq, deriv_const])
        set w := 3 * deriv (fun φ : ℝ => l.chart (circleParam φ, v)) 0
        have hw_dec : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
        have hre_calc : (fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (toComplex 0 b) w).1.re = w.re := by
          have hlin : fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (toComplex 0 b) w =
              w.re • fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (toComplex 0 b) 1 +
              w.im • fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (toComplex 0 b) Complex.I := by
            nth_rw 1 [hw_dec]; rw [map_add, map_smul, map_smul]
          rw [hlin, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, Complex.add_re, hda]
          simp [Complex.real_smul, hdb_re]
        have hw_re_eq : w.re = 3 * deriv (fun φ : ℝ => (l.chart (circleParam φ, v)).re) 0 := by
          have hr_d := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlc_diff.hasDerivAt).deriv
          change deriv (fun φ : ℝ => (l.chart (circleParam φ, v)).re) 0 =
            (deriv (fun φ : ℝ => l.chart (circleParam φ, v)) 0).re at hr_d
          simp [w, hr_d]
        have h_pos_slit := fs_teardropSlit_u_deriv_re_pos hpos_germ hseg hv1
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          Prod.smul_fst, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have heq_f : fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (3 * l.chart (circleParam 0, v)) w =
            fderiv ℝ (OAIBridge.kinkCoreRaw (σ i)) (toComplex 0 b) w := by rw [hkc_at0]
        rw [heq_f, hre_calc, hw_re_eq]
        positivity
    rw [hd₂_site i]
    exact fs_exists_wedge_thickening_site hpi hα ht0 ht64 (htt.trans_lt a₀.lt_radius) a₀.radius_lt
      (hε_pos (σ i)) (hε_lt (σ i)) (a₀.cylinderMap_diffeoOn hpi) hgc_th hgc_d1 (hd_dif (σ i))
      (fun s ρ hs hρ => by
        have hsr : |s| < r_res := by linarith [htt.trans_lt a₀.lt_radius]
        simp only [comp_apply, Prod.map_apply, id_eq, (hgc_inv (1, s) hsr).leftInverse_apply]
        rw [show pi = fsMultiKinkSite k i from rfl, hχ_site i, comp_apply]
        exact congrArg (fsAffineMap (OAIBridge.multiKinkCenter k i) (r / 4))
          (hd_col (σ i) s ρ hs hρ).symm)
      hg_bdy (fun v => (hcaps.surfaceEmbedding.immersionAt _ trivial).smoothAt) hg_u_pos
  -- Step 8: Exterior thickening `j` via `stereographic_frame` & invoke `fs_exists_towerStage_with_secondDisks`!
  have hJ_thick : ∀ z ∈ closedUnitDisk, ThickeningAt id (J ∘ splitSphere.stereographic) z := fun z hz =>
    ⟨LocalDiffeoAt.id (z, 0), (hJ_eq.filter_mono (nhds_le_nhdsSet hz)).symm⟩
  obtain ⟨j, hj_thick_J, hj_germ⟩ := stereographic_frame hJ_emb hJ_thick
  have hj_thick_F : ∀ x ∈ complementaryDisk, ThickeningAt j F x := fun x hx =>
    (hj_thick_J x).first
      (Filter.EventuallyEq.symm (Filter.eventually_of_mem (hE_open.mem_nhds (hcomp_sub_E hx)) hF_eq_J_on_E))
  have hnull_id : HasNullFrameLoop (id : ambientSelfMap) :=
    (show FramedDisk id univ from ⟨fun z _ => LocalDiffeoAt.id z, fun _ _ => trivial⟩).nullFrameLoop
  have hj_null : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id) :=
    hnull_id.congrNear hj_germ.symm
  obtain ⟨st, hC_eq, D_raw, hgerm_st, hsub_st, hD_spec, hD_disj⟩ :=
    fs_exists_towerStage_with_secondDisks hcaps hd₂_emb hd₂_disj hd₂_disj_d1 hd₂_inter_g hwedge
      hj_thick_F hj_null
  refine ⟨st, fun p => D_raw p.val, hgerm_st.trans hj_germ, hsub_st, hC_eq ▸ hC_ncard, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hpC : p ∈ C.sites := hC_eq ▸ hp
    obtain ⟨hdif, hgb, himg_cl, _, hdisj⟩ := hD_spec p hpC
    obtain ⟨i, rfl⟩ := hpC
    refine ⟨hdif, by simpa using hgb, hdisj, ?_⟩
    rw [himg_cl]
    rintro _ ⟨z, hz, rfl⟩
    have hb := hd₂_box_site i z hz
    exact ⟨mem_ball_zero_iff.mpr hb.2.2.2.2.1, mem_ball_zero_iff.mpr (by linarith [hb.2.2.2.2.2])⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hne
    have hpq : p ≠ q := fun h => hne (Subtype.ext h)
    exact hD_disj (hC_eq ▸ hp) (hC_eq ▸ hq) hpq

end MultiKinkStageWithOutlets

#print axioms fs_controlled_embeddedResolution
#print axioms fs_exists_wedge_thickening_site
#print axioms fs_exists_multiKink_towerStage_with_outletDisks

end Poincare4DModern.Core
