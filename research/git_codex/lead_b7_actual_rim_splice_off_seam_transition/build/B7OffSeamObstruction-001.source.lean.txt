import B7OffSeamNative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (Stage GeometricTower)
open GlobalSelfPlumbing (Ambient normalRadius)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression
open B7Thinning B7BBranch B7Theorem42Actual
open B7RimGerm (graftPortSeam originalPortSeam graftPortSeam_radius radialDepth)
open B7FullRim (placedRadius)
open B7SectorSplice (Scale Fits tube formula lift)
open SSRimCharts (forwardNormal polar norm_polar)
open SSLeafCrossing (crossingSrc)

variable {Q : LevelTree}

theorem old_root_depthZero_bound (G : GeometricTower Q 3) (a : PortIndex Q 0) {q : Ambient}
    (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ (originalPortSeam Q 2 a).delta)
    (hR : (oldHost a).Γ q ∈ range (rootMap G (certifiedCollars Q))) :
    ‖q.2‖ ≤ placedRadius a := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let a := rootPort Q k
  let s := originalPortSeam Q 2 a
  let C := oldHost a
  have hmod : q ∈ seamModel s.delta C.ε := by
    refine ⟨?_,hρ.trans_lt (lt_add_of_pos_right _ C.ε_pos),Or.inr hρ⟩
    simpa [hσ] using C.ε_pos
  obtain ⟨v,_,hvρ,hv⟩ := C.seam q hmod hσ hρ
  have hv' : C.Γ q = rootIn Q (rootAttach Q k v).val := hv.trans (rootAttach_stage Q k v).symm
  have h := (thinnedRoot G (certifiedCollars Q)).old_overlap
    (half Q) (half_pos Q) (half_lt_one Q) k
  have hx : C.Γ q ∈ range (rootMap G (certifiedCollars Q)) ∩ oldAttach Q k :=
    ⟨hR,v,hv'.symm⟩
  change range (rootMap G (certifiedCollars Q)) ∩ oldAttach Q k = _ at h
  rw [h] at hx
  obtain ⟨z,hz⟩ := hx
  have hz' : s.childMark (compressMark (half Q a) (half_pos Q a) (half_lt_one Q a) z) = C.Γ q :=
    (rootAttach_stage Q k _).symm.trans hz
  have he := SBA5.R2.childMark_injective s (hv.symm.trans hz'.symm)
  have hn := congrArg (fun w : FiniteKinkPorts.OuterTorus s.count => ‖(w.2 : ℂ)‖) he
  rw [hvρ] at hn
  change ‖(normalRadius / s.delta) • q.2‖ = ‖half Q a • (z.2 : ℂ)‖ at hn
  have hδ : 0 < s.delta := C.ε_pos.trans C.ε_lt
  have hp : 0 < normalRadius := by norm_num [normalRadius]
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (div_pos hp hδ),
    abs_of_pos (half_pos Q a)] at hn
  have hnz := mem_closedBall_zero_iff.mp z.2.property
  have hn' := hn.trans_le (mul_le_mul_of_nonneg_left hnz (half_pos Q a).le)
  have ht : ‖q.2‖ ≤ half Q a * normalRadius / (normalRadius / s.delta) :=
    (le_div_iff₀ (div_pos hp hδ)).2 (by rw [mul_comm]; exact hn')
  have hr : half Q a * normalRadius / (normalRadius / s.delta) = placedRadius a := by
    change half Q a * normalRadius / (normalRadius / s.delta) = s.delta / 2
    unfold half
    field_simp
  rwa [hr] at ht

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)
variable {B' : StageBase (OldSource h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))
variable {P : Scale} {η : ℝ}

/-- On the whole outward, depth-zero parent ray in the cutoff band, the
isotropic affine plateau is excluded by the exact old root overlap. -/
theorem outward_affine_ne_old (F : Fits P C' (oldHost a) (placedRadius a) η)
    {q : Ambient} (hq : q ∈ tube C' η)
    (hb : P.b ≤ ‖forwardNormal (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta q‖)
    (hσ : q.1.im = 0) (hρ : (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta < ‖q.2‖) :
    formula C' (oldHost a) P (placedRadius a) η (C'.Γ q) ≠ oldMap h41 G pin (C'.Γ q) := by
  let r := placedRadius a
  let δ := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
  let z := lift P δ r q
  have hr := B7FullRim.placedRadius_pos a
  have hzn : ‖z.2‖ = r + P.lam * (‖q.2‖ - δ) := by
    have hp : 0 < r + P.lam * (‖q.2‖ - δ) :=
      add_pos hr (mul_pos P.lam_pos (sub_pos.mpr hρ))
    have hqpos := B7SectorSplice.tube_source_pos C' (oldHost a) F hq
    change ‖(lift P δ r q).2‖ = _
    rw [B7SectorSplice.lift_far hb]
    change ‖((r + P.lam * (‖q.2‖ - δ)) / ‖q.2‖) • q.2‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hp hqpos),div_mul_cancel₀ _ hqpos.ne']
  have hzσ : z.1.im = 0 := by
    change (lift P δ r q).1.im = 0
    rw [B7SectorSplice.lift_far hb]
    simp [hσ]
  have hpρ : ‖z.2‖ ≤ (originalPortSeam Q 2 a).delta :=
    (B7SectorSplice.fits_output C' (oldHost a) F hq).2.2.le
  intro he
  rw [B7SectorSplice.formula_rep C' (oldHost a) F hq] at he
  obtain ⟨p,hp⟩ := root_rep h41 G pin a C' hq.1 hσ.le
  rw [hp,(actualPlacement h41 G pin).readRoot] at he
  have ht := old_root_depthZero_bound G a hzσ hpρ (show (oldHost a).Γ z ∈
    range (rootMap G (certifiedCollars Q)) from ⟨p,he.symm⟩)
  rw [hzn] at ht
  linarith [mul_pos P.lam_pos (sub_pos.mpr hρ)]

/-- On any positive part of the cutoff band the comparison retains the
depth and radius as separate equations. -/
theorem affine_coordinates (F : Fits P C' (oldHost a) (placedRadius a) η)
    {q : Ambient} (hq : q ∈ tube C' η)
    (hb : P.b ≤ ‖forwardNormal (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta q‖) :
    let d := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
    let z := lift P d (placedRadius a) q
    z.1.re = q.1.re ∧ z.1.im = P.lam * q.1.im ∧
      ‖z.2‖ = placedRadius a + P.lam * (‖q.2‖ - d) := by
  dsimp only
  rw [B7SectorSplice.lift_far hb]
  have ht := B7SectorSplice.tube_source_pos C' (oldHost a) F hq
  have hn := (B7SectorSplice.fits_output C' (oldHost a) F hq).1
  have he : B7SectorSplice.targetRadius P
      (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta (placedRadius a) q =
        placedRadius a + P.lam * (‖q.2‖ - (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta) := by
    unfold B7SectorSplice.targetRadius
    rw [B7SectorSplice.normal_far P _ q hb]
    simp [Complex.mul_re,B7SectorSplice.rad_re]
  rw [he] at hn
  refine ⟨by simp,by simp,?_⟩
  change ‖(_ / ‖q.2‖ : ℝ) • q.2‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hn ht),div_mul_cancel₀ _ ht.ne']

/-- Every positive radial level in the affine band has an outward parent
point at each original phase and angle, so the obstruction is nonvacuous. -/
theorem outward_affine_ray (F : Fits P C' (oldHost a) (placedRadius a) η)
    (τ θ d : ℝ) (hb : P.b ≤ d) (hd : d < η) :
    let delta := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
    let q := B7RimGerm.rimPoint (delta+d) τ θ
    q ∈ tube C' η ∧ q ∈ SSRimCharts.rimSrc C' τ θ ∧ ‖forwardNormal delta q‖ = d ∧
      formula C' (oldHost a) P (placedRadius a) η (C'.Γ q) ≠ oldMap h41 G pin (C'.Γ q) := by
  dsimp only
  let delta := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
  let q := B7RimGerm.rimPoint (delta+d) τ θ
  have dpos := (P.a_pos.trans P.a_lt_b).trans_le hb
  have dp : 0 < delta+d := add_pos (C'.ε_pos.trans C'.ε_lt) dpos
  have hn : ‖q.2‖ = delta+d := norm_polar dp.le θ
  have hσ : q.1.im = 0 := Complex.ofReal_im τ
  have hu : ‖forwardNormal delta q‖ = d := by
    rw [B7SectorSplice.forwardNormal_norm]
    unfold radialDepth
    rw [hσ,hn,add_sub_cancel_left]
    simp [abs_of_pos dpos]
  have hm : q ∈ seamModel delta C'.ε := by
    refine ⟨by simpa [hσ] using C'.ε_pos,?_,Or.inl hσ.le⟩
    rw [hn]
    linarith [hd.trans F.source_lt]
  have ht : q ∈ tube C' η := ⟨hm,by change ‖forwardNormal delta q‖ < η; rwa [hu]⟩
  have hw : q ∈ SSRimCharts.rimSrc C' τ θ := by
    refine ⟨⟨hm,?_⟩,?_,?_⟩
    · simp [q,B7RimGerm.rimPoint,phaseWindow]
    · rw [hn]
      linarith [C'.ε_pos]
    · change polar (delta+d) θ * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane
      rw [SSRimCharts.polar_rotate,sub_self]
      exact SSRimCharts.polar_mem_slitPlane dp (by simp [Real.pi_pos])
  refine ⟨ht,hw,hu,outward_affine_ne_old h41 G pin a C' F ht (hu.symm ▸ hb) hσ ?_⟩
  rw [hn]
  linarith

/-- The inequality extends to open source windows, including outer-band
points adjacent to the exposed parent boundary. -/
theorem isOpen_affine_mismatch (F : Fits P C' (oldHost a) (placedRadius a) η)
    (τ θ : ℝ) :
    IsOpen (B7SpliceRank.patch C' η τ θ ∩
      {x | P.b < ‖B7SpliceRank.rawNormal C' τ θ x‖} ∩
      {x | formula C' (oldHost a) P (placedRadius a) η x ≠ oldMap h41 G pin x}) := by
  let U := B7SpliceRank.patch C' η τ θ ∩ {x | P.b < ‖B7SpliceRank.rawNormal C' τ θ x‖}
  have hU : IsOpen U :=
    (((B7SpliceRank.continuousOn_rawNormal C' τ θ).mono inter_subset_right).norm).isOpen_inter_preimage
      (B7SpliceRank.patch_open C' η τ θ) (isOpen_lt continuous_const continuous_id)
  have hF : ContinuousOn (formula C' (oldHost a) P (placedRadius a) η) U :=
    (B7SectorSplice.formula_continuousOn C' (oldHost a) F).mono (fun _ hx => hx.1.1)
  have hpair := hF.prodMk (oldMap h41 G pin).continuous.continuousOn
  exact hpair.isOpen_inter_preimage hU ((isClosed_eq continuous_fst continuous_snd).isOpen_compl)

end Poincare4D.B7OffSeam
