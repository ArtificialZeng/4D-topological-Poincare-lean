import R10FFramingReturnR44

/-!
T4 (Part 3): Separate package-level Whitney framing certificate `H4WhitneyFramingCert`
indexed by `Ho : R10F.H4R4.H4Output Pk.toR3` (exact `FOR_ROW10.md` form), plus a
non-vacuous concrete model instantiation on `ℂ × ℂ`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace Poincare4D.R10F.R44

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45
open FiniteBranchingPlumbingTower ReferenceWhitneyIsotopy

section PackageCertificate

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : R10F.H4R4.H4Output Pk.toR3)

/-- Fixed target boundary phase reads on the B-minus and X returns of `Ho`,
matching `FOR_ROW10.md`'s `H4BoundaryPhaseReads`. -/
structure H4BoundaryPhaseReads
    (gB : ∀ i j, C(disk (2 * rootR ((Pk.toR3.T.Bconstructed (i + 1)).tree j)), Pk.toR3.T.N (i + 1) 7))
    (gX : ∀ i j, C(disk (2 * rootR ((Pk.toR3.X.XT i).tree j)), Pk.toR3.T.M2 i)) where
  b : ∀ i j, RelativePhaseRead _ _ (Ho.Hm.chosen i j).returned.chart (gB i j)
    (range ((Pk.toR3.a.bsys (i + 1)).d ((Pk.toR3.a.bsys (i + 1)).cover.pair j).k))
    (range ((Pk.toR3.a.bsys (i + 1)).a ((Pk.toR3.a.bsys (i + 1)).cover.pair j).j))
  x : ∀ i j, RelativePhaseRead _ _ (Ho.H.Xchosen i j).returned.chart (gX i j)
    (range (Pk.toR3.N.descending i (Pk.toR3.X.pair i j).k))
    (range (ascending Pk.toR3.T i (Pk.toR3.X.pair i j).a))

/-- Exact body requested by `FOR_ROW10.md`: vanishing defect on every B-minus
and X returned handle for the fixed reads `M`. -/
def H4WhitneyFramingLeaf
    {gB : ∀ i j, C(disk (2 * rootR ((Pk.toR3.T.Bconstructed (i + 1)).tree j)), Pk.toR3.T.N (i + 1) 7)}
    {gX : ∀ i j, C(disk (2 * rootR ((Pk.toR3.X.XT i).tree j)), Pk.toR3.T.M2 i)}
    (M : H4BoundaryPhaseReads Pk Ho gB gX) : Prop :=
  (∀ i j, (M.b i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0) ∧
  (∀ i j, (M.x i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0)

/-- Separate framing certificate record indexed by the existing `H4Output`,
carrying `whitneyFraming : H4WhitneyFramingLeaf Pk Ho M` as decided by the lead. -/
structure H4WhitneyFramingCert
    {gB : ∀ i j, C(disk (2 * rootR ((Pk.toR3.T.Bconstructed (i + 1)).tree j)), Pk.toR3.T.N (i + 1) 7)}
    {gX : ∀ i j, C(disk (2 * rootR ((Pk.toR3.X.XT i).tree j)), Pk.toR3.T.M2 i)}
    (M : H4BoundaryPhaseReads Pk Ho gB gX) where
  whitneyFraming : H4WhitneyFramingLeaf Pk Ho M

/-- Package-level preservation: source-tower attaching-framing certificates with
vanishing defect transported along the same-track return tubes of `Ho` yield
`H4WhitneyFramingCert Pk Ho M` for the fixed reads `M`. -/
theorem h4WhitneyFramingCert_of_source_towers
    {gB : ∀ i j, C(disk (2 * rootR ((Pk.toR3.T.Bconstructed (i + 1)).tree j)), Pk.toR3.T.N (i + 1) 7)}
    {gX : ∀ i j, C(disk (2 * rootR ((Pk.toR3.X.XT i).tree j)), Pk.toR3.T.M2 i)}
    (M : H4BoundaryPhaseReads Pk Ho gB gX)
    (hB : ∀ i j, ∃ (g₀ : C(disk (2 * rootR ((Pk.toR3.T.Bconstructed (i + 1)).tree j)), _))
      (D₀ A₀ : Set _)
      (K₀ : SourceTowerFramingRead (Pk.toR3.d.base.minusRequest i j).sourceFrame
        (Pk.toR3.d.base.minusRequest i j).radius (Pk.toR3.d.base.minusRequest i j).radius_ok g₀ D₀ A₀),
      K₀.defect = 0 ∧ SameTrackFramingTransport (Ho.Hm.chosen i j) K₀ (M.b i j))
    (hX : ∀ i j, ∃ (g₀ : C(disk (2 * rootR ((Pk.toR3.X.XT i).tree j)), _))
      (D₀ A₀ : Set _)
      (K₀ : SourceTowerFramingRead (Pk.toR3.J.Xrequest i j).sourceFrame
        (Pk.toR3.J.Xrequest i j).radius (Pk.toR3.J.Xrequest i j).radius_ok g₀ D₀ A₀),
      K₀.defect = 0 ∧ SameTrackFramingTransport (Ho.H.Xchosen i j) K₀ (M.x i j)) :
    H4WhitneyFramingCert Pk Ho M :=
  ⟨⟨fun i j => by
      obtain ⟨_, _, _, K₀, h0, hT⟩ := hB i j
      exact same_track_preserves_defect_zero (Ho.Hm.chosen i j) K₀ (M.b i j) hT h0,
    fun i j => by
      obtain ⟨_, _, _, K₀, h0, hT⟩ := hX i j
      exact same_track_preserves_defect_zero (Ho.H.Xchosen i j) K₀ (M.x i j) hT h0⟩⟩

end PackageCertificate

section NonVacuity

private abbrev R0 : ℝ := 1 / 2
private theorem r0_pos : (0 : ℝ) < R0 := by norm_num [R0]

/-- Non-vacuous concrete model on `ℂ × ℂ`: an explicit untwisted `RelativePhaseRead`
has `defect = 0` and satisfies `RelativeGaugeExtension`. -/
theorem relativePhaseRead_nonvacuous_defect_zero :
    let ret : C(disk R0 × disk R0, ℂ × ℂ) :=
      ⟨fun x => (x.1.val, x.2.val), continuous_subtype_val.prodMap continuous_subtype_val⟩
    let g : C(disk (2 * R0), ℂ × ℂ) :=
      ⟨fun z => (z.val, 0), continuous_subtype_val.prodMk continuous_const⟩
    ∃ (D A : Set (ℂ × ℂ)) (K : RelativePhaseRead R0 R0 ret g D A),
      K.defect r0_pos = 0 ∧ RelativeGaugeExtension r0_pos K.seamGauge K.outerGauge := by
  intro ret g
  let e : (ℂ × ℂ) ≃ₜ Standard :=
    { toFun := fun p i =>
        match i with
        | ⟨0, _⟩ => p.1.re
        | ⟨1, _⟩ => p.1.im
        | ⟨2, _⟩ => p.2.re
        | ⟨3, _⟩ => p.2.im
      invFun := fun v =>
        (Complex.equivRealProdCLM.symm (v 0, v 1), Complex.equivRealProdCLM.symm (v 2, v 3))
      left_inv := fun ⟨z, w⟩ => by
        apply Prod.ext
        · exact Complex.equivRealProdCLM.symm_apply_apply z
        · exact Complex.equivRealProdCLM.symm_apply_apply w
      right_inv := fun v => by
        funext i; fin_cases i
        · exact congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply (v 0, v 1))
        · exact congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply (v 0, v 1))
        · exact congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply (v 2, v 3))
        · exact congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply (v 2, v 3))
      continuous_toFun := continuous_pi fun i => by
        fin_cases i
        · exact Complex.continuous_re.comp continuous_fst
        · exact Complex.continuous_im.comp continuous_fst
        · exact Complex.continuous_re.comp continuous_snd
        · exact Complex.continuous_im.comp continuous_snd
      continuous_invFun :=
        (Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_apply 0).prodMk (continuous_apply 1))).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_apply 2).prodMk (continuous_apply 3))) }
  let outer : OuterWhitneyRay R0 R0 g (e ⁻¹' modelD) (e ⁻¹' modelA) :=
    { reference := e.toOpenPartialHomeomorph
      collar := e.symm.toOpenPartialHomeomorph
      center_domain := fun _ => ⟨mem_univ _, mem_univ _⟩
      center_read := fun z => e.symm_apply_apply (2 * z.val, 0)
      sample_domain := fun _ => ⟨mem_univ _, mem_univ _⟩
      sample_normal := fun _ => by
        constructor
        · change (normalProbe R0).re = R0 / 2; simp [normalProbe]
        · change (normalProbe R0).im = 0; simp [normalProbe]
      d_read := fun x _ => by change e (e.symm x) ∈ modelD ↔ x ∈ modelD; rw [e.apply_symm_apply]
      a_read := fun x _ => by change e (e.symm x) ∈ modelA ↔ x ∈ modelA; rw [e.apply_symm_apply] }
  have hprobe : normalProbe R0 ≠ 0 := by norm_num [normalProbe, R0]
  have hsamp (z : GaugeCircle R0) : outer.sample z = (2 * z.val, normalProbe R0) :=
    e.symm_apply_apply _
  let K : RelativePhaseRead R0 R0 ret g (e ⁻¹' modelD) (e ⁻¹' modelA) :=
    { radius_pos := r0_pos
      outer := outer
      tube := OpenPartialHomeomorph.refl _
      center_read := fun _ => ⟨mem_univ _, rfl⟩
      seam_in := fun _ => mem_univ _
      outer_in := fun _ => mem_univ _
      seam_base := fun _ => rfl
      outer_base := fun z => congrArg Prod.fst (hsamp z)
      seam_nonzero := fun _ => hprobe
      outer_nonzero := fun z => by
        change (outer.sample z).2 ≠ 0; rw [hsamp]; exact hprobe }
  have h0 : K.defect r0_pos = 0 := by
    have heq : K.outerGauge = K.seamGauge := by
      apply ContinuousMap.ext; intro z; apply Subtype.ext
      change (outer.sample z).2 / ((‖(outer.sample z).2‖ : ℝ) : ℂ) =
        normalProbe R0 / ((‖normalProbe R0‖ : ℝ) : ℂ)
      rw [hsamp]
    unfold RelativePhaseRead.defect; rw [heq, sub_self]
  exact ⟨e ⁻¹' modelD, e ⁻¹' modelA, K, h0, (K.defect_zero_iff_extensions r0_pos).mp h0⟩

end NonVacuity

end Poincare4D.R10F.R44
