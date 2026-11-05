import ResidualDeepCapLegsLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualTwoCapCompressionSphere
open DifferentialGeometry.Topology (CellBoundary)
open ActualCapCoordHemisphereIdentification
  (disk lowerHomeomorph upperHomeomorph lowerHomeomorph_inverse_coordinate
    upperHomeomorph_inverse_coordinate)

/-- The same convex disk segment lifts to the two original caps. Its
upper lift is reversed, and the two physical traces read the same old cap. -/
theorem actual_residual_deep_cap_legs : residualDeepCapLegsTarget := by
  intro T hT i
  let := lChartedSpace (ieFamily T i)
  let := lIsManifold (ieFamily T i)
  intro k β d κ δ a b c hκ _hκR hκsmall _hδ _hδπ hP hcol S0 hS0 x hx
  let r : ℝ := 1-κ/2
  let qL := fun z : disk => (lowerHomeomorph.symm z).val
  let qU := fun z : disk => (upperHomeomorph.symm z).val
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨α,hα⟩ : ∃ α : Circle, x.val=‖x.val‖ • (α:ℂ) := by
    by_cases hzero : x.val=0
    · exact ⟨1,by simp [hzero]⟩
    · refine ⟨TorusNeighborhood.unitDir x.val hzero, ?_⟩
      change x.val=‖x.val‖ • (x.val / (‖x.val‖:ℂ))
      rw [Complex.real_smul, mul_comm,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzero))]
  have hznorm : ‖r • (α:ℂ)‖=r := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
  let z : disk := ⟨r • (α:ℂ), mem_closedBall_zero_iff.mpr (hznorm.trans_le hr1.le)⟩
  have hz : ‖z.val‖≤r := hznorm.le
  have hab : a<b := hP.2.1
  have hb : 0<b := hP.1.trans hab
  have hbh : b<1/2 := hP.2.2.1
  have hGap {u : disk} (hu : ‖u.val‖≤r) : κ/2≤|‖u.val‖-1| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hu.trans hr1.le))]
    dsimp [r] at hu
    linarith
  have hLower (u : disk) (hu : ‖u.val‖≤r) : S0 (qL u)=d u.val := by
    have hp : CompressionSphere.sh (qL u)≤ -(1/2:ℝ) := (lowerHomeomorph.symm u).property
    rw [hS0, twoLiftCompressionMap, ite_eq_left (show CompressionSphere.sh (qL u)≤0 by linarith),
      roundedCompression_lower_mark c d κ δ β hab hb (qL u) (by linarith),
      show CompressionSphere.capCoord (qL u)=u.val from lowerHomeomorph_inverse_coordinate u]
    exact jointCap_fixed c hκ β d hcol (hGap hu)
  have hUpper (u : disk) (hu : ‖u.val‖≤r) : S0 (qU u)=d u.val := by
    have hp : (1/2:ℝ)≤CompressionSphere.sh (qU u) := (upperHomeomorph.symm u).property
    have hbq : b≤CompressionSphere.sh (qU u) := by linarith
    rw [hS0, twoLiftCompressionMap, ite_eq_right (show ¬CompressionSphere.sh (qU u)≤0 by linarith),
      roundedCompressionMap, phaseClock_high δ hb hbq,
      radialProfile_outer hab (hbq.trans (le_abs_self _))]
    change jointCap c d κ β (2*Real.pi-δ-2*Real.pi,CompressionSphere.capCoord (qU u))=d u.val
    rw [show CompressionSphere.capCoord (qU u)=u.val from upperHomeomorph_inverse_coordinate u]
    exact jointCap_fixed c hκ β d hcol (hGap hu)
  let F : I → ℂ := fun t => (1-(t:ℝ)) • x.val+(t:ℝ) • z.val
  have hF (t : I) : ‖F t‖≤r := by
    apply mem_closedBall_zero_iff.mp
    have hmem := (convex_closedBall (0:ℂ) r).segment_subset
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hz)
      (lineMap_mem_segment ℝ x.val z.val t.property)
    simpa only [AffineMap.lineMap_apply_module, F] using hmem
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  let D : Path x z :=
    { toFun := fun t => ⟨F t,mem_closedBall_zero_iff.mpr ((hF t).trans hr1.le)⟩
      continuous_toFun := hFcont.subtype_mk _
      source' := Subtype.ext (by simp [F])
      target' := Subtype.ext (by simp [F]) }
  have hReverse (t : I) : (D.symm t).val=(t:ℝ) • x.val+(1-(t:ℝ)) • z.val := by
    change (1-(σ t:ℝ)) • x.val+(σ t:ℝ) • z.val = _
    rw [unitInterval.coe_symm_eq, sub_sub_cancel]
  let L : Path (qL x) (qL z) := D.map (continuous_subtype_val.comp lowerHomeomorph.symm.continuous)
  let U : Path (qU z) (qU x) := D.symm.map (continuous_subtype_val.comp upperHomeomorph.symm.continuous)
  refine ⟨α,hα,z,rfl,D,L,U,(fun _=>rfl),(fun _=>⟨rfl,rfl⟩),?_,?_,
    hLower x hx,hLower z hz,hUpper z hz,hUpper x hx⟩
  · intro t
    exact hLower (D t) (hF t)
  · intro t
    exact (hUpper (D.symm t) (hF (σ t))).trans (congrArg d (hReverse t))

theorem actual_residual_deep_cap_legs_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (i : Vertex T 1),
    letI := lChartedSpace (ieFamily T i)
    letI := lIsManifold (ieFamily T i)
    ∀ (k : Fin (T.kinkCount 1 i)) (β : Circle) (d : ℂ → ieSet T i)
      (κ δ a b : ℝ),
      let c := ieMarkedChart T i hT k
      0<κ → κ<TorusNeighborhood.collarWidth/2 → κ<1/4 →
      0<δ → δ<Real.pi/4 → fixedProfileFacts κ δ a b →
      (∀ z : ℂ, |‖z‖-1|<κ → d z=c (z,(β:ℂ))) →
      ∀ (S0 : C(CellBoundary 3,ieSet T i)),
        (∀ p, S0 p=twoLiftCompressionMap c d κ β (phaseClock δ b) (radialProfile a b) p) →
        ∀ x : ActualCapCoordHemisphereIdentification.disk, ‖x.val‖≤1-κ/2 →
          let r := 1-κ/2
          let qL := fun z : ActualCapCoordHemisphereIdentification.disk =>
            (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm z).val
          let qU := fun z : ActualCapCoordHemisphereIdentification.disk =>
            (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm z).val
          ∃ α : Circle, x.val=‖x.val‖ • (α:ℂ) ∧
            ∃ z : ActualCapCoordHemisphereIdentification.disk, z.val=r • (α:ℂ) ∧
              ∃ (D : Path x z) (L : Path (qL x) (qL z)) (U : Path (qU z) (qU x)),
                (∀ t, (D t).val=(1-(t:ℝ)) • x.val+(t:ℝ) • z.val) ∧
                (∀ t, L t=qL (D t) ∧ U t=qU (D.symm t)) ∧
                (∀ t, S0 (L t)=d ((1-(t:ℝ)) • x.val+(t:ℝ) • z.val)) ∧
                (∀ t, S0 (U t)=d ((t:ℝ) • x.val+(1-(t:ℝ)) • z.val)) ∧
                S0 (qL x)=d x.val ∧ S0 (qL z)=d z.val ∧
                S0 (qU z)=d z.val ∧ S0 (qU x)=d x.val :=
  residualDeepCapLegs_contract_iff.mp actual_residual_deep_cap_legs

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_deep_cap_legs
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_deep_cap_legs_literal
