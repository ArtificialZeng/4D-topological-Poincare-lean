import GPLOriginalInwardTorusStrip

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Thm51Rows34
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (normalRadius portRadius Plane)
open BoundaryPeriodicLocal (epsilon phaseConstant)
open BoundaryPeriodicFamily (width)

-- The closed local patch only meets the outside piece at port radius.
private theorem torusPatch_not_port (negative : Bool) (u w : S1)
    (p : GlobalSelfPlumbing.Ports) :
    torusPatch negative (u,w) ≠ GlobalSelfPlumbing.localPorts negative p := by
  intro he
  have h := congrArg (KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius)) he
  rw [torusPatch_realization, GlobalPlumbingCore.localPorts_realization] at h
  have hp := mem_sphere_zero_iff_norm.mp p.2.1.property
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hw := mem_sphere_zero_iff_norm.mp w.property
  cases hb : p.1
  · have hh := congrArg (fun q : ℂ × ℂ => ‖q.1‖) h
    simp only [hb, Bool.false_eq_true, ite_false] at hh
    change ‖normalRadius • (u : ℂ)‖ = ‖(p.2.1 : ℂ)‖ at hh
    rw [norm_smul, hu, mul_one, hp] at hh
    norm_num [normalRadius, portRadius] at hh
  · have hh := congrArg (fun q : ℂ × ℂ => ‖q.2‖) h
    simp only [hb, ite_true, KinkyPlumbing.signedSwap_apply] at hh
    change ‖ThreeStageMeridian.faceRadius • (w : ℂ)‖ =
      ‖KinkyPlumbing.planeTwist negative (p.2.1 : ℂ)‖ at hh
    rw [KinkyPlumbing.norm_planeTwist, norm_smul, hw, mul_one, hp] at hh
    norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius] at hh

theorem row3Rim_not_blockOutside {n : ℕ} (s : Fin n → Bool) (k : Fin n) (u w : S1) :
    FiniteKinkPlumbing.localInclusion s k (torusPatch (s k) (u,w)) ∉
      range (FiniteKinkPlumbing.outsideInclusion s) := by
  rintro ⟨p,h⟩
  obtain ⟨a,ha,_⟩ := (FiniteKinkPlumbing.locals_eq_outside_iff s
    ⟨k,torusPatch (s k) (u,w)⟩ p).mp h.symm
  rcases a with ⟨⟨j,b⟩,q⟩
  have hj : j = k := congrArg Sigma.fst ha
  subst j
  exact torusPatch_not_port (s k) u w (b,q) (eq_of_heq (Sigma.mk.inj ha).2).symm

private theorem rim_not_oldOutside (negative : Bool) (u w : S1)
    (p : GlobalSelfPlumbing.Outside) :
    GlobalSelfPlumbing.localInclusion negative (torusPatch negative (u,w)) ≠
      GlobalSelfPlumbing.outsideInclusion negative p := by
  intro h
  obtain ⟨a,ha,_⟩ := adjunction_cell_eq_lower_iff
    (GlobalSelfPlumbing.localPorts negative) GlobalSelfPlumbing.outsidePorts
    GlobalSelfPlumbing.injective_outsidePorts _ _ |>.mp h
  exact torusPatch_not_port negative u w a ha.symm

private def rimPhase (negative : Bool) (a b : ℝ) : S1 :=
  Circle.exp (b + epsilon negative * a - phaseConstant negative)

private theorem rimPhase_eq (negative : Bool) (a b a' b' : ℝ)
    (ha : Circle.exp a = Circle.exp a') (hb : Circle.exp b = Circle.exp b') :
    rimPhase negative a b = rimPhase negative a' b' := by
  cases negative
  · simp only [rimPhase, epsilon, phaseConstant, Bool.false_eq_true, ite_false,
      one_mul, sub_eq_add_neg, Circle.exp_add, ha, hb]; rfl
  · simp only [rimPhase, epsilon, phaseConstant, ite_true, neg_one_mul, sub_zero,
      Circle.exp_add, Circle.exp_neg, ha, hb]; rfl

private theorem rimPhase_local (negative : Bool) (p : BoundaryPeriodicLocal.Coordinates) :
    rimPhase negative (BoundaryPeriodicLocal.localCoordinates negative p).2.1
      (BoundaryPeriodicLocal.localCoordinates negative p).2.2 = Circle.exp p.2.2 := by
  unfold rimPhase
  congr 1
  cases negative <;>
    simp [BoundaryPeriodicLocal.localCoordinates, BoundaryPeriodicLocal.angleHomeomorph,
      BoundaryPeriodicLocal.liftedBaseHomeomorph, BoundaryPeriodicLocal.angleMap,
      epsilon, phaseConstant] <;> ring

private theorem rimPhase_misses_local (negative : Bool) (a b : ℝ)
    (hphase : rimPhase negative a b = Circle.exp Real.pi) (t : unitInterval)
    (q : BoundaryPeriodicFamily.Transverse) (hv : |q.2| < width) :
    GlobalSelfPlumbing.localInclusion negative (torusPatch negative (Circle.exp a,Circle.exp b)) ≠
      (BoundaryPeriodicFamily.localFamily negative (t,q) : GlobalSelfPlumbing.Space negative) := by
  intro he
  let p : BoundaryPeriodicLocal.Coordinates := (BoundaryPeriodicLocal.longitudinal negative t,q.1,q.2)
  let p' := BoundaryPeriodicLocal.localCoordinates negative p
  have hp : p'.1 ∈ Icc (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap :=
    BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
      (BoundaryPeriodicLocal.longitudinal_mem negative t)
      (abs_lt.mpr (BoundaryPeriodicFamily.localTransverse q).1.property)
  change GlobalSelfPlumbing.localInclusion negative (torusPatch negative _) =
    GlobalSelfPlumbing.localInclusion negative (GlobalPlumbingBoundaryLoop.localBoundaryPoint
      negative (BoundaryPeriodicLocal.physicalPoint p' hp)) at he
  have hr := congrArg (KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius))
    ((GlobalSelfPlumbing.isClosedEmbedding_localInclusion negative).injective he)
  rw [torusPatch_realization] at hr
  have heq : (normalRadius • (Circle.exp a : ℂ), ThreeStageMeridian.faceRadius • (Circle.exp b : ℂ)) =
      BoundaryPeriodicLocal.polarMap p' := by
    refine hr.trans ?_
    exact congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)
  have hb := BoundaryPeriodicLocal.closed_radii hp
  have hpos₁ : 0 < LocalPlumbingBoundary.firstRadius normalRadius p'.1 :=
    (by norm_num [normalRadius] : 0 < normalRadius).trans_le hb.1
  have hpos₂ : 0 < LocalPlumbingBoundary.secondRadius normalRadius p'.1 :=
    (by norm_num [normalRadius] : 0 < normalRadius).trans_le hb.2.1
  have hnorm₁ := congrArg (fun v : ℂ × ℂ => ‖v.1‖) heq
  have hnorm₂ := congrArg (fun v : ℂ × ℂ => ‖v.2‖) heq
  change ‖normalRadius • (Circle.exp a : ℂ)‖ =
    ‖LocalPlumbingBoundary.firstRadius normalRadius p'.1 • (Circle.exp p'.2.1 : ℂ)‖ at hnorm₁
  change ‖ThreeStageMeridian.faceRadius • (Circle.exp b : ℂ)‖ =
    ‖LocalPlumbingBoundary.secondRadius normalRadius p'.1 • (Circle.exp p'.2.2 : ℂ)‖ at hnorm₂
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg (by norm_num [normalRadius]), Real.norm_of_nonneg hpos₁.le] at hnorm₁
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg (by norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap,
      normalRadius, portRadius]), Real.norm_of_nonneg hpos₂.le] at hnorm₂
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  change normalRadius • (Circle.exp a : ℂ) =
    LocalPlumbingBoundary.firstRadius normalRadius p'.1 • (Circle.exp p'.2.1 : ℂ) at h₁
  change ThreeStageMeridian.faceRadius • (Circle.exp b : ℂ) =
    LocalPlumbingBoundary.secondRadius normalRadius p'.1 • (Circle.exp p'.2.2 : ℂ) at h₂
  rw [← hnorm₁] at h₁
  rw [← hnorm₂] at h₂
  have ha : Circle.exp a = Circle.exp p'.2.1 :=
    Subtype.ext ((smul_right_injective ℂ (by norm_num [normalRadius] : normalRadius ≠ 0)) h₁)
  have hbb : Circle.exp b = Circle.exp p'.2.2 :=
    Subtype.ext ((smul_right_injective ℂ (by norm_num [ThreeStageMeridian.faceRadius,
      BoundaryPeriodicLocal.gap, normalRadius, portRadius] : ThreeStageMeridian.faceRadius ≠ 0)) h₂)
  have hvπ : Circle.exp q.2 = Circle.exp Real.pi :=
    (rimPhase_local negative p).symm.trans ((rimPhase_eq negative a b _ _ ha hbb).symm.trans hphase)
  have hev := congrArg (fun u : S1 => (u : ℂ).re) hvπ
  change (Circle.exp q.2 : ℂ).re = (Circle.exp Real.pi : ℂ).re at hev
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I] at hev
  have hd : |q.2| < Real.pi / 2 :=
    hv.trans (lt_of_le_of_lt (min_le_left _ _) (by
      norm_num [BoundaryPeriodicLocal.gap, portRadius, normalRadius]
      linarith [Real.one_le_pi_div_two]))
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp hd)
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hev
  linarith

/-- At every fixed second phase there is a marked first phase missed by
every outgoing tube in the actual finite kink block, for either sign. -/
theorem row3Rim_exists_misses_attach {n : ℕ} (s : Fin n → Bool) (k : Fin n) (w : S1) :
    ∃ u : S1, ∀ (count : Fin n → ℕ) (j : Fin n),
      FiniteKinkPlumbing.localInclusion s k (torusPatch (s k) (u,w)) ∉
        range (CoreFramedTubeBridge.explicitAttachMap s count j) := by
  obtain ⟨b,rfl⟩ := Circle.exp_surjective w
  let a := epsilon (s k) * (Real.pi + phaseConstant (s k) - b)
  have hphase : rimPhase (s k) a b = Circle.exp Real.pi := by
    unfold rimPhase a
    congr 1
    cases s k <;> simp [epsilon, phaseConstant]
  refine ⟨Circle.exp a, ?_⟩
  intro count j
  rintro ⟨v,he⟩
  let A := FiniteOuterCoordinates.torusCoordinates (count j)
    (ExplicitFiniteGeneratorTubes.radius s j) (ExplicitFiniteGeneratorTubes.radius_pos s j) v
  let L := DifferentialGeometry.Topology.adjunctionCell
    (FiniteKinkPlumbing.localPorts s) FiniteKinkGeneratorTubes.commonPort
      ⟨k,torusPatch (s k) (Circle.exp a,Circle.exp b)⟩
  have hL : ExplicitFiniteGeneratorTubes.coordinateLift s j A = L := by
    apply (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap s).injective
    rw [FiniteKinkGeneratorTubes.actualMap_local]
    exact he
  have hread := CoreFramedTubeBridge.explicitAttachMap_periodic_coordinates s count j v
  change FiniteKinkGeneratorTubes.oldMap s (ExplicitFiniteGeneratorTubes.coordinateLift s j A) =
    ⟨j,(BoundaryPeriodicFamily.periodicFamily (s j)
      (A.1,ExplicitFiniteGeneratorTubes.transverseCoordinates s j A.2) :
        GlobalSelfPlumbing.Space (s j))⟩ at hread
  rw [hL, FiniteKinkGeneratorTubes.oldMap_local] at hread
  have hj : j = k := (congrArg Sigma.fst hread).symm
  subst j
  let q := ExplicitFiniteGeneratorTubes.transverseCoordinates s k A.2
  have hv : |q.2| < width :=
    (Complex.abs_im_le_norm _).trans_lt ((mem_closedBall_zero_iff.mp A.2.property).trans_lt
      (ExplicitFiniteGeneratorTubes.radius_lt_width s k))
  have hrep := eq_of_heq (Sigma.mk.inj hread).2
  change GlobalSelfPlumbing.localInclusion (s k) (torusPatch (s k) (Circle.exp a,Circle.exp b)) =
    (BoundaryPeriodicFamily.periodicFamily (s k) (A.1,q) : GlobalSelfPlumbing.Space (s k)) at hrep
  obtain ⟨t,ht⟩ := unitInterval_to_loopCircle_surjective A.1
  rw [← ht, BoundaryPeriodicFamily.periodicFamily_interval] at hrep
  simp only [ParametricCirclePasting.closedPath, Path.trans_apply] at hrep
  split_ifs at hrep
  · exact rimPhase_misses_local (s k) a b hphase _ q hv hrep
  · exact rim_not_oldOutside (s k) (Circle.exp a) (Circle.exp b) _ hrep

end Poincare4D.Thm51Rows34
