import Poincare4D.StandardSliceCut

/-! A genuine Euclidean closed four-ball for the entire independent cut-space.
The same chosen ball coordinates transport both whole feet and the complete
reference tube to its actual boundary sphere; no standard-placement premise
is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardSliceCut
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology StandardDottedComplement

abbrev E4 := StandardKirbyReference.E4

/-- Ordered Euclidean coordinates: cut time followed by all radial-body
three-ball coordinates. -/
def productCoordinates : (ℝ × E3) ≃ₜ E4 where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2)
  invFun q := (q 0, WithLp.toLp 2 (Fin.tail q))
  left_inv p := by
    apply Prod.ext rfl
    ext i
    rfl
  right_inv q := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  continuous_toFun := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    · apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      exact continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous

def productLinearMap : (ℝ × E3) →ₗ[ℝ] E4 where
  toFun := productCoordinates
  map_add' p q := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  map_smul' a p := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def cylinder : Set (ℝ × E3) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E3) 1

def euclideanCylinder : Set E4 := productCoordinates '' cylinder

theorem convex_euclideanCylinder : Convex ℝ euclideanCylinder :=
  ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : E3) 1)).linear_image productLinearMap

theorem isCompact_euclideanCylinder : IsCompact euclideanCylinder :=
  (isCompact_Icc.prod (isCompact_closedBall (0 : E3) 1)).image productCoordinates.continuous

theorem interior_euclideanCylinder_nonempty : (interior euclideanCylinder).Nonempty := by
  have hp : ((1 / 2 : ℝ), (0 : E3)) ∈ interior cylinder := by
    rw [cylinder, interior_prod_eq, interior_Icc,
      interior_closedBall (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num
  refine ⟨productCoordinates ((1 / 2 : ℝ), (0 : E3)), ?_⟩
  exact (productCoordinates.image_interior cylinder).subset ⟨_, hp, rfl⟩

theorem exists_cylinder_straightening : ∃ H : E4 ≃ₜ E4,
    H '' euclideanCylinder = closedBall 0 1 ∧
      H '' frontier euclideanCylinder = sphere 0 1 := by
  obtain ⟨H, _, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_euclideanCylinder interior_euclideanCylinder_nonempty
    isCompact_euclideanCylinder.isBounded
  exact ⟨H, isCompact_euclideanCylinder.isClosed.closure_eq ▸ hc, hf⟩

def cylinderStraightening : E4 ≃ₜ E4 := exists_cylinder_straightening.choose

theorem cylinderStraightening_spec :
    cylinderStraightening '' euclideanCylinder = closedBall 0 1 ∧
      cylinderStraightening '' frontier euclideanCylinder = sphere 0 1 :=
  exists_cylinder_straightening.choose_spec

/-- The whole original cut-space is the actual compact cylinder in E4. -/
def cutProductCoordinates {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    CutSpace ε ≃ₜ cylinder :=
  ((Homeomorph.refl I).prodCongr (radialBodyBall hε hε1)).trans
    (Homeomorph.Set.prod (Icc (0 : ℝ) 1) (closedBall (0 : E3) 1)).symm

/-- A true closed Euclidean four-ball, constructed from the actual cut-space. -/
def ballCoordinates {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    CutSpace ε ≃ₜ closedBall (0 : E4) 1 :=
  ((cutProductCoordinates hε hε1).trans (productCoordinates.image cylinder)).trans
    ((cylinderStraightening.image euclideanCylinder).trans
      (Homeomorph.setCongr cylinderStraightening_spec.1))

@[simp] theorem ballCoordinates_value {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (p : CutSpace ε) : (ballCoordinates hε hε1 p : E4) =
      cylinderStraightening (productCoordinates
        ((p.1 : ℝ), (radialBodyBall hε hε1 p.2 : E3))) := rfl

/-- Direct coordinate test for the actual compact cylinder boundary. -/
theorem cylinder_mem_frontier (t : I) (b : closedBall (0 : E3) 1)
    (h : t = 0 ∨ t = 1 ∨ ‖(b : E3)‖ = 1) :
    ((t : ℝ), (b : E3)) ∈ frontier cylinder := by
  have hc : IsClosed cylinder := isClosed_Icc.prod isClosed_closedBall
  rw [hc.frontier_eq]
  refine ⟨⟨t.property, b.property⟩, ?_⟩
  intro hi
  rw [cylinder, interior_prod_eq, interior_Icc,
    interior_closedBall (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] at hi
  rcases h with h | h | h
  · subst t
    norm_num at hi
  · subst t
    norm_num at hi
  · have hn := mem_ball_zero_iff.mp hi.2
    exact hn.ne h

/-- Every actual endpoint or radial-boundary point goes to the same Euclidean
boundary sphere under the selected whole-ball coordinates. -/
theorem ballCoordinates_mem_sphere {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (p : CutSpace ε)
    (h : p.1 = 0 ∨ p.1 = 1 ∨ ‖(radialBodyBall hε hε1 p.2 : E3)‖ = 1) :
    (ballCoordinates hε hε1 p : E4) ∈ sphere (0 : E4) 1 := by
  rw [ballCoordinates_value, ← cylinderStraightening_spec.2]
  apply mem_image_of_mem
  change productCoordinates _ ∈ frontier (productCoordinates '' cylinder)
  rw [← productCoordinates.image_frontier cylinder]
  exact mem_image_of_mem _ (cylinder_mem_frontier p.1 (radialBodyBall hε hε1 p.2) h)

/-- The complete tube radial disk is on the actual cap frontier, including
its closed transverse edge. -/
theorem tubeBody_ball_mem_sphere {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hsmall : ε ^ 2 + r ^ 2 ≤ 1)
    (w : closedBall (0 : ℂ) r) :
    (radialBodyBall hε hε1 (tubeBody hε hr hr1 hsmall w) : E3) ∈ sphere (0 : E3) 1 := by
  let b := tubeBody hε hr hr1 hsmall w
  let q := CocoreBall.linearCoordinates b.val
  have hqcap : q ∈ cap ε := by
    rw [← image_radialBody]
    exact ⟨b.val, b.property, rfl⟩
  have hw : (w : ℂ) ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.property).trans_lt hr1)
  have hqn : ‖q‖ = 1 := by
    have hq : q = CocoreBall.linearCoordinates (StandardKirbyReference.height w, (w : ℂ)) := by
      change CocoreBall.linearCoordinates (tubeBody hε hr hr1 hsmall w).val = _
      rw [tubeBody_value]
    have hn := CocoreBall.norm_linearCoordinates_sq (StandardKirbyReference.height w, (w : ℂ))
    rw [StandardKirbyReference.height_sq hw] at hn
    rw [← hq] at hn
    change ‖q‖ ^ 2 = 1 - ‖(w : ℂ)‖ ^ 2 + ‖(w : ℂ)‖ ^ 2 at hn
    nlinarith [norm_nonneg q]
  have hqfront : q ∈ frontier (cap ε) := by
    rw [(isClosed_cap ε).frontier_eq]
    refine ⟨hqcap, ?_⟩
    intro hi
    have hb := interior_mono (inter_subset_left : cap ε ⊆ closedBall (0 : E3) 1) hi
    rw [interior_closedBall (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] at hb
    exact (mem_ball_zero_iff.mp hb).ne hqn
  change capStraightening hε hε1 q ∈ sphere (0 : E3) 1
  rw [← (exists_cap_straightening hε hε1).choose_spec.2.2]
  exact mem_image_of_mem _ hqfront

def ballFeet {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (b : Bool) :
    C(radialBody ε, closedBall (0 : E4) 1) :=
  (⟨ballCoordinates hε hε1, (ballCoordinates hε hε1).continuous⟩ :
    C(CutSpace ε, closedBall (0 : E4) 1)).comp (feet ε b)

theorem isClosedEmbedding_ballFeet {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (b : Bool) :
    IsClosedEmbedding (ballFeet hε hε1 b) :=
  (ballCoordinates hε hε1).isClosedEmbedding.comp (isClosedEmbedding_feet ε b)

theorem ballFeet_mem_sphere {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (b : Bool)
    (p : radialBody ε) : (ballFeet hε hε1 b p : E4) ∈ sphere (0 : E4) 1 := by
  apply ballCoordinates_mem_sphere
  cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

def ballTube {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) : C(I × closedBall (0 : ℂ) r, closedBall (0 : E4) 1) :=
  (⟨ballCoordinates hε hε1, (ballCoordinates hε hε1).continuous⟩ :
    C(CutSpace ε, closedBall (0 : E4) 1)).comp
    (tubeLift hε hr hr1 hsmall)

theorem isClosedEmbedding_ballTube {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hsmall : ε ^ 2 + r ^ 2 ≤ 1) :
    IsClosedEmbedding (ballTube hε hε1 hr hr1 hsmall) :=
  (ballCoordinates hε hε1).isClosedEmbedding.comp
    (isClosedEmbedding_tubeLift hε hr hr1 hsmall)

theorem ballTube_mem_sphere {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hsmall : ε ^ 2 + r ^ 2 ≤ 1)
    (p : I × closedBall (0 : ℂ) r) :
    (ballTube hε hε1 hr hr1 hsmall p : E4) ∈ sphere (0 : E4) 1 := by
  apply ballCoordinates_mem_sphere
  exact Or.inr (Or.inr (mem_sphere_zero_iff_norm.mp
    (tubeBody_ball_mem_sphere hε hε1 hr hr1 hsmall p.2)))

theorem ballTube_endpoint {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hsmall : ε ^ 2 + r ^ 2 ≤ 1)
    (b : Bool) (w : closedBall (0 : ℂ) r) :
    ballTube hε hε1 hr hr1 hsmall (if b then 1 else 0, w) =
      ballFeet hε hε1 b (tubeBody hε hr hr1 hsmall w) := rfl

/-- The same polar fold read in the selected genuine four-ball coordinates. -/
def ballFold {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    C(closedBall (0 : E4) 1, Space ε) :=
  (fold hε).comp ⟨(ballCoordinates hε hε1).symm, (ballCoordinates hε hε1).symm.continuous⟩

theorem isQuotientMap_ballFold {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsQuotientMap (ballFold hε hε1) :=
  (isQuotientMap_fold hε).comp (ballCoordinates hε hε1).symm.isQuotientMap

theorem ballFold_feet {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (b : Bool)
    (p : radialBody ε) : ballFold hε hε1 (ballFeet hε hε1 b p) = fold hε (feet ε b p) := by
  change fold hε ((ballCoordinates hε hε1).symm (ballCoordinates hε hε1 _)) = _
  rw [Homeomorph.symm_apply_apply]

theorem ballFold_tube {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hsmall : ε ^ 2 + r ^ 2 ≤ 1)
    (p : I × closedBall (0 : ℂ) r) :
    ballFold hε hε1 (ballTube hε hε1 hr hr1 hsmall p) =
      referenceTube hε hr hr1 hsmall (((p.1 : ℝ) : loopCircle), p.2) := by
  change fold hε ((ballCoordinates hε hε1).symm (ballCoordinates hε hε1 _)) = _
  rw [Homeomorph.symm_apply_apply, fold_tubeLift]

/-- In the same genuine ball coordinates, no fibers other than the matching
complete endpoint feet are identified. -/
theorem ballFold_eq_iff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (x y : closedBall (0 : E4) 1) :
    ballFold hε hε1 x = ballFold hε hε1 y ↔ x = y ∨
      ∃ p : radialBody ε,
        (x = ballFeet hε hε1 false p ∧ y = ballFeet hε hε1 true p) ∨
        (x = ballFeet hε hε1 true p ∧ y = ballFeet hε hε1 false p) := by
  let c := ballCoordinates hε hε1
  constructor
  · intro h
    have hf : fold hε (c.symm x) = fold hε (c.symm y) := h
    rcases (fold_eq_iff hε _ _).mp hf with ⟨hp, ht | ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact Or.inl (c.symm.injective (Prod.ext ht hp))
    · right
      refine ⟨(c.symm x).2, Or.inl ⟨?_, ?_⟩⟩
      · change x = c (feet ε false (c.symm x).2)
        exact (c.apply_symm_apply x).symm.trans (congrArg c (Prod.ext hx rfl))
      · change y = c (feet ε true (c.symm x).2)
        exact (c.apply_symm_apply y).symm.trans (congrArg c (Prod.ext hy hp.symm))
    · right
      refine ⟨(c.symm x).2, Or.inr ⟨?_, ?_⟩⟩
      · change x = c (feet ε true (c.symm x).2)
        exact (c.apply_symm_apply x).symm.trans (congrArg c (Prod.ext hx rfl))
      · change y = c (feet ε false (c.symm x).2)
        exact (c.apply_symm_apply y).symm.trans (congrArg c (Prod.ext hy hp.symm))
  · rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · rw [ballFold_feet, ballFold_feet]
      exact fold_feet hε p
    · rw [ballFold_feet, ballFold_feet]
      exact (fold_feet hε p).symm

end Poincare4D.StandardSliceCut
