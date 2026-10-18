import SingularNormalExtension

/-! The whole-source weak Whitney move from boundary-only normal data and a
continuous disk, allowed to be singular in its interior. This consumes the
actual cutoff extension, rather than assuming a four-dimensional extension.
Producing the boundary collar and the disk from arbitrary paired intersections
remains a separate geometric obligation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.BoundaryWhitneyMove
open Set Metric Topology ReferenceWhitneyIsotopy
open SingularWhitneyMove (Domain Patch Space)

def Base (η : ℝ) : Set ℂ := closedBall 0 (1+η) ∩ {z | -η ≤ z.im}
def fixedArc (η : ℝ) : Set (Base η) := {p | Complex.normSq p.val = 1}
def movingArc (η : ℝ) : Set (Base η) := {p | p.val.im = 0}
def boundaryRegion (η : ℝ) := fixedArc η ∪ movingArc η

theorem isCompact_base (η : ℝ) : IsCompact (Base η) :=
  (isCompact_closedBall (0 : ℂ) (1+η)).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

instance (η : ℝ) : CompactSpace (Base η) := isCompact_iff_compactSpace.mp (isCompact_base η)

theorem isCompact_boundaryRegion (η : ℝ) : IsCompact (boundaryRegion η) := by
  apply IsClosed.isCompact
  exact (isClosed_eq (Complex.continuous_normSq.comp continuous_subtype_val) continuous_const).union
    (isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const)

def basePoint {η : ℝ} (hη : 0 < η) (y : Domain η) : Base η :=
  ⟨⟨y.val 0,y.val 1⟩,by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
    · have hy := y.property.1
      simp [coordN] at hy
      have hn := Complex.sq_norm (⟨y.val 0,y.val 1⟩ : ℂ)
      simp only [Complex.normSq_mk] at hn
      nlinarith [norm_nonneg (⟨y.val 0,y.val 1⟩ : ℂ)]
    · simpa [coordN] using y.property.2.1.le⟩

def normalPoint {η : ℝ} (_hη : 0 < η) (y : Domain η) : ball (0 : ℂ) (2*η) :=
  ⟨⟨y.val 2,y.val 3⟩,by
    apply mem_ball_zero_iff.mpr
    have h2 : |y.val 2| < η := by simpa [coordN] using y.property.2.2 2 (by omega)
    have h3 : |y.val 3| < η := by simpa [coordN] using y.property.2.2 3 (by omega)
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
      change |y.val 2| + |y.val 3| < 2*η
      linarith)⟩

theorem continuous_basePoint {η : ℝ} (hη : 0 < η) : Continuous (basePoint hη) := by
  apply Continuous.subtype_mk
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((show Continuous (fun y : Domain η => y.val 0) from
        (continuous_apply 0).comp continuous_subtype_val).prodMk
      (show Continuous (fun y : Domain η => y.val 1) from
        (continuous_apply 1).comp continuous_subtype_val))

theorem continuous_normalPoint {η : ℝ} (hη : 0 < η) : Continuous (normalPoint hη) := by
  apply Continuous.subtype_mk
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((show Continuous (fun y : Domain η => y.val 2) from
        (continuous_apply 2).comp continuous_subtype_val).prodMk
      (show Continuous (fun y : Domain η => y.val 3) from
        (continuous_apply 3).comp continuous_subtype_val))

theorem stationary_equation {η : ℝ} (hη : 0 < η) (y : Domain η) :
    basePoint hη y ∈ fixedArc η ∧ (normalPoint hη y).val.re = 0 ↔
      y.val ∈ whitneyB 4 2 := by
  change (Complex.normSq (⟨y.val 0,y.val 1⟩ : ℂ) = 1 ∧ y.val 2 = 0) ↔ _
  constructor
  · rintro ⟨h,h2⟩
    refine ⟨?_,?_⟩
    · simpa [coordN,Complex.normSq_mk,pow_two] using h
    · intro j hj hj2
      have : j = 2 := by omega
      subst j
      simpa [coordN] using h2
  · rintro ⟨h,h2⟩
    exact ⟨by simpa [coordN,Complex.normSq_mk,pow_two] using h,
      by simpa [coordN] using h2 2 (by omega) (by omega)⟩

theorem patch_base_mem {η : ℝ} (hη : 0 < η) (y : Patch η) :
    basePoint hη ⟨y.val,y.property.2⟩ ∈ boundaryRegion η := by
  apply Or.inr
  change y.val 1 = 0
  simpa [coordN] using y.property.1.1

/-- Genuine boundary data suffice for the continuous weak operation. In
particular, the hypotheses contain no frame extension across the disk and no
map of a whole four-dimensional Whitney neighborhood. The supplied normal
collar is only over U, a neighborhood of the two boundary arcs. -/
theorem exists_move_from_boundary_data {X M : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace M] {η : ℝ} (hη : 0 < η)
    {U : Set (Base η)} (hU : IsOpen U) (hboundary : boundaryRegion η ⊆ U)
    (S : Set M) (δ : C(Base η,M)) (Φ : C(U × ball (0 : ℂ) (2*η),M))
    (hzero : ∀ p : U, Φ (p,⟨0,mem_ball_self (mul_pos (by norm_num) hη)⟩) = δ p.val)
    (hpre : ∀ p : U, ∀ z, Φ (p,z) ∈ S ↔ p.val ∈ fixedArc η ∧ z.val.re = 0)
    (houtside : ∀ p, p ∉ U → δ p ∉ S)
    (f : C(X,M)) {j : Patch η → X} (hj : IsOpenEmbedding j)
    (hmatch : ∀ y : Patch η, f (j y) = Φ
      (⟨basePoint hη ⟨y.val,y.property.2⟩,hboundary (patch_base_mem hη y)⟩,
        normalPoint hη ⟨y.val,y.property.2⟩)) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ range j ∧ ∃ G : C(ℝ × X,M),
      (∀ t x, t ≤ 0 → G (t,x) = f x) ∧
      (∀ t x, x ∉ C → G (t,x) = f x) ∧
      (∀ t x, 1 ≤ t → G (t,x) = G (1,x)) ∧
      ∀ x, G (1,x) ∈ S ↔ x ∉ range j ∧ f x ∈ S := by
  obtain ⟨_,_,_,F,_,hFmatch,_,hFpre⟩ :=
    SingularNormalExtension.exists_singular_extension (mul_pos (by norm_num) hη)
      hU (isCompact_boundaryRegion η) hboundary (subset_union_left : fixedArc η ⊆ boundaryRegion η)
      S {z : ball (0 : ℂ) (2*η) | z.val.re = 0} δ Φ hzero hpre houtside
  let transport : C(Domain η,M) := F.comp
    ⟨fun y => (basePoint hη y,normalPoint hη y),
      (continuous_basePoint hη).prodMk (continuous_normalPoint hη)⟩
  have htransport (y : Domain η) : transport y ∈ S ↔ y.val ∈ whitneyB 4 2 :=
    (hFpre (basePoint hη y) (normalPoint hη y)).trans (stationary_equation hη y)
  apply SingularWhitneyMove.exists_singular_whitney_move hη S transport htransport f hj
  intro y
  change f (j y) = F (basePoint hη ⟨y.val,y.property.2⟩,normalPoint hη ⟨y.val,y.property.2⟩)
  rw [hFmatch ⟨_,hboundary (patch_base_mem hη y)⟩ _ (patch_base_mem hη y)]
  exact hmatch y

end Poincare4D.CoreReembedding.BoundaryWhitneyMove
