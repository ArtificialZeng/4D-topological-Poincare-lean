import OpenAttachingWindowTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct ActualOriginalFootCell
open ActualOriginalAttachingCollar ActualOriginalFiniteCollars
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (B : CollarBundle X) (c : BundleCollar B)

lemma closed_window_map_source (p : CollarParameters c.room.eps c.room.eta) :
    bundleMap B c.room.eps c.room.eta p∈B.P.plumbing.normalForm.chart.source :=
  B.selected.foot.room.image_chart (B.selected.product.K_maps (c.room.source_domain p))

lemma closed_window_normalized (p : CollarParameters c.room.eps c.room.eta) :
    normalizedWindowChart B (bundleMap B c.room.eps c.room.eta p)=
      (((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ),centerNormal B.selected.foot p.2.2.val) := by
  change outputNormalization B.side (B.P.plumbing.normalForm.chart
    (actualCollarMap B.selected.product c.room.eps c.room.eta p))=_
  rw [c.chart_identity p,ContinuousLinearEquiv.apply_symm_apply]

lemma closed_window_map_mem (p : CollarParameters c.room.eps c.room.eta) :
    bundleMap B c.room.eps c.room.eta p∈closedAttachingWindow B c := by
  refine ⟨closed_window_map_source B c p,?_,?_⟩
  · rw [show ‖(normalizedWindowChart B (bundleMap B c.room.eps c.room.eta p)).1‖-B.P.plumbing.radius=(p.2.1:ℝ)
      from c.radial_recovery p]
    exact abs_le.mpr p.2.1.property
  · rw [show (centerNormal B.selected.foot).symm
      (normalizedWindowChart B (bundleMap B c.room.eps c.room.eta p)).2=p.2.2.val from c.normal_recovery p]
    exact mem_closedBall_zero_iff.mp p.2.2.property

lemma window_tangent_pos (y : X) (hy : y∈closedAttachingWindow B c) :
    0<‖(normalizedWindowChart B y).1‖ := by
  have hLow := (abs_le.mp hy.2.1).1
  linarith [c.room.eps_lt_r]

/-- The actual explicit radial/Circle/normal inverse; memberships and nonzero
normalization are DERIVED from the literal chart inequalities. -/
def closedWindowParameter (y : X) (hy : y∈closedAttachingWindow B c) :
    CollarParameters c.room.eps c.room.eta := by
  let v := normalizedWindowChart B y
  refine (⟨v.1/(‖v.1‖:ℂ),?_⟩,⟨‖v.1‖-B.P.plumbing.radius,abs_le.mp hy.2.1⟩,
    ⟨(centerNormal B.selected.foot).symm v.2,mem_closedBall_zero_iff.mpr hy.2.2⟩)
  apply mem_sphere_zero_iff_norm.mpr
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (window_tangent_pos B c y hy).ne']

lemma closedWindowParameter_right (y : X) (hy : y∈closedAttachingWindow B c) :
    bundleMap B c.room.eps c.room.eta (closedWindowParameter B c y hy)=y := by
  have hnz : (‖(normalizedWindowChart B y).1‖:ℂ)≠0 :=
    by exact_mod_cast (window_tangent_pos B c y hy).ne'
  have hNorm : normalizedWindowChart B
      (bundleMap B c.room.eps c.room.eta (closedWindowParameter B c y hy))=normalizedWindowChart B y := by
    rw [closed_window_normalized]
    apply Prod.ext
    · change ((B.P.plumbing.radius:ℂ)+((‖(normalizedWindowChart B y).1‖-B.P.plumbing.radius):ℝ))*
        ((normalizedWindowChart B y).1/(‖(normalizedWindowChart B y).1‖:ℂ))=(normalizedWindowChart B y).1
      have heq : ((B.P.plumbing.radius:ℂ)+((‖(normalizedWindowChart B y).1‖-B.P.plumbing.radius):ℝ))=
          (‖(normalizedWindowChart B y).1‖:ℂ) := by push_cast;ring
      rw [heq,mul_div_cancel₀ _ hnz]
    · exact (centerNormal B.selected.foot).apply_symm_apply (normalizedWindowChart B y).2
  apply B.P.plumbing.normalForm.chart.toOpenPartialHomeomorph.injOn
    (closed_window_map_source B c _) hy.1
  exact (outputNormalization B.side).injective hNorm

lemma actual_closed_window_range : range (bundleMap B c.room.eps c.room.eta)=closedAttachingWindow B c := by
  apply Subset.antisymm
  · rintro y ⟨p,rfl⟩;exact closed_window_map_mem B c p
  · intro y hy;exact ⟨closedWindowParameter B c y hy,closedWindowParameter_right B c y hy⟩

lemma open_window_subset_closed : openAttachingWindow B c⊆closedAttachingWindow B c :=
  fun _ hy => ⟨hy.1,hy.2.1.le,hy.2.2.le⟩

def openWindowParameter (y : X) (hy : y∈openAttachingWindow B c) :
    OpenWindowParameters c.room.eps c.room.eta :=
  ((closedWindowParameter B c y (open_window_subset_closed B c hy)).1,
    ⟨‖(normalizedWindowChart B y).1‖-B.P.plumbing.radius,abs_lt.mp hy.2.1⟩,
    ⟨(centerNormal B.selected.foot).symm (normalizedWindowChart B y).2,mem_ball_zero_iff.mpr hy.2.2⟩)

lemma openWindowParameter_closed (y : X) (hy : y∈openAttachingWindow B c) :
    strictToClosed (openWindowParameter B c y hy)=
      closedWindowParameter B c y (open_window_subset_closed B c hy) := rfl

lemma strict_window_map_mem (p : OpenWindowParameters c.room.eps c.room.eta) :
    strictWindowMap B c p∈openAttachingWindow B c := by
  refine ⟨closed_window_map_source B c (strictToClosed p),?_,?_⟩
  · change |‖(normalizedWindowChart B (bundleMap B c.room.eps c.room.eta (strictToClosed p))).1‖-B.P.plumbing.radius|<c.room.eps
    rw [show ‖(normalizedWindowChart B (bundleMap B c.room.eps c.room.eta (strictToClosed p))).1‖-B.P.plumbing.radius=
      (p.2.1:ℝ) from c.radial_recovery (strictToClosed p)]
    exact abs_lt.mpr p.2.1.property
  · change ‖(centerNormal B.selected.foot).symm
      (normalizedWindowChart B (bundleMap B c.room.eps c.room.eta (strictToClosed p))).2‖<c.room.eta
    rw [show (centerNormal B.selected.foot).symm
      (normalizedWindowChart B (bundleMap B c.room.eps c.room.eta (strictToClosed p))).2=p.2.2.val
      from c.normal_recovery (strictToClosed p)]
    exact mem_ball_zero_iff.mp p.2.2.property

lemma openWindowParameter_right (y : X) (hy : y∈openAttachingWindow B c) :
    strictWindowMap B c (openWindowParameter B c y hy)=y := by
  change bundleMap B c.room.eps c.room.eta (strictToClosed (openWindowParameter B c y hy))=y
  rw [openWindowParameter_closed]
  exact closedWindowParameter_right B c y (open_window_subset_closed B c hy)

lemma actual_strict_window_range : range (strictWindowMap B c)=openAttachingWindow B c := by
  apply Subset.antisymm
  · rintro y ⟨p,rfl⟩;exact strict_window_map_mem B c p
  · intro y hy;exact ⟨openWindowParameter B c y hy,openWindowParameter_right B c y hy⟩

end Poincare4D.ActualOriginalOpenWindows
