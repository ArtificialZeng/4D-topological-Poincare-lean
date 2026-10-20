import SameArcDisjointTubes

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.RegularArcSubtube
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes

/-- Affine time rescaling, with the original normal coordinates unchanged. -/
def affineTime (l r : ℝ) (t : ℝ) : ℝ := l + (r-l)*t

theorem affineTime_mem {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : affineTime l r t ∈ Icc (0:ℝ) 1 := by
  dsimp [affineTime]
  constructor <;> nlinarith [mul_nonneg (sub_pos.mpr hlr).le ht.1,
    mul_nonneg (sub_pos.mpr hlr).le (sub_nonneg.mpr ht.2)]

theorem affineTime_injective {l r : ℝ} (hlr : l < r) :
    Injective (affineTime l r) := by
  intro s t h
  dsimp [affineTime] at h
  exact (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hlr))) (add_left_cancel h)

/-- Actual global coordinate diffeomorphism used to restrict the SAME chart. -/
def affineTimeDiffeomorph (l r : ℝ) (hlr : l < r) :
    Diffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞ where
  toFun z := (affineTime l r z.1,z.2)
  invFun z := ((z.1-l)/(r-l),z.2)
  left_inv z := by
    apply Prod.ext
    · dsimp [affineTime]
      field_simp [sub_ne_zero.mpr (ne_of_gt hlr)]
      ring
    · rfl
  right_inv z := by
    apply Prod.ext
    · dsimp [affineTime]
      field_simp [sub_ne_zero.mpr (ne_of_gt hlr)]
      ring
    · rfl
  contMDiff_toFun := by
    exact (contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun := by
    exact ((contMDiff_fst.sub contMDiff_const).div_const (r-l)).prodMk contMDiff_snd

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
local notation "I4" => 𝓘(ℝ, Euclidean4)
local notation "I1" => 𝓘(ℝ, ℝ)

def affineRealDiffeomorph (l r : ℝ) (hlr : l < r) : ℝ ≃ₘ[ℝ] ℝ where
  toFun := affineTime l r
  invFun t := (t-l)/(r-l)
  left_inv t := by dsimp [affineTime];field_simp [sub_ne_zero.mpr (ne_of_gt hlr)];ring
  right_inv t := by dsimp [affineTime];field_simp [sub_ne_zero.mpr (ne_of_gt hlr)];ring
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const (r-l)).contMDiff

/-- Retain the exact original tube's normal radius and chart under affine
restriction to a prescribed nondegenerate closed subinterval. -/
def subTube {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (l r : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    RegularArcTube D (T.center l) (T.center r) := by
  let η := affineTime l r
  let E := affineRealDiffeomorph l r hlr
  have hη : ContMDiff I1 I1 ∞ η := E.contMDiff
  let C := (affineTimeDiffeomorph l r hlr).toPartialDiffeomorph.trans T.chart
  have hs (z : ClosedArcTubeDomain T.radius) : (z.1.val,z.2.val) ∈ C.source := by
    refine ⟨mem_univ _, ?_⟩
    exact T.source (⟨η z.1.val,affineTime_mem hl hlr hr z.1.property⟩,z.2)
  refine
    { center := fun t => T.center (η t)
      smooth := T.smooth.comp hη
      initial := by simp [η,affineTime]
      terminal := by simp [η,affineTime]
      center_mem := fun t ht => T.center_mem _ (affineTime_mem hl hlr hr ht)
      center_inj := ?_
      center_regular := ?_
      chart := C
      radius := T.radius
      radius_pos := T.radius_pos
      axis := ?_
      source := hs
      embedding := ?_
      image_mem := ?_ }
  · intro s hs t ht h
    exact affineTime_injective hlr
      (T.center_inj (affineTime_mem hl hlr hr hs) (affineTime_mem hl hlr hr ht) h)
  · intro t ht
    let A : ℝ ≃L[ℝ] ℝ := E.mfderivToContinuousLinearEquiv (by simp) t
    let v : ℝ := A (1:ℝ)
    have hv : v ≠ 0 := by
      intro hz
      exact one_ne_zero (A.injective (hz.trans (map_zero A).symm))
    have hc := mfderiv_comp_apply t
      (T.smooth.mdifferentiable (by simp) (η t)) (E.mdifferentiable (by simp) t) (1:ℝ)
    have hne : mfderiv I1 I4 T.center (η t) v ≠ 0 := by
      rw [show v=v • (1:ℝ) by simp,map_smul]
      exact smul_ne_zero hv (T.center_regular _ (affineTime_mem hl hlr hr ht))
    intro hz
    exact hne (hc.symm.trans hz)
  · intro t
    exact T.axis (η t)
  · have hc : Continuous (arcTubeMap I4 C T.radius) :=
      C.toOpenPartialHomeomorph.continuousOn.comp_continuous (by fun_prop) hs
    apply hc.isClosedEmbedding
    intro z w h
    have he := C.toPartialEquiv.injOn (hs z) (hs w) h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he))
  · intro z
    exact T.image_mem (⟨η z.1.val,affineTime_mem hl hlr hr z.1.property⟩,z.2)

@[simp] theorem subTube_radius {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (l r : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    (subTube T l r hl hlr hr).radius = T.radius := rfl

@[simp] theorem subTube_center {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (l r : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (t : ℝ) :
    (subTube T l r hl hlr hr).center t = T.center (affineTime l r t) := rfl

/-- No new tube is selected: each actual point of the restricted closed box
is the point of the original chart at the affine original time. -/
theorem subTube_map {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (l r : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (z : ClosedArcTubeDomain T.radius) :
    arcTubeMap I4 (subTube T l r hl hlr hr).chart T.radius z =
      T.chart (affineTime l r z.1.val,z.2.val) := rfl

theorem tubeRange_subTube_subset {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (l r : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    tubeRange (subTube T l r hl hlr hr) ⊆ tubeRange T := by
  rintro x ⟨z,rfl⟩
  exact ⟨(⟨affineTime l r z.1.val,affineTime_mem hl hlr hr z.1.property⟩,z.2),rfl⟩

theorem affineTime_mem_original_interval {l r : ℝ} (hlr : l < r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : affineTime l r t ∈ Icc l r := by
  dsimp [affineTime]
  constructor <;> nlinarith [mul_nonneg (sub_pos.mpr hlr).le ht.1,
    mul_nonneg (sub_pos.mpr hlr).le (sub_nonneg.mpr ht.2)]

/-- The images of the literal closed subtubes are disjoint when their
original time intervals are strictly separated. -/
theorem disjoint_subTube_ranges {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (l r l' r' : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hl' : 0 ≤ l') (hlr' : l' < r') (hr' : r' ≤ 1) (hsep : r < l') :
    Disjoint (tubeRange (subTube T l r hl hlr hr))
      (tubeRange (subTube T l' r' hl' hlr' hr')) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨z,hz⟩ ⟨w,hw⟩
  have he : T.chart (affineTime l r z.1.val,z.2.val) =
      T.chart (affineTime l' r' w.1.val,w.2.val) := hz.trans hw.symm
  have hi := T.chart.toPartialEquiv.injOn
    (T.source (⟨affineTime l r z.1.val,affineTime_mem hl hlr hr z.1.property⟩,z.2))
    (T.source (⟨affineTime l' r' w.1.val,affineTime_mem hl' hlr' hr' w.1.property⟩,w.2)) he
  have ht := congrArg Prod.fst hi
  have hzupper := (affineTime_mem_original_interval hlr z.1.property).2
  have hwlower := (affineTime_mem_original_interval hlr' w.1.property).1
  change affineTime l r z.1.val = affineTime l' r' w.1.val at ht
  linarith

theorem pairwise_disjoint_subTube_ranges {D : Set M} {p q : M}
    (T : RegularArcTube D p q) {N : ℕ} (l r : Fin N → ℝ)
    (hl : ∀i,0 ≤ l i) (hlr : ∀i,l i < r i) (hr : ∀i,r i ≤ 1)
    (hsep : ∀i j,i<j → r i < l j) :
    Pairwise (fun i j => Disjoint (tubeRange (subTube T (l i) (r i) (hl i) (hlr i) (hr i)))
      (tubeRange (subTube T (l j) (r j) (hl j) (hlr j) (hr j)))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact disjoint_subTube_ranges T _ _ _ _ (hl i) (hlr i) (hr i)
      (hl j) (hlr j) (hr j) (hsep i j hlt)
  · exact (disjoint_subTube_ranges T _ _ _ _ (hl j) (hlr j) (hr j)
      (hl i) (hlr i) (hr i) (hsep j i hgt)).symm

end Poincare4D.RegularArcSubtube
