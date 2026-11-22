import R11FMarkedFit
import RadialThreshold

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology Metric TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port
open FiniteBranchingPlumbingTower ReferenceWhitneyIsotopy RadialThreshold

private def normalizeRadius {r b : ℝ} (hr : 0 < r) (hb : r < b) : ℂ ≃ₜ ℂ :=
  thresholdHomeomorph r ((b-r)/r) hr (div_pos (sub_pos.mpr hb) hr)

private theorem normalizeRadius_fixed {r b : ℝ} (hr : 0 < r) (hb : r < b)
    {z : ℂ} (hz : ‖z‖ ≤ r) : normalizeRadius hr hb z = z :=
  thresholdHomeomorph_fixed r _ hr _ hz

private theorem normalizeRadius_norm_iff {r b : ℝ} (hr : 0 < r) (hb : r < b) (z : ℂ) :
    ‖normalizeRadius hr hb z‖ ≤ b ↔ ‖z‖ ≤ 2*r := by
  by_cases h : ‖z‖ ≤ r
  · rw [normalizeRadius_fixed hr hb h]
    exact ⟨fun _ => by linarith,fun _ => h.trans hb.le⟩
  · let k := (b-r)/r
    have hk : 0 < k := div_pos (sub_pos.mpr hb) hr
    have he : k*r = b-r := div_mul_cancel₀ _ hr.ne'
    rw [show ‖normalizeRadius hr hb z‖ = r + k * (‖z‖-r) from
      thresholdHomeomorph_outer_norm r k hr hk (le_of_not_ge h)]
    constructor
    · intro ht
      apply le_of_not_gt
      intro hn
      have hbig := mul_lt_mul_of_pos_left (show r < ‖z‖-r by linarith) hk
      linarith [he]
    · intro ht
      have hn := mul_le_mul_of_nonneg_left (show ‖z‖-r ≤ r by linarith) hk.le
      linarith [he]

private theorem normalizeRadius_disk {r b : ℝ} (hr : 0 < r) (hb : r < b) :
    normalizeRadius hr hb '' closedBall 0 (2*r) = closedBall 0 b := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact mem_closedBall_zero_iff.mpr ((normalizeRadius_norm_iff hr hb w).2 (mem_closedBall_zero_iff.mp hw))
  · intro hz
    let w := (normalizeRadius hr hb).symm z
    have hw : normalizeRadius hr hb w = z := (normalizeRadius hr hb).apply_symm_apply z
    refine ⟨w,mem_closedBall_zero_iff.mpr ((normalizeRadius_norm_iff hr hb w).1 ?_),hw⟩
    rw [hw]
    exact mem_closedBall_zero_iff.mp hz

private theorem normalizeRadius_radial {r b : ℝ} (d : RootRead r) (hb : r < b)
    (s t : unitInterval) :
    normalizeRadius d.positive hb (d.radial (s,t)) =
      (((1 + s.val * (b / r - 1) : ℝ)) : ℂ) * d.root t := by
  let k := (b-r)/r
  have hr := d.positive
  have hs : 0 < 1+s.val := by linarith [s.property.1]
  have hnorm : r ≤ ‖d.radial (s,t)‖ := by
    rw [d.radial_norm]
    nlinarith [s.property.1,hr]
  have hscl : (k + (1-k)*r/((1+s.val)*r)) * (1+s.val) =
      1 + s.val * (b/r-1) := by
    unfold k
    field_simp [hr.ne',hs.ne']
    ring
  change thresholdMap r k (d.radial (s,t)) = _
  rw [thresholdMap_outer hnorm,d.radial_norm]
  change ((k + (1-k)*r/((1+s.val)*r) : ℝ) : ℂ) *
      ((1 + (s.val : ℂ)) * d.root t) = _
  rw [← mul_assoc,show (1+(s.val : ℂ)) = (((1+s.val) : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_mul,hscl]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}
  {ρ : ThreadingRequestR3 R S₀ S₁ Q} {c : ReturnedChartR3 ρ}
  {a : AttachmentRead S₁ Q} {D A sheets : Set S₁} {p q : S₁}

/-- Normalize the outer radius of a witness while fixing every point of the
returned compact handle and keeping the literal shadow parametrization. -/
def productFitOfMarkedDisk (d : CoreShadowInput S₁ (rootR Q))
    (root_eq : ∀ t, d.root.root t = (a.root t).1.val)
    (shadow_eq : d.shadow = a.shadow)
    (core_eq : d.core = returnedCore c)
    (m : MarkedDisk c a D A sheets p q) : MarkedProductFit c d.glue D A p q := by
  let h := normalizeRadius d.root.positive m.outer_gt
  let k := (h.prodCongr (Homeomorph.refl ℂ)).toOpenPartialHomeomorph
  have hd (z : ℂ × ℂ) (hz : z ∈ closedBall 0 (2*rootR Q) ×ˢ closedBall 0 ρ.radius) :
      k z ∈ closedBall 0 m.outer ×ˢ closedBall 0 ρ.radius :=
    ⟨mem_closedBall_zero_iff.mpr ((normalizeRadius_norm_iff d.root.positive m.outer_gt z.1).2
      (mem_closedBall_zero_iff.mp hz.1)),hz.2⟩
  refine ⟨m.adapted,k.trans m.param,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _,m.domain (hd z hz)⟩
  · intro z hz
    exact m.in_room (hd z hz)
  · intro z w hz
    exact m.normal_read (h z) w (hd (z,w) hz)
  · change (fun z : ℂ => m.param (h z,0)) '' closedBall 0 (2*rootR Q) = _
    calc
      _ = (fun z : ℂ => m.param (z,0)) '' (h '' closedBall 0 (2*rootR Q)) :=
        (Set.image_image _ _ _).symm
      _ = _ := by
        rw [show h '' closedBall 0 (2*rootR Q) = closedBall 0 m.outer from
          normalizeRadius_disk d.root.positive m.outer_gt, m.model_disk]
  · intro z
    change m.adapted.chart (m.param (h z.1.val,z.2.val)) = _
    rw [normalizeRadius_fixed d.root.positive m.outer_gt (mem_closedBall_zero_iff.mp z.1.property)]
    exact m.handle_read z
  · intro z
    change m.adapted.chart (m.param (h z.val,0)) = d.glue z
    by_cases hz : ‖z.val‖ ≤ rootR Q
    · let zz : disk (rootR Q) := ⟨z.val,mem_closedBall_zero_iff.mpr hz⟩
      have hglue : d.glue z = d.core zz := d.glue_core zz
      rw [normalizeRadius_fixed d.root.positive m.outer_gt hz,hglue,core_eq]
      exact m.handle_read (zz,zeroNormal _ ρ.radius_ok.1.le)
    · let v : annulus (rootR Q) :=
        ⟨z.val,⟨(le_of_not_ge hz),mem_closedBall_zero_iff.mp z.property⟩⟩
      obtain ⟨⟨s,t⟩,hv⟩ := d.root.annulusMap_surjective v
      have hrad : d.root.radial (s,t) = z.val := congrArg (fun u => u.val) hv
      have hglue : d.glue z = d.shadow (s,t) := by
        have he : annulusInDisk (d.root.annulusMap (s,t)) = z := Subtype.ext hrad
        rw [← he,d.glue_shadow]
      rw [← hrad,normalizeRadius_radial d.root m.outer_gt,root_eq,hglue,shadow_eq]
      simpa only [shadowRadius, Complex.ofReal_add, Complex.ofReal_one] using m.shadow_read s t

section Actual
variable {seed : OriginalRealization U} (C : CanonicalReturns seed)

theorem canonicalB_fit_iff_marked (i : ℕ) (j : C.BIndex i) :
    canonicalBProductFitLeaf C i j ↔ canonicalBMarkedDiskLeaf C i j :=
  ⟨canonicalB_marked_of_fit C i j,fun ⟨m⟩ =>
    ⟨productFitOfMarkedDisk (canonicalBGlue C i j) (fun _ => rfl) rfl rfl m⟩⟩

theorem canonicalX_fit_iff_marked (i : ℕ) (j : C.XIndex i) :
    canonicalXProductFitLeaf C i j ↔ canonicalXMarkedDiskLeaf C i j :=
  ⟨canonicalX_marked_of_fit C i j,fun ⟨m⟩ =>
    ⟨productFitOfMarkedDisk (canonicalXGlue C i j) (fun _ => rfl) rfl rfl m⟩⟩

end Actual

end Poincare4D.R11F
