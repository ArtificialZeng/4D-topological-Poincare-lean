import MultiportAnnularTarget
import MultiportNDRGeometry

/-!
# CL-ACTUAL-MULTIPORT-ANNULAR-COVER: proof

All on the actual original `PositiveBoundary sign`, with `e_k = widePositiveChart sign k (W k) (hscope k)`:
- `inner_eq`: on the closed `r_k`-disk the original positive tube IS the expanded chart (root's
  `widePositiveChart_restrict`), so `inner k = e_k '' {‖·‖ < r_k}`.
- Openness comes from `isOpenEmbedding_widePositiveChart`; `cut` and `exterior` are complements of open unions.
- The cover, the rim intersection and the disjointness of distinct annuli use injectivity of each open chart. Across
  different ports they use root's EXISTING `ActualMultiportCoreNDR.wideCharts_disjoint`, reused as is.
- `annParam`: an explicit polar homeomorphism `loopCircle × (sphere 1 × I) ≃ₜ {r_k ≤ ‖p.2‖ ≤ R_k}`, with
  `(θ,u) ↦ (r_k + (R_k − r_k)u) • θ` and inverse `w ↦ (‖w‖⁻¹ • w, (‖w‖ − r_k)/(R_k − r_k))`.
- `annulusHomeomorph`: `annParam`, then the chart restricted as an embedding, then `setCongr`.
  `annulusHomeomorph_apply` is the literal forward formula, by `rfl`. Compactness is as a continuous image of a
  compact space; closedness follows from T2.
- `admissible_radii`: from root's `exists_original_larger_radius` and the midpoint.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportAnnularProof
open Set Metric Topology DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (TubeCoordinates widePositiveChart originalOpenCoordinates
  isOpenEmbedding_widePositiveChart widePositiveChart_restrict exists_original_larger_radius)
open Poincare4D.ActualMultiportAnnularNext

section
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
  (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k)

theorem originalTube_eq_chart (k : Fin n) (hrW : ExplicitFiniteGeneratorTubes.radius sign k < W k)
    (z : loopCircle) (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    ActualAttachingCoreNDR.originalPositiveTube sign k (z,w) =
      widePositiveChart sign k (W k) (hscope k)
        (z,⟨w.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hrW)⟩) :=
  Subtype.ext (widePositiveChart_restrict sign k (W k) (hscope k) hrW z w).symm

/-- `inner k` is the expanded chart's open `r_k`-disk (the original tube IS the chart there). -/
theorem inner_eq (k : Fin n) (hrW : ExplicitFiniteGeneratorTubes.radius sign k < W k) :
    inner sign k = widePositiveChart sign k (W k) (hscope k) ''
      {p : TubeCoordinates (W k) | ‖(p.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k} := by
  ext x
  constructor
  · rintro ⟨⟨z,w⟩,hw,rfl⟩
    exact ⟨_,hw,(originalTube_eq_chart sign W hscope k hrW z w).symm⟩
  · rintro ⟨⟨z,w⟩,hw,rfl⟩
    exact ⟨(z,⟨w.val,mem_closedBall_zero_iff.mpr (le_of_lt hw)⟩),hw,
      originalTube_eq_chart sign W hscope k hrW z _⟩

theorem isOpen_normLT (W' c : ℝ) : IsOpen {p : TubeCoordinates W' | ‖(p.2 : Plane)‖ < c} :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const


variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

/-! ## Clause 1 (openness, closedness of cut/exterior) -/

theorem isOpen_wideOpen (k : Fin n) : IsOpen (wideOpen sign W R hscope k) :=
  (isOpenEmbedding_widePositiveChart sign k (W k) (hscope k)).isOpenMap _ (isOpen_normLT (W k) (R k))

include hscope hr hRW in
theorem isOpen_inner (k : Fin n) : IsOpen (inner sign k) := by
  rw [inner_eq sign W hscope k ((hr k).trans (hRW k))]
  exact (isOpenEmbedding_widePositiveChart sign k (W k) (hscope k)).isOpenMap _ (isOpen_normLT _ _)

include hscope hr hRW in
theorem isClosed_cut : IsClosed (cut sign) :=
  (isOpen_iUnion fun k => isOpen_inner sign W R hscope hr hRW k).isClosed_compl

theorem isClosed_exterior : IsClosed (exterior sign W R hscope) :=
  (isOpen_iUnion fun k => isOpen_wideOpen sign W R hscope k).isClosed_compl

/-! ## Clause 2 (exact closed cover) -/

include hr hRW in
theorem cut_eq : cut sign = exterior sign W R hscope ∪ ⋃ k, annulus sign W R hscope k := by
  ext x
  constructor
  · intro hx
    by_cases hext : x ∈ exterior sign W R hscope
    · exact Or.inl hext
    · right
      have hw : x ∈ ⋃ k, wideOpen sign W R hscope k := not_not.mp hext
      obtain ⟨k,p,hp,rfl⟩ := mem_iUnion.mp hw
      refine mem_iUnion.mpr ⟨k,p,⟨?_,hp.le⟩,rfl⟩
      by_contra hlt
      apply hx
      refine mem_iUnion.mpr ⟨k,?_⟩
      rw [inner_eq sign W hscope k ((hr k).trans (hRW k))]
      exact ⟨p,lt_of_not_ge hlt,rfl⟩
  · rintro (hx|hx)
    · intro hin
      obtain ⟨k,hk⟩ := mem_iUnion.mp hin
      rw [inner_eq sign W hscope k ((hr k).trans (hRW k))] at hk
      obtain ⟨p,hp,rfl⟩ := hk
      exact hx (mem_iUnion.mpr ⟨k,p,hp.trans (hr k),rfl⟩)
    · obtain ⟨k,p,⟨hp1,_⟩,rfl⟩ := mem_iUnion.mp hx
      intro hin
      obtain ⟨j,hj⟩ := mem_iUnion.mp hin
      rw [inner_eq sign W hscope j ((hr j).trans (hRW j))] at hj
      obtain ⟨q,hq,he⟩ := hj
      by_cases hkj : k = j
      · subst hkj
        obtain rfl := (isOpenEmbedding_widePositiveChart sign k (W k) (hscope k)).injective he
        exact absurd hq (not_lt.mpr hp1)
      · exact disjoint_left.mp (ActualMultiportCoreNDR.wideCharts_disjoint sign hkj (W k) (W j) (hscope k) (hscope j))
          ⟨p,rfl⟩ ⟨q,he⟩

/-! ## Clause 3 (exact intersections) -/

include hr in
theorem annulus_inter_exterior (k : Fin n) :
    annulus sign W R hscope k ∩ exterior sign W R hscope = rim sign W R hscope k := by
  ext x
  constructor
  · rintro ⟨⟨p,⟨_,hp2⟩,rfl⟩,hext⟩
    exact ⟨p,le_antisymm hp2 (not_lt.mp fun hlt => hext (mem_iUnion.mpr ⟨k,p,hlt,rfl⟩)),rfl⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨⟨p,⟨(hr k).le.trans hp.ge,hp.le⟩,rfl⟩,?_⟩
    intro hin
    obtain ⟨j,q,hq,he⟩ := mem_iUnion.mp hin
    by_cases hkj : j = k
    · subst hkj
      obtain rfl := (isOpenEmbedding_widePositiveChart sign j (W j) (hscope j)).injective he
      have hq' : ‖(q.2 : Plane)‖ < R j := hq
      rw [hp] at hq'
      exact lt_irrefl _ hq'
    · exact disjoint_left.mp (ActualMultiportCoreNDR.wideCharts_disjoint sign hkj (W j) (W k) (hscope j) (hscope k))
        ⟨q,rfl⟩ ⟨p,he.symm⟩

theorem annulus_disjoint (k j : Fin n) (hkj : k ≠ j) :
    Disjoint (annulus sign W R hscope k) (annulus sign W R hscope j) :=
  (ActualMultiportCoreNDR.wideCharts_disjoint sign hkj (W k) (W j) (hscope k) (hscope j)).mono
    (image_subset_range _ _) (image_subset_range _ _)

/-! ## Clause 4 (the literal annulus parameterization) -/

/-- The annular radius `r_k + (R_k − r_k)·u`. -/
def annRadius (k : Fin n) (u : unitInterval) : ℝ :=
  ExplicitFiniteGeneratorTubes.radius sign k + (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (u : ℝ)

include hr in
theorem annRadius_bounds (k : Fin n) (u : unitInterval) :
    ExplicitFiniteGeneratorTubes.radius sign k ≤ annRadius sign R k u ∧ annRadius sign R k u ≤ R k := by
  have h := hr k
  have hu0 := u.property.1
  have hu1 := u.property.2
  constructor
  · dsimp [annRadius]; nlinarith
  · dsimp [annRadius]; nlinarith

theorem norm_annPoint (k : Fin n) (θ : sphere (0 : Plane) 1) (u : unitInterval)
    (hpos : 0 ≤ annRadius sign R k u) :
    ‖annRadius sign R k u • (θ : Plane)‖ = annRadius sign R k u := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos,mem_sphere_zero_iff_norm.mp θ.property,mul_one]

include hr hRW in
theorem annPoint_mem (k : Fin n) (θ : sphere (0 : Plane) 1) (u : unitInterval) :
    annRadius sign R k u • (θ : Plane) ∈ ball (0 : Plane) (W k) := by
  have hb := annRadius_bounds sign R hr k u
  rw [mem_ball_zero_iff,norm_annPoint sign R k θ u
    ((ExplicitFiniteGeneratorTubes.radius_pos sign k).le.trans hb.1)]
  exact hb.2.trans_lt (hRW k)

/-- The source set of `annulus k` in chart coordinates. -/
def annSource (k : Fin n) : Set (TubeCoordinates (W k)) :=
  {p | ExplicitFiniteGeneratorTubes.radius sign k ≤ ‖(p.2 : Plane)‖ ∧ ‖(p.2 : Plane)‖ ≤ R k}

/-- An explicit polar homeomorphism `loopCircle × (sphere 1 × I) ≃ₜ annSource k`. -/
def annParam (k : Fin n) : (loopCircle × (sphere (0 : Plane) 1 × unitInterval)) ≃ₜ annSource sign W R k where
  toFun x := ⟨(x.1,⟨annRadius sign R k x.2.2 • (x.2.1 : Plane),annPoint_mem sign W R hr hRW k x.2.1 x.2.2⟩),by
    have hb := annRadius_bounds sign R hr k x.2.2
    change ExplicitFiniteGeneratorTubes.radius sign k ≤ ‖annRadius sign R k x.2.2 • (x.2.1 : Plane)‖ ∧
      ‖annRadius sign R k x.2.2 • (x.2.1 : Plane)‖ ≤ R k
    rw [norm_annPoint sign R k x.2.1 x.2.2 ((ExplicitFiniteGeneratorTubes.radius_pos sign k).le.trans hb.1)]
    exact hb⟩
  invFun s := (s.val.1,(⟨‖(s.val.2 : Plane)‖⁻¹ • (s.val.2 : Plane),by
      have hpos : 0 < ‖(s.val.2 : Plane)‖ := (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans_le s.property.1
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hpos.ne']⟩,
    ⟨(‖(s.val.2 : Plane)‖ - ExplicitFiniteGeneratorTubes.radius sign k) / (R k - ExplicitFiniteGeneratorTubes.radius sign k),
      div_nonneg (sub_nonneg.mpr s.property.1) (sub_pos.mpr (hr k)).le,
      (div_le_one (sub_pos.mpr (hr k))).mpr (by linarith [s.property.2])⟩))
  left_inv x := by
    have hb := annRadius_bounds sign R hr k x.2.2
    have hpos : 0 < annRadius sign R k x.2.2 := (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans_le hb.1
    have hn := norm_annPoint sign R k x.2.1 x.2.2 hpos.le
    have hden : R k - ExplicitFiniteGeneratorTubes.radius sign k ≠ 0 := (sub_pos.mpr (hr k)).ne'
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · apply Subtype.ext
      change ‖annRadius sign R k x.2.2 • (x.2.1 : Plane)‖⁻¹ • (annRadius sign R k x.2.2 • (x.2.1 : Plane)) = _
      rw [hn,inv_smul_smul₀ hpos.ne']
    · apply Subtype.ext
      change (‖annRadius sign R k x.2.2 • (x.2.1 : Plane)‖ - ExplicitFiniteGeneratorTubes.radius sign k) /
        (R k - ExplicitFiniteGeneratorTubes.radius sign k) = _
      rw [hn]
      dsimp [annRadius]
      field_simp
      ring
  right_inv s := by
    have hpos : 0 < ‖(s.val.2 : Plane)‖ := (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans_le s.property.1
    have hden : R k - ExplicitFiniteGeneratorTubes.radius sign k ≠ 0 := (sub_pos.mpr (hr k)).ne'
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    change annRadius sign R k ⟨_,_⟩ • (‖(s.val.2 : Plane)‖⁻¹ • (s.val.2 : Plane)) = (s.val.2 : Plane)
    have hr' : annRadius sign R k ⟨(‖(s.val.2 : Plane)‖ - ExplicitFiniteGeneratorTubes.radius sign k) /
        (R k - ExplicitFiniteGeneratorTubes.radius sign k),
        div_nonneg (sub_nonneg.mpr s.property.1) (sub_pos.mpr (hr k)).le,
        (div_le_one (sub_pos.mpr (hr k))).mpr (by linarith [s.property.2])⟩ = ‖(s.val.2 : Plane)‖ := by
      dsimp [annRadius]
      field_simp
      ring
    rw [hr',smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  continuous_invFun := by
    have hv : Continuous (fun s : annSource sign W R k => (s.val.2 : Plane)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hn : Continuous (fun s : annSource sign W R k => ‖(s.val.2 : Plane)‖) := continuous_norm.comp hv
    refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.prodMk ?_ ?_)
    · exact ((hn.inv₀ fun s => ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans_le s.property.1).ne').smul
        hv).subtype_mk _
    · exact ((hn.sub continuous_const).div_const _).subtype_mk _

theorem range_annChart (k : Fin n) :
    range (fun s : annSource sign W R k => widePositiveChart sign k (W k) (hscope k) s.val) =
      annulus sign W R hscope k := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s.val,s.property,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩

/-- The literal annulus homeomorphism. -/
def annulusHomeomorph (k : Fin n) :
    (loopCircle × (sphere (0 : Plane) 1 × unitInterval)) ≃ₜ annulus sign W R hscope k :=
  (annParam sign W R hr hRW k).trans
    ((((isOpenEmbedding_widePositiveChart sign k (W k) (hscope k)).isEmbedding.comp
      IsEmbedding.subtypeVal).toHomeomorph).trans (Homeomorph.setCongr (range_annChart sign W R hscope k)))

theorem annulusHomeomorph_apply (k : Fin n) (z : loopCircle) (θ : sphere (0 : Plane) 1) (u : unitInterval)
    (h : annRadius sign R k u • (θ : Plane) ∈ ball (0 : Plane) (W k)) :
    ((annulusHomeomorph sign W R hscope hr hRW k (z,(θ,u)) : ActualReembeddingContract.PositiveBoundary sign)) =
      widePositiveChart sign k (W k) (hscope k) (z,⟨annRadius sign R k u • (θ : Plane),h⟩) :=
  rfl

include hr hRW in
theorem isCompact_annulus (k : Fin n) : IsCompact (annulus sign W R hscope k) := by
  have h : IsCompact (range (fun x => ((annulusHomeomorph sign W R hscope hr hRW k x : annulus sign W R hscope k) :
      ActualReembeddingContract.PositiveBoundary sign))) :=
    isCompact_range ((continuous_subtype_val).comp (annulusHomeomorph sign W R hscope hr hRW k).continuous)
  have he : range (fun x => ((annulusHomeomorph sign W R hscope hr hRW k x : annulus sign W R hscope k) :
      ActualReembeddingContract.PositiveBoundary sign)) = annulus sign W R hscope k := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (annulusHomeomorph sign W R hscope hr hRW k x).property
    · intro hy
      exact ⟨(annulusHomeomorph sign W R hscope hr hRW k).symm ⟨y,hy⟩,by simp⟩
  rw [he] at h
  exact h

end

/-! ## Clause 5 (admissible scalar radii exist) -/

theorem admissible_radii {n : ℕ} (sign : Fin n → Bool) :
    ∃ W R : Fin n → ℝ,
      (∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) ∧ (∀ k, R k < W k) ∧
      ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k := by
  let W : Fin n → ℝ := fun k => (exists_original_larger_radius sign k).choose
  have hW := fun k => (exists_original_larger_radius sign k).choose_spec
  refine ⟨W,fun k => (ExplicitFiniteGeneratorTubes.radius sign k + W k)/2,fun k => ?_,fun k => ?_,fun k => (hW k).2⟩
  · have := (hW k).1; linarith
  · have := (hW k).1; linarith

end Poincare4D.ActualMultiportAnnularProof

namespace Poincare4D.ActualMultiportAnnularProof
open Poincare4D.ActualMultiportAnnularNext

/-- **The frozen target.** -/
theorem annularCoverTarget_holds : annularCoverTarget := by
  refine ⟨?_,fun n sign => admissible_radii sign⟩
  intro n sign W R hr hRW hscope
  exact ⟨fun k => ⟨isOpen_inner sign W R hscope hr hRW k,isOpen_wideOpen sign W R hscope k,
      isCompact_annulus sign W R hscope hr hRW k,(isCompact_annulus sign W R hscope hr hRW k).isClosed⟩,
    isClosed_cut sign W R hscope hr hRW,isClosed_exterior sign W R hscope,cut_eq sign W R hscope hr hRW,
    annulus_inter_exterior sign W R hscope hr,annulus_disjoint sign W R hscope,
    fun k => ⟨fun θ u => mem_ball_zero_iff.mp (annPoint_mem sign W R hr hRW k θ u),
      annulusHomeomorph sign W R hscope hr hRW k,
      fun z θ u h => annulusHomeomorph_apply sign W R hscope hr hRW k z θ u h⟩⟩

end Poincare4D.ActualMultiportAnnularProof

#print axioms Poincare4D.ActualMultiportAnnularProof.annularCoverTarget_holds
