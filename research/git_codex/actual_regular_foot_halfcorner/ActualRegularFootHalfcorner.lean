import OriginalRegularFootCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRegularFootHalfcorner
open ProperCobordism OriginalCountableMorseDecomposition ProperMorseSlabCrossing

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Compactness supplies a true positive original inward thickness, with an
independent upper bound; no germ-neighborhood containment is assumed. -/
private theorem exists_bounded_original_bottom_half (R : OriginalRealization U)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (h : K→P) (hh : Continuous h)
    (δ : ℝ) (hδ : 0<δ) :
    ∃e:unitInterval, 0<(e:ℝ) ∧ (e:ℝ)<1 ∧ (e:ℝ)≤δ ∧
      ∀q:K×unitInterval,
        bottomHalf U h e q∈R.data.bottom_neighborhood ∧
        R.function (bottomHalf U h e q)=R.bottom_function (h q.1)+(e:ℝ)*(q.2:ℝ)/2 := by
  let F : K×unitInterval→CappedCylinder (U:Set P) := bottomRay U h
  have hF : Continuous F := by
    unfold F bottomRay
    fun_prop
  have hz (q:K) : F (q,0)∈R.data.bottom_neighborhood := by
    have he : F (q,0)=bottom (U:Set P) (h q) := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      norm_num [F,bottomRay,bottom]
    rw [he]
    exact R.data.bottom_in ⟨h q,rfl⟩
  have hev : ∀ᶠt:unitInterval in 𝓝 0,∀q∈(univ:Set K),
      F (q,t)∈R.data.bottom_neighborhood := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro q _
    exact (R.data.bottom_open.preimage
      (hF.comp (continuous_snd.prodMk continuous_fst))).mem_nhds (hz q)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hev
  let e : unitInterval := ⟨min δ (min (r/2) (1/2)),by
    constructor
    · exact le_min hδ.le (le_min (half_pos hr).le (by norm_num))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)⟩
  have he : 0<(e:ℝ) := lt_min hδ (lt_min (half_pos hr) (by norm_num))
  have he1 : (e:ℝ)<1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  refine ⟨e,he,he1,min_le_left _ _,?_⟩
  intro q
  let t : unitInterval := ⟨(e:ℝ)*(q.2:ℝ),by
    constructor
    · exact mul_nonneg e.property.1 q.2.property.1
    · exact (mul_le_of_le_one_right e.property.1 q.2.property.2).trans e.property.2⟩
  have ht : dist t 0<r := by
    change dist ((e:ℝ)*(q.2:ℝ)) 0<r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg e.property.1 q.2.property.1)]
    have hle : (e:ℝ)≤r/2 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [q.2.property.1,q.2.property.2]
  have hmem : bottomHalf U h e q∈R.data.bottom_neighborhood :=
    hball ht q.1 (mem_univ _)
  refine ⟨hmem,?_⟩
  exact R.data.bottom_form hmem

abbrev FootCornerBox (z : FootEuclidean3) (δ : ℝ) :=
  Icc (-δ) δ × Metric.closedBall z δ

/-- The actual coordinate shear fits in the independently selected wide box. -/
def compensatedFootParameters (a : ℝ) (z : FootEuclidean3) (δ : ℝ) (hδ : 0<δ)
    (e : unitInterval) (heδ : (e:ℝ)≤δ)
    (q : FootCornerBox z δ × unitInterval) : WideFootBox a z δ × unitInterval :=
  ((⟨a+q.1.1.val-(e:ℝ)*(q.2:ℝ)/2,by
      have ht0 : 0≤(e:ℝ)*(q.2:ℝ) := mul_nonneg e.property.1 q.2.property.1
      have hte : (e:ℝ)*(q.2:ℝ)≤(e:ℝ) :=
        mul_le_of_le_one_right e.property.1 q.2.property.2
      constructor <;> linarith [q.1.1.property.1,q.1.1.property.2]⟩,
    ⟨q.1.2.val,q.1.2.property.trans (by linarith : δ≤2*δ)⟩),q.2)

theorem continuous_compensatedFootParameters (a : ℝ) (z : FootEuclidean3)
    (δ : ℝ) (hδ : 0<δ) (e : unitInterval) (heδ : (e:ℝ)≤δ) :
    Continuous (compensatedFootParameters a z δ hδ e heδ) := by
  unfold compensatedFootParameters
  fun_prop

theorem isClosedEmbedding_compensatedFootParameters (a : ℝ) (z : FootEuclidean3)
    (δ : ℝ) (hδ : 0<δ) (e : unitInterval) (heδ : (e:ℝ)≤δ) :
    IsClosedEmbedding (compensatedFootParameters a z δ hδ e heδ) := by
  apply (continuous_compensatedFootParameters a z δ hδ e heδ).isClosedEmbedding
  intro p q hpq
  have ht := congrArg (fun r:WideFootBox a z δ×unitInterval=>r.2) hpq
  change p.2=q.2 at ht
  have hz := congrArg (fun r:WideFootBox a z δ×unitInterval=>r.1.2.val) hpq
  change p.1.2.val=q.1.2.val at hz
  have hh := congrArg (fun r:WideFootBox a z δ×unitInterval=>r.1.1.val) hpq
  change a+p.1.1.val-(e:ℝ)*(p.2:ℝ)/2=a+q.1.1.val-(e:ℝ)*(q.2:ℝ)/2 at hh
  rw [ht] at hh
  exact Prod.ext (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext hz)) ht

def compensatedFootMap (χ : FootCoordinates P) (a : ℝ) (z : FootEuclidean3)
    (δ : ℝ) (hδ : 0<δ) (e : unitInterval) (heδ : (e:ℝ)≤δ)
    (q : FootCornerBox z δ × unitInterval) : CappedCylinder (U:Set P) :=
  bottomHalf U (wideFootInverse χ a z δ) e
    (compensatedFootParameters a z δ hδ e heδ q)

def footCornerOrigin (z : FootEuclidean3) (δ : ℝ) (hδ : 0<δ) :
    FootCornerBox z δ :=
  (⟨0,by constructor <;> linarith⟩,⟨z,Metric.mem_closedBall_self hδ.le⟩)

/-- Actual original data produced at one prescribed regular bottom foot.
The entire closed five-dimensional corner box is embedded in the SAME W. -/
structure OriginalFootHalfcornerData (R : OriginalRealization U) (n : ℕ) (p : P) where
  chart : FootCoordinates P
  point_source : p∈chart.source
  point_height : (chart p).1=R.inputs.level n
  chart_height : ∀y∈chart.source,(chart y).1=R.bottom_function y
  radius : ℝ
  radius_pos : 0<radius
  wide_target : ∀q:WideFootBox (R.inputs.level n) (chart p).2 radius,
    wideFootPoint q∈chart.target
  wide_embedding : IsClosedEmbedding
    (wideFootInverse chart (R.inputs.level n) (chart p).2 radius)
  thickness : unitInterval
  thickness_pos : 0<(thickness:ℝ)
  thickness_lt_one : (thickness:ℝ)<1
  thickness_le_radius : (thickness:ℝ)≤radius
  map : FootCornerBox (chart p).2 radius × unitInterval→CappedCylinder (U:Set P)
  formula : ∀q,map q=compensatedFootMap chart (R.inputs.level n) (chart p).2
    radius radius_pos thickness thickness_le_radius q
  embedding : IsClosedEmbedding map
  in_bottom_neighborhood : ∀q,map q∈R.data.bottom_neighborhood
  base_in_source : ∀q,
    chart.symm (wideFootPoint (compensatedFootParameters (R.inputs.level n)
      (chart p).2 radius radius_pos thickness thickness_le_radius q).1)∈chart.source
  height : ∀q,R.function (map q)=R.inputs.level n+q.1.1.val
  bottom_iff : ∀q,map q∈range (bottom (U:Set P)) ↔ q.2=0
  avoids_top : ∀q,map q∉range (top (U:Set P))
  zero : ∀q:FootCornerBox (chart p).2 radius,
    map (q,0)=bottom (U:Set P) (chart.symm (R.inputs.level n+q.1.val,q.2.val))
  center : map (footCornerOrigin (chart p).2 radius radius_pos,0)=bottom (U:Set P) p

/-- From SAME R and the prescribed original regular-level foot alone,
produce the true height-compensated native closed corner box. This is local
foot geometry, without assuming an arc, tube or relative-handle exchange. -/
theorem exists_original_regular_foot_halfcorner (R : OriginalRealization U)
    (n : ℕ) (p : P) (hp : R.bottom_function p=R.inputs.level n) :
    Nonempty (OriginalFootHalfcornerData R n p) := by
  obtain ⟨χ,hpχ,hχp,hχ,δ,hδ,hbox,hwide⟩ :=
    exists_original_wide_foot_coordinates R n p hp
  let a : ℝ := R.inputs.level n
  let z : FootEuclidean3 := (χ p).2
  let h : WideFootBox a z δ→P := wideFootInverse χ a z δ
  have hh : Continuous h := continuous_wideFootInverse χ a z δ hbox
  obtain ⟨e,he,he1,heδ,hgerm⟩ := exists_bounded_original_bottom_half R h hh δ hδ
  let Ψ : FootCornerBox z δ×unitInterval→CappedCylinder (U:Set P) :=
    compensatedFootMap χ a z δ hδ e heδ
  have hΨ : IsClosedEmbedding Ψ :=
    (isClosedEmbedding_bottomHalf U h hh hwide.injective e he).comp
      (isClosedEmbedding_compensatedFootParameters a z δ hδ e heδ)
  have htime (q:FootCornerBox z δ×unitInterval) :
      ((Ψ q).val.2:ℝ)=(e:ℝ)*(q.2:ℝ)/2 := rfl
  have hzero (q:FootCornerBox z δ) :
      Ψ (q,0)=bottom (U:Set P) (χ.symm (a+q.1.val,q.2.val)) := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change χ.symm (a+q.1.val-(e:ℝ)*0/2,q.2.val)=χ.symm (a+q.1.val,q.2.val)
      simp only [mul_zero,zero_div,sub_zero]
    · apply Subtype.ext
      change (e:ℝ)*0/2=0
      ring
  have hheight (q:FootCornerBox z δ×unitInterval) :
      R.function (Ψ q)=a+q.1.1.val := by
    let v := (compensatedFootParameters a z δ hδ e heδ q).1
    have hbase : R.bottom_function (h v)=(wideFootPoint v).1 := by
      change R.bottom_function (χ.symm (wideFootPoint v))=(wideFootPoint v).1
      exact (hχ _ (χ.map_target (hbox v))).symm.trans
        (congrArg Prod.fst (χ.right_inv (hbox v)))
    calc
      R.function (Ψ q)=R.bottom_function (h v)+(e:ℝ)*(q.2:ℝ)/2 :=
        (hgerm (compensatedFootParameters a z δ hδ e heδ q)).2
      _ = (a+q.1.1.val-(e:ℝ)*(q.2:ℝ)/2)+(e:ℝ)*(q.2:ℝ)/2 := by
        rw [hbase]
        rfl
      _ = a+q.1.1.val := by ring
  have hbottom (q:FootCornerBox z δ×unitInterval) :
      Ψ q∈range (bottom (U:Set P)) ↔ q.2=0 := by
    constructor
    · rintro ⟨x,hx⟩
      have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
      have ht' : 0=(e:ℝ)*(q.2:ℝ)/2 := ht
      apply Subtype.ext
      change (q.2:ℝ)=0
      nlinarith
    · intro ht
      have hq : q=(q.1,0) := Prod.ext rfl ht
      rw [hq]
      exact ⟨χ.symm (a+q.1.1.val,q.1.2.val),(hzero q.1).symm⟩
  have htop (q:FootCornerBox z δ×unitInterval) :
      Ψ q∉range (top (U:Set P)) := by
    rintro ⟨x,hx⟩
    have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
    have ht' : 1=(e:ℝ)*(q.2:ℝ)/2 := ht
    have hle := mul_le_of_le_one_right e.property.1 q.2.property.2
    nlinarith
  have hcenter : χ.symm (a,z)=p := by
    have hc : (a,z)=χ p := Prod.ext hχp.symm rfl
    exact (congrArg χ.symm hc).trans (χ.left_inv hpχ)
  refine ⟨{
    chart := χ
    point_source := hpχ
    point_height := hχp
    chart_height := hχ
    radius := δ
    radius_pos := hδ
    wide_target := hbox
    wide_embedding := hwide
    thickness := e
    thickness_pos := he
    thickness_lt_one := he1
    thickness_le_radius := heδ
    map := Ψ
    formula := fun _=>rfl
    embedding := hΨ
    in_bottom_neighborhood := fun q=>(hgerm (compensatedFootParameters a z δ hδ e heδ q)).1
    base_in_source := fun q=>χ.map_target (hbox _)
    height := hheight
    bottom_iff := hbottom
    avoids_top := htop
    zero := hzero
    center := ?_ }⟩
  calc
    Ψ (footCornerOrigin z δ hδ,0)=bottom (U:Set P) (χ.symm (a,z)) := by
      simpa only [footCornerOrigin,add_zero] using hzero (footCornerOrigin z δ hδ)
    _ = bottom (U:Set P) p := congrArg (bottom (U:Set P)) hcenter

end Poincare4D.ActualRegularFootHalfcorner
