import ActualRetainedFootPreimage

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTopRegularFootHalfcorner
open ProperCobordism OriginalCountableMorseDecomposition ProperMorseSlabCrossing
  ActualRegularFootHalfcorner ActualFilledRegularTailIdentity
  ActualClosedTailCompactRegion RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Genuine original regular product coordinates at the prescribed physical
top level point; no chart is a supplied input. -/
theorem exists_original_top_regular_foot_coordinates (R : OriginalRealization U)
    (n : ℕ) (p : U) (hp : R.top_function p=R.inputs.level n) :
    ∃χ:FootCoordinates U, p∈χ.source ∧ (χ p).1=R.inputs.level n ∧
      ∀y∈χ.source,(χ y).1=R.top_function y := by
  have hreg : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.top_function p≠0 := by
    exact R.inputs.top_regular n p
      ⟨by rw [hp],by rw [hp]; exact (R.inputs.lower n).le⟩
  obtain ⟨χ,hpχ,_hsub,hχ⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_product_coordinates_of_contMDiffOn
      (I:=𝓘(ℝ,Euclidean4)) (m:=3) (by simp [Euclidean4])
      isOpen_univ R.data.top_smooth.contMDiffOn (mem_univ p) hreg
  exact ⟨χ,hpχ,(hχ p hpχ).trans hp,hχ⟩

/-- A genuine positive compact coordinate box, selected from the true open
target of the original top regular chart. -/
theorem exists_original_top_wide_foot_coordinates (R : OriginalRealization U)
    (n : ℕ) (p : U) (hp : R.top_function p=R.inputs.level n) :
    ∃χ:FootCoordinates U, p∈χ.source ∧ (χ p).1=R.inputs.level n ∧
      (∀y∈χ.source,(χ y).1=R.top_function y) ∧
      ∃δ:ℝ,0<δ ∧
        (∀q:WideFootBox (R.inputs.level n) (χ p).2 δ,wideFootPoint q∈χ.target) ∧
        IsClosedEmbedding (wideFootInverse χ (R.inputs.level n) (χ p).2 δ) := by
  obtain ⟨χ,hpχ,hχp,hχ⟩ := exists_original_top_regular_foot_coordinates R n p hp
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (χ.open_target.mem_nhds (χ.map_source hpχ))
  let δ : ℝ := r/4
  have hδ : 0<δ := by dsimp [δ];positivity
  have hbox (q:WideFootBox (R.inputs.level n) (χ p).2 δ) :
      wideFootPoint q∈χ.target := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq]
    apply max_lt
    · change dist q.1.val (χ p).1<r
      rw [hχp,Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [q.1.property.1],by linarith [q.1.property.2]⟩).trans_lt
        (by dsimp [δ];linarith : 2*δ<r)
    · have hq : dist q.2.val (χ p).2≤2*δ := q.2.property
      exact hq.trans_lt (by dsimp [δ];linarith)
  exact ⟨χ,hpχ,hχp,hχ,δ,hδ,hbox,
    isClosedEmbedding_wideFootInverse χ _ _ δ hbox⟩

/-- The actual top coordinate shear fits in the independently selected wide box. -/
def topCompensatedFootMap (χ : FootCoordinates U) (a : ℝ) (z : FootEuclidean3)
    (δ : ℝ) (hδ : 0<δ) (e : unitInterval) (heδ : (e:ℝ)≤δ)
    (q : FootCornerBox z δ × unitInterval) : CappedCylinder (U:Set P) :=
  topHalf U (wideFootInverse χ a z δ) e
    (compensatedFootParameters a z δ hδ e heδ q)

/-- Compactness supplies a true positive original inward thickness at the
physical top end, with an independent upper bound; no germ-neighborhood
containment and no ambient-subset inclusion is assumed. -/
private theorem exists_bounded_original_top_half (R : OriginalRealization U)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (h : K→U) (hh : Continuous h)
    (δ : ℝ) (hδ : 0<δ) :
    ∃e:unitInterval, 0<(e:ℝ) ∧ (e:ℝ)<1 ∧ (e:ℝ)≤δ ∧
      ∀q:K×unitInterval,
        topHalf U h e q∈R.data.top_neighborhood ∧
        R.function (topHalf U h e q)=R.top_function (h q.1)+(e:ℝ)*(q.2:ℝ)/2 := by
  let F : K×unitInterval→CappedCylinder (U:Set P) := topRay U h
  have hF : Continuous F := by
    unfold F topRay
    fun_prop
  have hz (q:K) : F (q,0)∈R.data.top_neighborhood := by
    have he : F (q,0)=top (U:Set P) (h q) := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      norm_num [F,topRay,top]
    rw [he]
    exact R.data.top_in ⟨h q,rfl⟩
  have hev : ∀ᶠt:unitInterval in 𝓝 0,∀q∈(univ:Set K),
      F (q,t)∈R.data.top_neighborhood := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro q _
    exact (R.data.top_open.preimage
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
  have hmem : topHalf U h e q∈R.data.top_neighborhood :=
    hball ht q.1 (mem_univ _)
  refine ⟨hmem,?_⟩
  have hform := R.data.top_form hmem
  rw [hform]
  change (if hp : (h q.1).val∈U then
    R.top_function ⟨(h q.1).val,hp⟩+(1-(1-(e:ℝ)*(q.2:ℝ)/2)) else 0)=
      R.top_function (h q.1)+(e:ℝ)*(q.2:ℝ)/2
  rw [dite_eq_left (h q.1).property]
  ring

/-- Actual original top data produced at one prescribed regular top foot.
The entire closed five-dimensional corner box is embedded in the SAME capped W,
entirely inside the ORIGINAL top product-germ neighborhood. -/
structure OriginalTopFootHalfcornerData (R : OriginalRealization U) (n : ℕ) (p : U) where
  chart : FootCoordinates U
  point_source : p∈chart.source
  point_height : (chart p).1=R.inputs.level n
  chart_height : ∀y∈chart.source,(chart y).1=R.top_function y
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
  formula : ∀q,map q=topCompensatedFootMap chart (R.inputs.level n) (chart p).2
    radius radius_pos thickness thickness_le_radius q
  base : ∀q,(map q).val.1=
    (chart.symm (R.inputs.level n+q.1.1.val-(thickness:ℝ)*(q.2:ℝ)/2,q.1.2.val)).val
  nativeTime : ∀q,((map q).val.2:ℝ)=1-(thickness:ℝ)*(q.2:ℝ)/2
  embedding : IsClosedEmbedding map
  in_top_neighborhood : ∀q,map q∈R.data.top_neighborhood
  base_in_source : ∀q,
    chart.symm (wideFootPoint (compensatedFootParameters (R.inputs.level n)
      (chart p).2 radius radius_pos thickness thickness_le_radius q).1)∈chart.source
  height : ∀q,R.function (map q)=R.inputs.level n+q.1.1.val
  top_iff : ∀q,map q∈range (top (U:Set P)) ↔ q.2=0
  avoids_bottom : ∀q,map q∉range (bottom (U:Set P))
  zero : ∀q:FootCornerBox (chart p).2 radius,
    map (q,0)=top (U:Set P) (chart.symm (R.inputs.level n+q.1.val,q.2.val))
  center : map (footCornerOrigin (chart p).2 radius radius_pos,0)=top (U:Set P) p

/-- From SAME R and the prescribed original regular top-level foot alone,
produce the true height-compensated native top closed corner box. This is local
foot geometry, without assuming an arc, tube or relative-handle exchange. -/
theorem exists_original_top_regular_foot_halfcorner (R : OriginalRealization U)
    (n : ℕ) (p : U) (hp : R.top_function p=R.inputs.level n) :
    Nonempty (OriginalTopFootHalfcornerData R n p) := by
  obtain ⟨χ,hpχ,hχp,hχ,δ,hδ,hbox,hwide⟩ :=
    exists_original_top_wide_foot_coordinates R n p hp
  let a : ℝ := R.inputs.level n
  let z : FootEuclidean3 := (χ p).2
  let h : WideFootBox a z δ→U := wideFootInverse χ a z δ
  have hh : Continuous h := continuous_wideFootInverse χ a z δ hbox
  obtain ⟨e,he,he1,heδ,hgerm⟩ := exists_bounded_original_top_half R h hh δ hδ
  let Ψ : FootCornerBox z δ×unitInterval→CappedCylinder (U:Set P) :=
    topCompensatedFootMap χ a z δ hδ e heδ
  have hΨ : IsClosedEmbedding Ψ :=
    (isClosedEmbedding_topHalf U h hh hwide.injective e he).comp
      (isClosedEmbedding_compensatedFootParameters a z δ hδ e heδ)
  have hbase (q:FootCornerBox z δ×unitInterval) :
      (Ψ q).val.1=(χ.symm (a+q.1.1.val-(e:ℝ)*(q.2:ℝ)/2,q.1.2.val)).val := rfl
  have htime (q:FootCornerBox z δ×unitInterval) :
      ((Ψ q).val.2:ℝ)=1-(e:ℝ)*(q.2:ℝ)/2 := rfl
  have hzero (q:FootCornerBox z δ) :
      Ψ (q,0)=top (U:Set P) (χ.symm (a+q.1.val,q.2.val)) := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change (χ.symm (a+q.1.val-(e:ℝ)*0/2,q.2.val)).val=
        (χ.symm (a+q.1.val,q.2.val)).val
      simp only [mul_zero,zero_div,sub_zero]
    · apply Subtype.ext
      change 1-(e:ℝ)*0/2=1
      ring
  have hheight (q:FootCornerBox z δ×unitInterval) :
      R.function (Ψ q)=a+q.1.1.val := by
    let v := (compensatedFootParameters a z δ hδ e heδ q).1
    have hbase' : R.top_function (h v)=(wideFootPoint v).1 := by
      change R.top_function (χ.symm (wideFootPoint v))=(wideFootPoint v).1
      exact (hχ _ (χ.map_target (hbox v))).symm.trans
        (congrArg Prod.fst (χ.right_inv (hbox v)))
    calc
      R.function (Ψ q)=R.top_function (h v)+(e:ℝ)*(q.2:ℝ)/2 :=
        (hgerm (compensatedFootParameters a z δ hδ e heδ q)).2
      _ = (a+q.1.1.val-(e:ℝ)*(q.2:ℝ)/2)+(e:ℝ)*(q.2:ℝ)/2 := by
        rw [hbase']
        rfl
      _ = a+q.1.1.val := by ring
  have htop (q:FootCornerBox z δ×unitInterval) :
      Ψ q∈range (top (U:Set P)) ↔ q.2=0 := by
    constructor
    · rintro ⟨x,hx⟩
      have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
      have ht' : (1:ℝ)=1-(e:ℝ)*(q.2:ℝ)/2 := ht
      apply Subtype.ext
      change (q.2:ℝ)=0
      nlinarith [he,q.2.property.1]
    · intro ht
      have hq : q=(q.1,0) := Prod.ext rfl ht
      rw [hq]
      exact ⟨χ.symm (a+q.1.1.val,q.1.2.val),(hzero q.1).symm⟩
  have hbottom (q:FootCornerBox z δ×unitInterval) :
      Ψ q∉range (bottom (U:Set P)) := by
    rintro ⟨x,hx⟩
    have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
    have ht' : (0:ℝ)=1-(e:ℝ)*(q.2:ℝ)/2 := ht
    have hle := mul_le_of_le_one_right e.property.1 q.2.property.2
    nlinarith [he1,hle]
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
    base := hbase
    nativeTime := htime
    embedding := hΨ
    in_top_neighborhood := fun q=>(hgerm (compensatedFootParameters a z δ hδ e heδ q)).1
    base_in_source := fun q=>χ.map_target (hbox _)
    height := hheight
    top_iff := htop
    avoids_bottom := hbottom
    zero := hzero
    center := ?_ }⟩
  calc
    Ψ (footCornerOrigin z δ hδ,0)=top (U:Set P) (χ.symm (a,z)) := by
      simpa only [footCornerOrigin,add_zero] using hzero (footCornerOrigin z δ hδ)
    _ = top (U:Set P) p := congrArg (top (U:Set P)) hcenter


/-- The genuine upper half of an actual original top regular-foot corner box:
the physical normal coordinate is constrained to be nonnegative while the
three-dimensional foot coordinate stays in the same closed ball. -/
abbrev UpperTopFootSource (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) : Type :=
  (Icc (0 : ℝ) D.radius × Metric.closedBall (D.chart p).2 D.radius) × unitInterval

/-- The identity normal-coordinate inclusion of the upper half-box into the
full closed actual top corner box. -/
def upperTopFootInclusion (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p)
    (q : UpperTopFootSource R n p D) :
    FootCornerBox (D.chart p).2 D.radius × unitInterval :=
  ((⟨q.1.1.val,by
      exact ⟨by linarith [D.radius_pos,q.1.1.property.1],q.1.1.property.2⟩⟩,
    q.1.2),q.2)

theorem continuous_upperTopFootInclusion (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) :
    Continuous (upperTopFootInclusion R n p D) := by
  unfold upperTopFootInclusion
  fun_prop

/-- The corner origin of the upper source, obtained by restricting the
actual origin to nonnegative normal coordinate. -/
def upperTopFootOrigin (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) : UpperTopFootSource R n p D :=
  ((⟨0,⟨le_rfl,D.radius_pos.le⟩⟩,
    ⟨(D.chart p).2,Metric.mem_closedBall_self D.radius_pos.le⟩),0)

theorem upperTopFootInclusion_origin (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) :
    upperTopFootInclusion R n p D (upperTopFootOrigin R n p D) =
      (footCornerOrigin (D.chart p).2 D.radius D.radius_pos,0) := by
  apply Prod.ext
  · apply Prod.ext
    · exact Subtype.ext rfl
    · exact Subtype.ext rfl
  · rfl

/-- The actual corner map restricted to the upper source. -/
def upperTopFootMap (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p)
    (q : UpperTopFootSource R n p D) : CappedCylinder (U:Set P) :=
  D.map (upperTopFootInclusion R n p D q)

theorem continuous_upperTopFootMap (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) :
    Continuous (upperTopFootMap R n p D) :=
  D.embedding.continuous.comp (continuous_upperTopFootInclusion R n p D)

theorem upperTopFootMap_origin (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) :
    upperTopFootMap R n p D (upperTopFootOrigin R n p D) = top (U:Set P) p := by
  unfold upperTopFootMap
  rw [upperTopFootInclusion_origin]
  exact D.center

/-- The upper source is a product of two nonempty convex sets and the unit
interval, hence path connected. -/
theorem isPathConnected_upperTopFootSource (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) :
    IsPathConnected (univ : Set (UpperTopFootSource R n p D)) := by
  have hIccpc : PathConnectedSpace (Icc (0 : ℝ) D.radius) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) D.radius).isPathConnected ⟨0,le_rfl,D.radius_pos.le⟩)
  letI := hIccpc
  have hballpc : PathConnectedSpace (Metric.closedBall (D.chart p).2 D.radius) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (D.chart p).2 D.radius).isPathConnected
        ⟨_,Metric.mem_closedBall_self D.radius_pos.le⟩)
  letI := hballpc
  have hIcc : IsPathConnected (univ : Set (Icc (0 : ℝ) D.radius)) :=
    isPathConnected_univ
  have hball : IsPathConnected (univ : Set (Metric.closedBall (D.chart p).2 D.radius)) :=
    isPathConnected_univ
  have hunitpc : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,le_rfl,by norm_num⟩)
  letI := hunitpc
  have hunit : IsPathConnected (univ : Set unitInterval) := isPathConnected_univ
  have hprod : IsPathConnected
      (univ : Set (Icc (0 : ℝ) D.radius × Metric.closedBall (D.chart p).2 D.radius)) := by
    simpa only [Set.univ_prod_univ] using hIcc.prod hball
  have hall : IsPathConnected
      (univ : Set (UpperTopFootSource R n p D)) := by
    simpa only [UpperTopFootSource,Set.univ_prod_univ] using hprod.prod hunit
  exact hall

/-- Every point of the upper source has nonnegative actual total height,
so its image lies in the original closed stage `A`. -/
theorem upperTopFootMap_mem_stage (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p) (q : UpperTopFootSource R n p D) :
    R.inputs.level n ≤ R.function (upperTopFootMap R n p D q) := by
  unfold upperTopFootMap
  rw [D.height (upperTopFootInclusion R n p D q)]
  have hq : 0 ≤ (q.1.1 : ℝ) := q.1.1.property.1
  have hval : ((upperTopFootInclusion R n p D q).1.1 : ℝ) = (q.1.1 : ℝ) := rfl
  linarith

/-- The actual closed top corner map carries the whole upper half-box into the
actual retained component of the prescribed top foot point. This is the genuine
same-`R` retained-tail statement, not a superlevel-only substitute. -/
theorem upperTopFootMap_mem_retained (R : OriginalRealization U) (n : ℕ) (p : U)
    (D : OriginalTopFootHalfcornerData R n p)
    (hx : top (U:Set P) p ∈ retainedSet R n)
    (q : UpperTopFootSource R n p D) :
    upperTopFootMap R n p D q ∈ retainedSet R n := by
  let A : Set (CappedCylinder (U:Set P)) := {w | R.inputs.level n ≤ R.function w}
  have hx' : top (U:Set P) p ∈ RetainedClosedComponents.retained A := hx
  have hsub : range (upperTopFootMap R n p D) ⊆ A := by
    rintro _ ⟨y,rfl⟩
    exact upperTopFootMap_mem_stage R n p D y
  have horigin : top (U:Set P) p ∈ range (upperTopFootMap R n p D) :=
    ⟨upperTopFootOrigin R n p D,upperTopFootMap_origin R n p D⟩
  have hpc : PathConnectedSpace (UpperTopFootSource R n p D) :=
    pathConnectedSpace_iff_univ.mpr (isPathConnected_upperTopFootSource R n p D)
  letI := hpc
  have hcomp : range (upperTopFootMap R n p D) ⊆
      connectedComponentIn A (top (U:Set P) p) :=
    (isPreconnected_range (continuous_upperTopFootMap R n p D)).subset_connectedComponentIn
      horigin hsub
  have hret := RetainedClosedComponents.component_subset_retained (A := A) hx'
  exact hret (hcomp ⟨q,rfl⟩)

/-- Exact actual preimage of the literal retained tail and of its literal
frontier in the SAME original `R`, at the physical top end. The top corner data
is produced internally from the prescribed regular top foot; no component,
collar, path or saturation certificate is an input. -/
theorem exists_actual_retained_top_foot_preimage
    (R : OriginalRealization U) (n : ℕ) (p : U)
    (hp : R.top_function p = R.inputs.level n)
    (hx : top (U:Set P) p ∈ retainedSet R n) :
    ∃ D : OriginalTopFootHalfcornerData R n p,
      (∀ q, D.map q ∈ retainedSet R n ↔ 0 ≤ q.1.1.val) ∧
      (∀ q, D.map q ∈ frontier (retainedSet R n) ↔ q.1.1.val = 0) := by
  obtain ⟨D⟩ := exists_original_top_regular_foot_halfcorner R n p hp
  have hfront := original_retained_frontier_eq_level_inter R n
  have hiff : ∀ q, D.map q ∈ retainedSet R n ↔ 0 ≤ q.1.1.val := by
    intro q
    constructor
    · intro hq
      have hle : R.inputs.level n ≤ R.function (D.map q) := hq.1
      rw [D.height q] at hle
      linarith
    · intro hq
      let u : UpperTopFootSource R n p D :=
        ((⟨q.1.1.val,⟨hq,q.1.1.property.2⟩⟩,q.1.2),q.2)
      have hu : upperTopFootInclusion R n p D u = q := by
        apply Prod.ext
        · apply Prod.ext
          · exact Subtype.ext rfl
          · rfl
        · rfl
      have h := upperTopFootMap_mem_retained R n p D hx u
      simpa only [upperTopFootMap,hu] using h
  have hfrontiff : ∀ q, D.map q ∈ frontier (retainedSet R n) ↔ q.1.1.val = 0 := by
    intro q
    constructor
    · intro hq
      rw [hfront] at hq
      have hlevel : R.function (D.map q) = R.inputs.level n := hq.2
      rw [D.height q] at hlevel
      linarith
    · intro hq
      rw [hfront]
      refine ⟨(hiff q).mpr (by linarith),?_⟩
      change R.function (D.map q) = R.inputs.level n
      rw [D.height q,hq]
      ring
  exact ⟨D,hiff,hfrontiff⟩

end Poincare4D.ActualTopRegularFootHalfcorner
