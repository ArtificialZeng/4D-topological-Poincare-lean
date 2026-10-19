import Poincare4D.HalfSpaceChartBoundary
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.UnitInterval

/-! A genuine local exterior collar constructed from an actual centered
half-space chart, retaining the original boundary points. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.HalfSpaceLocalCollar
open Set Metric Topology unitInterval
abbrev Spatial := HalfSpaceChartBoundary.Spatial
abbrev Tangent := ℝ × ℝ
abbrev Exterior {Z : Type*} [TopologicalSpace Z] (A : Set Z) := (interior A)ᶜ
abbrev Boundary {Z : Type*} [TopologicalSpace Z] (A : Set Z) := frontier A

def boundaryInclusion {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Boundary A → Exterior A :=
  fun x => ⟨x.val,x.property.2⟩

theorem continuous_boundaryInclusion {Z : Type*} [TopologicalSpace Z] (A : Set Z) :
    Continuous (boundaryInclusion A) := continuous_subtype_val.subtype_mk _

theorem mem_range_boundaryInclusion_iff {Z : Type*} [TopologicalSpace Z] (A : Set Z)
    (y : Exterior A) : y ∈ range (boundaryInclusion A) ↔ y.val ∈ Boundary A := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hy
    exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩

def tangent (p : Spatial) : Tangent := (p.1.1,p.2)
def insert (q : Tangent) (s : ℝ) : Spatial := ((q.1,s),q.2)

theorem continuous_tangent : Continuous tangent := by unfold tangent; fun_prop
theorem continuous_insert : Continuous (fun p : Tangent × ℝ => insert p.1 p.2) := by unfold insert; fun_prop

@[simp] theorem tangent_insert (q : Tangent) (s : ℝ) : tangent (insert q s) = q := rfl
@[simp] theorem insert_height (q : Tangent) (s : ℝ) : (insert q s).1.2 = s := rfl

theorem insert_tangent (p : Spatial) : insert (tangent p) p.1.2 = p := rfl

theorem norm_insert_le {a : ℝ} {q : Tangent} {s : ℝ}
    (hq : ‖q‖ ≤ a) (hs : ‖s‖ ≤ a) : ‖insert q s‖ ≤ a := by
  rcases norm_prod_le_iff.mp hq with ⟨h₁,h₂⟩
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h₁,hs⟩,h₂⟩

theorem exists_target_radius {Z : Type*} [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Z Spatial) (x : Z)
    (hx : x ∈ e.source) (hzero : e x = ((0,0),0)) :
    ∃ a : ℝ, 0 < a ∧ closedBall (0:Spatial) a ⊆ e.target := by
  have ht : (0:Spatial) ∈ e.target := by
    have ht := e.map_source hx
    change ((0,0),0) ∈ e.target
    rwa [hzero] at ht
  obtain ⟨ε,hε,hεs⟩ := Metric.isOpen_iff.mp e.open_target 0 ht
  refine ⟨ε/2,by positivity,?_⟩
  exact (closedBall_subset_ball (by linarith)).trans hεs

variable {Z : Type*} [TopologicalSpace Z]
variable (e : OpenPartialHomeomorph Z Spatial) (A : Set Z)
  (hA : ∀ x ∈ e.source, x ∈ A ↔ 0 ≤ (e x).1.2)
  (a : ℝ) (ha : 0 < a) (hbox : closedBall (0:Spatial) a ⊆ e.target)

abbrev Foot := closedBall (0:Tangent) a

def foot (q : Foot a) : Boundary A := by
  have ht : insert q.val 0 ∈ e.target := hbox (mem_closedBall_zero_iff.mpr
    (norm_insert_le (mem_closedBall_zero_iff.mp q.property) (by simpa using ha.le)))
  refine ⟨e.symm (insert q.val 0),?_⟩
  apply (HalfSpaceChartBoundary.mem_frontier_iff e A hA (e.map_target ht)).mpr
  rw [e.right_inv ht]
  rfl

theorem foot_mem_source (q : Foot a) : (foot e A hA a ha hbox q:Z) ∈ e.source := by
  apply e.map_target
  exact hbox (mem_closedBall_zero_iff.mpr
    (norm_insert_le (mem_closedBall_zero_iff.mp q.property) (by simpa using ha.le)))

theorem chart_foot (q : Foot a) : e (foot e A hA a ha hbox q:Z) = insert q.val 0 := by
  apply e.right_inv
  exact hbox (mem_closedBall_zero_iff.mpr
    (norm_insert_le (mem_closedBall_zero_iff.mp q.property) (by simpa using ha.le)))

theorem continuous_foot : Continuous (foot e A hA a ha hbox) := by
  apply Continuous.subtype_mk
  apply e.symm.continuousOn.comp_continuous
  · exact continuous_insert.comp (continuous_subtype_val.prodMk continuous_const)
  · intro q
    exact hbox (mem_closedBall_zero_iff.mpr
      (norm_insert_le (mem_closedBall_zero_iff.mp q.property) (by simpa using ha.le)))

theorem injective_foot : Function.Injective (foot e A hA a ha hbox) := by
  intro q r h
  have he := congrArg (fun y : Boundary A => tangent (e y.val)) h
  apply Subtype.ext
  simpa only [chart_foot,tangent_insert] using he

/-- This is an actual open boundary patch, not a collar datum. -/
def patch : Set (Boundary A) := {x | x.val ∈ e.source ∧ ‖tangent (e x.val)‖ < a}

theorem isOpen_patch : IsOpen (patch e A a) := by
  have ho : IsOpen ({p : Spatial | ‖tangent p‖ < a}) :=
    isOpen_lt (continuous_tangent.norm) continuous_const
  exact (e.isOpen_inter_preimage ho).preimage continuous_subtype_val

theorem patch_subset_range_foot : patch e A a ⊆ range (foot e A hA a ha hbox) := by
  intro x hx
  have hz : (e x.val).1.2 = 0 :=
    (HalfSpaceChartBoundary.mem_frontier_iff e A hA hx.1).mp x.property
  let q : Foot a := ⟨tangent (e x.val),mem_closedBall_zero_iff.mpr hx.2.le⟩
  refine ⟨q,?_⟩
  apply Subtype.ext
  change e.symm (insert (tangent (e x.val)) 0) = x.val
  rw [←hz,insert_tangent,e.left_inv hx.1]

theorem closure_patch_subset_range_foot [T2Space Z] : closure (patch e A a) ⊆
    range (foot e A hA a ha hbox) := by
  exact closure_minimal (patch_subset_range_foot e A hA a ha hbox)
    (isCompact_range (continuous_foot e A hA a ha hbox)).isClosed

variable [T2Space Z]

abbrev ClosedPatch := closure (patch e A a)

include hA ha hbox

theorem closedPatch_mem_source (x : ClosedPatch e A a) : x.val.val ∈ e.source := by
  obtain ⟨q,hq⟩ := closure_patch_subset_range_foot e A hA a ha hbox x.property
  rw [←hq]
  exact foot_mem_source e A hA a ha hbox q

theorem closedPatch_tangent_bound (x : ClosedPatch e A a) : ‖tangent (e x.val.val)‖ ≤ a := by
  obtain ⟨q,hq⟩ := closure_patch_subset_range_foot e A hA a ha hbox x.property
  rw [←hq,chart_foot,tangent_insert]
  exact mem_closedBall_zero_iff.mp q.property

theorem closedPatch_height (x : ClosedPatch e A a) : (e x.val.val).1.2 = 0 :=
  (HalfSpaceChartBoundary.mem_frontier_iff e A hA
    (closedPatch_mem_source e A hA a ha hbox x)).mp x.val.property

def collarCoordinates (p : ClosedPatch e A a × I) : Spatial :=
  insert (tangent (e p.1.val.val)) (-a*(p.2:ℝ))

theorem collarCoordinates_mem_target (p : ClosedPatch e A a × I) :
    collarCoordinates e A a p ∈ e.target := by
  apply hbox
  apply mem_closedBall_zero_iff.mpr
  apply norm_insert_le (closedPatch_tangent_bound e A hA a ha hbox p.1)
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos ha,abs_of_nonneg p.2.property.1]
  nlinarith [p.2.property.2]

def collar (p : ClosedPatch e A a × I) : Exterior A := by
  have ht := collarCoordinates_mem_target e A hA a ha hbox p
  refine ⟨e.symm (collarCoordinates e A a p),?_⟩
  change e.symm (collarCoordinates e A a p) ∉ interior A
  rw [HalfSpaceChartBoundary.mem_interior_iff e A hA (e.map_target ht),e.right_inv ht]
  change ¬0 < -a*(p.2:ℝ)
  nlinarith [p.2.property.1]

theorem collar_chart (p : ClosedPatch e A a × I) :
    e (collar e A hA a ha hbox p:Z) = collarCoordinates e A a p :=
  e.right_inv (collarCoordinates_mem_target e A hA a ha hbox p)

theorem continuous_collar : Continuous (collar e A hA a ha hbox) := by
  apply Continuous.subtype_mk
  apply e.symm.continuousOn.comp_continuous
  · unfold collarCoordinates
    have htan := continuous_tangent.comp
      (e.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_subtype_val).comp
          (continuous_fst : Continuous (fun p : ClosedPatch e A a × I => p.1)))
        (fun p => closedPatch_mem_source e A hA a ha hbox p.1))
    have htime : Continuous (fun p : ClosedPatch e A a × I => -a*(p.2:ℝ)) := by fun_prop
    exact continuous_insert.comp (htan.prodMk htime)
  · exact collarCoordinates_mem_target e A hA a ha hbox

theorem collar_zero (x : ClosedPatch e A a) :
    (collar e A hA a ha hbox (x,0):Z) = x.val.val := by
  change e.symm (insert (tangent (e x.val.val)) (-a*(0:ℝ))) = x.val.val
  rw [mul_zero,←closedPatch_height e A hA a ha hbox x,insert_tangent]
  exact e.left_inv (closedPatch_mem_source e A hA a ha hbox x)

theorem collar_zero_eq_inclusion (x : ClosedPatch e A a) :
    collar e A hA a ha hbox (x,0) = boundaryInclusion A x.val :=
  Subtype.ext (collar_zero e A hA a ha hbox x)

theorem injective_collar : Function.Injective (collar e A hA a ha hbox) := by
  rintro ⟨x,t⟩ ⟨y,s⟩ h
  have hh := congrArg (fun v : Exterior A => e v.val) h
  rw [collar_chart,collar_chart] at hh
  have hxy : tangent (e x.val.val) = tangent (e y.val.val) := by
    simpa only [collarCoordinates,tangent_insert] using congrArg tangent hh
  have hts : -a*(t:ℝ) = -a*(s:ℝ) := congrArg (fun p : Spatial => p.1.2) hh
  have hbase : x = y := by
    apply Subtype.ext
    apply Subtype.ext
    apply e.injOn (closedPatch_mem_source e A hA a ha hbox x)
      (closedPatch_mem_source e A hA a ha hbox y)
    rw [←insert_tangent (e x.val.val),←insert_tangent (e y.val.val),
      closedPatch_height e A hA a ha hbox x,closedPatch_height e A hA a ha hbox y,hxy]
  have htime : t = s := by
    apply Subtype.ext
    nlinarith
  exact Prod.ext hbase htime

theorem collar_mem_boundary_iff (p : ClosedPatch e A a × I) :
    (collar e A hA a ha hbox p:Z) ∈ Boundary A ↔ p.2 = 0 := by
  change (collar e A hA a ha hbox p:Z) ∈ frontier A ↔ p.2 = 0
  have hs : (collar e A hA a ha hbox p:Z) ∈ e.source :=
    e.map_target (collarCoordinates_mem_target e A hA a ha hbox p)
  rw [HalfSpaceChartBoundary.mem_frontier_iff e A hA hs,collar_chart]
  change -a*(p.2:ℝ) = 0 ↔ p.2 = 0
  constructor
  · intro h
    apply Subtype.ext
    change (p.2:ℝ) = 0
    nlinarith
  · intro h
    rw [h]
    simp

/-- The initial strip uses the open boundary patch and strictly less than
full time; the closed patch is retained as the domain of the whole collar. -/
def initialStrip : Set (ClosedPatch e A a × I) :=
  {p | p.1.val ∈ patch e A a ∧ (p.2:ℝ) < 1}

def stripRegion : Set (Exterior A) :=
  {y | y.val ∈ e.source ∧ ‖tangent (e y.val)‖ < a ∧ -a < (e y.val).1.2}

omit hA ha hbox [T2Space Z] in
theorem isOpen_stripRegion : IsOpen (stripRegion e A a) := by
  have ho : IsOpen {p : Spatial | ‖tangent p‖ < a ∧ -a < p.1.2} :=
    (isOpen_lt continuous_tangent.norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_fst))
  exact (e.isOpen_inter_preimage ho).preimage continuous_subtype_val

theorem image_initialStrip : collar e A hA a ha hbox '' initialStrip e A a = stripRegion e A a := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨e.map_target (collarCoordinates_mem_target e A hA a ha hbox p),?_,?_⟩
    · rw [collar_chart]
      exact hp.1.2
    · rw [collar_chart]
      change -a < -a*(p.2:ℝ)
      nlinarith [hp.2]
  · intro hy
    have hh : (e y.val).1.2 ≤ 0 := by
      have hn := y.property
      change y.val ∉ interior A at hn
      rw [HalfSpaceChartBoundary.mem_interior_iff e A hA hy.1] at hn
      exact le_of_not_gt hn
    let q : Foot a := ⟨tangent (e y.val),mem_closedBall_zero_iff.mpr hy.2.1.le⟩
    have hx : foot e A hA a ha hbox q ∈ patch e A a := by
      refine ⟨foot_mem_source e A hA a ha hbox q,?_⟩
      rw [chart_foot,tangent_insert]
      exact hy.2.1
    let x : ClosedPatch e A a := ⟨foot e A hA a ha hbox q,subset_closure hx⟩
    let t : I := ⟨-(e y.val).1.2/a,⟨div_nonneg (by linarith) ha.le,
      (div_le_iff₀ ha).mpr (by linarith [hy.2.2])⟩⟩
    refine ⟨(x,t),⟨hx,?_⟩,?_⟩
    · change -(e y.val).1.2/a < 1
      apply (div_lt_iff₀ ha).mpr
      linarith [hy.2.2]
    · apply Subtype.ext
      apply e.injOn (e.map_target (collarCoordinates_mem_target e A hA a ha hbox (x,t))) hy.1
      rw [e.right_inv (collarCoordinates_mem_target e A hA a ha hbox (x,t))]
      change insert (tangent (e (foot e A hA a ha hbox q:Z)))
        (-a*(-(e y.val).1.2/a)) = e y.val
      rw [chart_foot,tangent_insert]
      have ht : -a*(-(e y.val).1.2/a) = (e y.val).1.2 := by field_simp
      rw [ht]
      exact insert_tangent (e y.val)

theorem isOpen_image_initialStrip : IsOpen (collar e A hA a ha hbox '' initialStrip e A a) := by
  rw [image_initialStrip]
  exact isOpen_stripRegion e A a

theorem isCompact_closedPatch : IsCompact (closure (patch e A a)) :=
  (isCompact_range (continuous_foot e A hA a ha hbox)).of_isClosed_subset isClosed_closure
    (closure_patch_subset_range_foot e A hA a ha hbox)

theorem isClosedEmbedding_collar : IsClosedEmbedding (collar e A hA a ha hbox) := by
  let : CompactSpace (ClosedPatch e A a) := isCompact_iff_compactSpace.mp
    (isCompact_closedPatch e A hA a ha hbox)
  exact (continuous_collar e A hA a ha hbox).isClosedEmbedding
    (injective_collar e A hA a ha hbox)

omit hA ha hbox in
theorem exists_local_collar_of_chart (x : Boundary A) (hx : x.val ∈ e.source)
    (hz : e x.val = ((0,0),0))
    (hA : ∀ y ∈ e.source, y ∈ A ↔ 0 ≤ (e y).1.2) :
    ∃ U : Set (Boundary A), IsOpen U ∧ x ∈ U ∧
      ∃ h : ContinuousMap (closure U × I) (Exterior A),
        IsClosedEmbedding h ∧
        (∀ q : closure U, h (q,0) = boundaryInclusion A q.val) ∧
        (∀ p : closure U × I, (h p:Z) ∈ Boundary A ↔ p.2 = 0) ∧
        IsOpen (h '' {p : closure U × I | p.1.val ∈ U ∧ (p.2:ℝ) < 1}) := by
  obtain ⟨a,ha,hbox⟩ := exists_target_radius e x.val hx hz
  refine ⟨patch e A a,isOpen_patch e A a,⟨hx,?_⟩,
    ⟨collar e A hA a ha hbox,continuous_collar e A hA a ha hbox⟩,
    isClosedEmbedding_collar e A hA a ha hbox,
    collar_zero_eq_inclusion e A hA a ha hbox,collar_mem_boundary_iff e A hA a ha hbox,
    isOpen_image_initialStrip e A hA a ha hbox⟩
  rw [hz]
  simpa [tangent] using ha

end Poincare4D.HalfSpaceLocalCollar
