import H2NA2R2
import H2KMarkIndoorChart

/-! Interior Euclidean 5-balls inside `W U \ cylinderBoundary U` with a
double-radius chart collar and basic point-set topology lemmas. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- Explicit linear equivalence between `ShellE = Euclidean4 × EuclideanSpace ℝ (Fin 1)` and `E5`. -/
def shellToE5 : ShellE ≃L[ℝ] E5 :=
  let e1 : ShellE ≃L[ℝ] ((Fin 4 → ℝ) × (Fin 1 → ℝ)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).prodCongr (EuclideanSpace.equiv (Fin 1) ℝ)
  let e2 : ((Fin 4 → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun p k => if h : k.val < 4 then p.1 ⟨k.val, h⟩ else p.2 0
      invFun := fun f => (fun i => f ⟨i.val, by omega⟩, fun _ => f ⟨4, by omega⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp [i.isLt])
        (funext fun j => by fin_cases j; simp)
      right_inv := fun f => funext fun k => by
        by_cases h : k.val < 4
        · simp [h]
        · have hk : k = ⟨4, by decide⟩ := Fin.ext (by dsimp; omega)
          rw [hk]; simp
      map_add' := fun a b => funext fun k => by
        change (if h : k.val < 4 then (a + b).1 ⟨k.val, h⟩ else (a + b).2 0) =
          (if h : k.val < 4 then a.1 ⟨k.val, h⟩ else a.2 0) +
          (if h : k.val < 4 then b.1 ⟨k.val, h⟩ else b.2 0)
        split_ifs <;> rfl
      map_smul' := fun c a => funext fun k => by
        change (if h : k.val < 4 then (c • a).1 ⟨k.val, h⟩ else (c • a).2 0) =
          c * (if h : k.val < 4 then a.1 ⟨k.val, h⟩ else a.2 0)
        split_ifs <;> rfl
      continuous_toFun := continuous_pi fun k => by
        split_ifs
        · exact (continuous_apply _).comp continuous_fst
        · exact (continuous_apply _).comp continuous_snd
      continuous_invFun := (continuous_pi fun i => continuous_apply _).prodMk
        (continuous_pi fun _ => continuous_apply _) }
  e1.trans (e2.trans (EuclideanSpace.equiv (Fin 5) ℝ).symm)

/-- A smooth interior 5-ball chart inside `W U \ cylinderBoundary U`, with double-radius collar. -/
structure ShellChartBall (U : Opens P) where
  center : W U
  center_off_bdry : center ∉ cylinderBoundary U
  radius : ℝ
  r_pos : 0 < radius
  ball_in_target : ∀ y ∈ Metric.closedBall (shellToE5 (extChartAt nativeModel center center)) (2 * radius),
    shellToE5.symm y ∈ (extChartAt nativeModel center).target
  ball_off_bdry : ∀ y ∈ Metric.closedBall (shellToE5 (extChartAt nativeModel center center)) (2 * radius),
    (extChartAt nativeModel center).symm (shellToE5.symm y) ∉ cylinderBoundary U

namespace ShellChartBall

variable {U : Opens P} (B : ShellChartBall U)

def chart : PartialEquiv (W U) ShellE := extChartAt nativeModel B.center
def y0 : E5 := shellToE5 (B.chart B.center)
def toW (y : E5) : W U := B.chart.symm (shellToE5.symm y)
def toE5 (x : W U) : E5 := shellToE5 (B.chart x)

def ball : Set (W U) := B.toW '' Metric.closedBall B.y0 B.radius
def openBall : Set (W U) := B.toW '' Metric.ball B.y0 B.radius
def sphere : Set (W U) := B.toW '' Metric.sphere B.y0 B.radius
def outerOpen : Set (W U) := B.toW '' Metric.ball B.y0 (2 * B.radius)
def midClosed : Set (W U) := B.toW '' Metric.closedBall B.y0 (3 * B.radius / 2)

theorem toW_continuousOn : ContinuousOn B.toW (Metric.closedBall B.y0 (2 * B.radius)) :=
  (continuousOn_extChartAt_symm B.center).comp shellToE5.symm.continuous.continuousOn
    fun y hy => B.ball_in_target y hy

theorem toW_mem_source {y : E5} (hy : y ∈ Metric.closedBall B.y0 (2 * B.radius)) :
    B.toW y ∈ B.chart.source :=
  B.chart.map_target (B.ball_in_target y hy)

theorem toE5_toW {y : E5} (hy : y ∈ Metric.closedBall B.y0 (2 * B.radius)) :
    B.toE5 (B.toW y) = y := by
  dsimp only [toE5, toW]
  rw [B.chart.right_inv (B.ball_in_target y hy), shellToE5.apply_symm_apply]

theorem toW_toE5 {x : W U} (hx : x ∈ B.chart.source) : B.toW (B.toE5 x) = x := by
  dsimp only [toE5, toW]
  rw [shellToE5.symm_apply_apply, B.chart.left_inv hx]

theorem toW_injOn : InjOn B.toW (Metric.closedBall B.y0 (2 * B.radius)) := fun y₁ hy₁ y₂ hy₂ h => by
  have := congrArg B.toE5 h
  rwa [B.toE5_toW hy₁, B.toE5_toW hy₂] at this

theorem mem_image_iff {S : Set E5} (hS : S ⊆ Metric.closedBall B.y0 (2 * B.radius)) {x : W U} :
    x ∈ B.toW '' S ↔ x ∈ B.chart.source ∧ B.toE5 x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨B.toW_mem_source (hS hy), by rw [B.toE5_toW (hS hy)]; exact hy⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨B.toE5 x, hmem, B.toW_toE5 hx⟩

theorem open_image {S : Set E5} (hSo : IsOpen S) (hS : S ⊆ Metric.closedBall B.y0 (2 * B.radius)) :
    IsOpen (B.toW '' S) := by
  have heq : B.toW '' S = B.chart.source ∩ B.toE5 ⁻¹' S := by
    ext x; exact B.mem_image_iff hS
  rw [heq]
  exact (shellToE5.continuous.comp_continuousOn (continuousOn_extChartAt B.center)).isOpen_inter_preimage
    (isOpen_extChartAt_source B.center) hSo

theorem isOpen_openBall : IsOpen B.openBall :=
  B.open_image Metric.isOpen_ball (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))

theorem isOpen_outerOpen : IsOpen B.outerOpen :=
  B.open_image Metric.isOpen_ball Metric.ball_subset_closedBall

theorem isCompact_ball : IsCompact B.ball :=
  (isCompact_closedBall B.y0 B.radius).image_of_continuousOn
    (B.toW_continuousOn.mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))

theorem isCompact_midClosed : IsCompact B.midClosed :=
  (isCompact_closedBall B.y0 (3 * B.radius / 2)).image_of_continuousOn
    (B.toW_continuousOn.mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))

theorem isCompact_sphere : IsCompact B.sphere :=
  (_root_.isCompact_sphere B.y0 B.radius).image_of_continuousOn
    (B.toW_continuousOn.mono (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))))

theorem openBall_subset_ball : B.openBall ⊆ B.ball :=
  image_mono Metric.ball_subset_closedBall

theorem ball_subset_midClosed : B.ball ⊆ B.midClosed :=
  image_mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))

theorem midClosed_subset_outerOpen : B.midClosed ⊆ B.outerOpen :=
  image_mono (Metric.closedBall_subset_ball (by linarith [B.r_pos]))

theorem center_mem_openBall : B.center ∈ B.openBall :=
  ⟨B.y0, Metric.mem_ball_self B.r_pos, by
    change B.toW (B.toE5 B.center) = B.center
    exact B.toW_toE5 (mem_extChartAt_source B.center)⟩

theorem interior_ball : interior B.ball = B.openBall := by
  refine Subset.antisymm ?_ (interior_maximal B.openBall_subset_ball B.isOpen_openBall)
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := interior_subset hx
  have hlt : dist y B.y0 < B.radius := by
    by_contra hge; push Not at hge
    have heq : dist y B.y0 = B.radius := le_antisymm hy hge
    have hpre : B.toW ⁻¹' interior B.ball ∈ 𝓝 y :=
      (B.toW_continuousOn.continuousAt (Metric.closedBall_mem_nhds_of_mem
        (by rw [Metric.mem_ball, heq]; linarith [B.r_pos]))).preimage_mem_nhds
        (isOpen_interior.mem_nhds hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
    let δ := min (ε / 2) (B.radius / 2)
    have hr : 0 < B.radius := B.r_pos
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    let z : E5 := B.y0 + ((B.radius + δ) / B.radius) • (y - B.y0)
    have hz_dist : dist z B.y0 = B.radius + δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm, heq, div_mul_cancel₀ _ hr.ne']
    have hzy : dist z y < ε := by
      have h1 : z - y = (δ / B.radius) • (y - B.y0) := by
        dsimp only [z]; rw [show (B.radius + δ) / B.radius = 1 + δ / B.radius by field_simp [hr.ne'],
          add_smul, one_smul]; abel
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm, heq, div_mul_cancel₀ _ hr.ne']
      exact (min_le_left _ _).trans_lt (by linarith)
    have hz_in : B.toW z ∈ B.ball := interior_subset (hball hzy)
    obtain ⟨w, hw, hwz⟩ := hz_in
    have h2 : z ∈ Metric.closedBall B.y0 (2 * B.radius) := by
      rw [Metric.mem_closedBall, hz_dist]; linarith [min_le_right (ε / 2) (B.radius / 2)]
    have hzw : w = z := B.toW_injOn (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]) hw) h2 hwz
    rw [hzw, Metric.mem_closedBall, hz_dist] at hw; linarith
  exact ⟨y, hlt, rfl⟩

theorem ball_sdiff_openBall : B.ball \ B.openBall = B.sphere := by
  ext x; constructor
  · rintro ⟨⟨y, hy, rfl⟩, hno⟩
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_sphere]; exact le_antisymm hy (not_lt.1 fun hlt => hno ⟨y, hlt, rfl⟩)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, Metric.sphere_subset_closedBall hy, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩
    have h1 := B.toW_injOn (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])) hz)
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])) hy) hzy
    subst h1; exact (ne_of_lt hz) hy

theorem frontier_ball : frontier B.ball = B.sphere := by
  rw [frontier, B.isCompact_ball.isClosed.closure_eq, B.interior_ball, B.ball_sdiff_openBall]

theorem outerOpen_off_bdry : Disjoint B.outerOpen (cylinderBoundary U) :=
  disjoint_left.2 fun _ ⟨y, hy, hxy⟩ => hxy ▸ B.ball_off_bdry y (Metric.ball_subset_closedBall hy)

def homeoOfSubset {S : Set E5} (hS : S ⊆ Metric.closedBall B.y0 (2 * B.radius)) :
    S ≃ₜ (B.toW '' S : Set (W U)) where
  toFun y := ⟨B.toW y.val, mem_image_of_mem _ y.property⟩
  invFun x := ⟨B.toE5 x.val, ((B.mem_image_iff hS).1 x.property).2⟩
  left_inv y := Subtype.ext (B.toE5_toW (hS y.property))
  right_inv x := Subtype.ext (B.toW_toE5 ((B.mem_image_iff hS).1 x.property).1)
  continuous_toFun := (B.toW_continuousOn.comp_continuous continuous_subtype_val fun y => hS y.property).subtype_mk _
  continuous_invFun := ((shellToE5.continuous.comp_continuousOn (continuousOn_extChartAt B.center)).comp_continuous
    continuous_subtype_val fun x => ((B.mem_image_iff hS).1 x.property).1).subtype_mk _

theorem exists_in_open {G : Set (W U)} (hG : IsOpen G) {p : W U} (hpG : p ∈ G)
    (hpB : p ∉ cylinderBoundary U) :
    ∃ B : ShellChartBall U, B.center = p ∧ B.outerOpen ⊆ G := by
  have hcb_eq : cylinderBoundary U = level U ⁻¹' ({0} ∪ {1}) := by
    ext x; simp only [cylinderBoundary, bottomFace, topFace, mem_union, mem_preimage, mem_singleton_iff]
    constructor
    · rintro (⟨q, rfl⟩ | ⟨u, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h0 | h1)
      · exact Or.inl ⟨x.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext h0.symm))⟩
      · have h1' : (x.val.2 : ℝ) = 1 := h1
        have hxU : x.val.1 ∈ (U : Set P) := x.property.resolve_left (fun h => by
          have hlt : (x.val.2 : ℝ) < 1 := h
          linarith)
        exact Or.inr ⟨⟨x.val.1, hxU⟩, Subtype.ext (Prod.ext rfl (Subtype.ext h1.symm))⟩
  have hG' : IsOpen (G ∩ (cylinderBoundary U)ᶜ) :=
    hG.inter (hcb_eq ▸ ((isClosed_singleton.union isClosed_singleton).preimage (continuous_level U)).isOpen_compl)
  obtain ⟨V, hV, hread⟩ := e1a_open_before_extChart (hG'.mem_nhds ⟨hpG, hpB⟩)
  have hpos : 0 < (extChartAt nativeModel p p).2 0 := by
    have hge : 0 ≤ (extChartAt nativeModel p p).2 0 :=
      (mem_native_range _).1 (extChartAt_target_subset_range p (mem_extChartAt_target p))
    exact lt_of_le_of_ne hge (Ne.symm fun h => hpB ((e1a_mem_boundary_iff_normal_zero p).2 h))
  let V' : Set ShellE := (V : Set ShellE) ∩ {z : ShellE | 0 < z.2 0}
  have hV'o : IsOpen V' :=
    V.isOpen.inter (isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd))
  let W0 : Set E5 := shellToE5 '' V'
  have hW0 : IsOpen W0 := shellToE5.toHomeomorph.isOpenMap _ hV'o
  have hy0 : shellToE5 (extChartAt nativeModel p p) ∈ W0 := mem_image_of_mem _ ⟨hV, hpos⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 hW0 _ hy0
  refine ⟨⟨p, hpB, R / 3, by positivity, ?_, ?_⟩, rfl, ?_⟩
  · intro y hy
    have hyW : y ∈ W0 := hRsub (Metric.closedBall_subset_ball (by linarith : 2 * (R / 3) < R) hy)
    obtain ⟨z, hzV, rfl⟩ := hyW
    simpa only [shellToE5.symm_apply_apply] using (hread z ⟨hzV.1, (mem_native_range z).2 (le_of_lt hzV.2)⟩).1
  · intro y hy
    have hyW : y ∈ W0 := hRsub (Metric.closedBall_subset_ball (by linarith : 2 * (R / 3) < R) hy)
    obtain ⟨z, hzV, rfl⟩ := hyW
    simpa only [shellToE5.symm_apply_apply, mem_compl_iff] using (hread z ⟨hzV.1, (mem_native_range z).2 (le_of_lt hzV.2)⟩).2.2
  · rintro _ ⟨y, hy, rfl⟩
    have hyW : y ∈ W0 := hRsub (Metric.ball_subset_ball (by linarith : 2 * (R / 3) ≤ R) hy)
    obtain ⟨z, hzV, rfl⟩ := hyW
    simpa only [toW, chart, shellToE5.symm_apply_apply] using (hread z ⟨hzV.1, (mem_native_range z).2 (le_of_lt hzV.2)⟩).2.1

end ShellChartBall

end Poincare4D.H2N
