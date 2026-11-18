import B7ScaleNative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open B7Thinning B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms)
open DifferentialGeometry.Topology
open SSRimCharts (rimChart)

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E)

def nativePoint (G : GeometricTower Q 3) (τ : ℝ) (p : baseWindow A τ × unitInterval) : Stage Q 3 :=
  rootIn Q (cylinderPoint G (pointOf A τ p.1) p.2)

theorem continuous_nativePoint (G : GeometricTower Q 3) (τ : ℝ) :
    Continuous (nativePoint A G τ) :=
  (rootIn Q).continuous.comp ((rootSpine G).cylinder.continuous.comp
    ((mappingCylinderProduct (rootSpine G).collapse).continuous.comp
      (((continuous_pointOf A τ).comp continuous_fst).prodMk continuous_snd)))

theorem native_formula (G : GeometricTower Q 3) (τ : ℝ) (b : baseWindow A τ) (t : unitInterval)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) t) =
      nativePoint A G τ (b,constTime c hc.le hc'.le t) :=
  root_on_constant_band A hc hc' G _ t
    (baseWindow_bounds A b.property).2.1.le (baseWindow_bounds A b.property).2.2.1.le

theorem constant_native_smooth_rank {c : ℝ} (hc : 0 < c) (u : CylinderCoords) :
    ContDiffAt ℝ ∞ (verticalFormula (fun _ => c)) u ∧
      Injective (fderiv ℝ (verticalFormula (fun _ => c)) u) :=
  ⟨vertical_contDiffAt contDiffAt_const,vertical_rank contDiffAt_const hc⟩

private theorem center_scale_lt (τ : ℝ) :
    (replacement (rootRooms Q)).scale (pointOf A τ ⟨center k τ,center_mem A τ⟩) < 1 := by
  let p := pointOf A τ ⟨center k τ,center_mem A τ⟩
  let d := replacement (rootRooms Q)
  refine lt_of_le_of_ne (d.le_one p) (fun hp => ?_)
  have hret := (d.eq_one p).mp hp
  change point E.rooms k _ ∈ Retained Q at hret
  rw [point_retained_iff] at hret
  change ‖(R k : ℂ)‖ ≤ delta Q k/2 at hret
  have hR : 0 < R k := (B7AngularRepair.port_delta_pos Q k).trans ((rootRooms Q).lower k)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at hret
  linarith [B7AngularRepair.port_delta_pos Q k,(rootRooms Q).lower k]

/-- Both actual source and target representatives lie in the same original
rim chart on a product neighborhood. The plateau constant can be chosen
distinct from the old metric value at the center and arbitrarily close to one. -/
theorem exists_shared_rim_support (G : GeometricTower Q 3) (τ : ℝ) :
    ∃ (d c : ℝ) (hc : 0 < c) (hc' : c < 1),
      0 < d ∧ d ≤ windowSize A ∧
      (replacement (rootRooms Q)).scale (pointOf A τ ⟨center k τ,center_mem A τ⟩) < c ∧
      ∀ (b : baseWindow A τ) (t : unitInterval), dist b.val (center k τ) < d → 1-d < t.val →
        nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source ∧
        nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source := by
  let b₀ : baseWindow A τ := ⟨center k τ,center_mem A τ⟩
  let x₀ : baseWindow A τ × unitInterval := (b₀,1)
  let C := collar Q k
  let U := (rimChart C τ 0).source
  have hcenter : nativePoint A G τ x₀ = C.Γ ((τ : ℂ),(R k : ℂ)) := by
    change rootIn Q ((rootSpine G).cylinder
      (MappingCylinderHomotopy.freeEnd (rootSpine G).collapse (pointOf A τ b₀))) = _
    rw [(rootSpine G).boundary_eq,pointOf_stage A τ b₀]
    rfl
  have hU : IsOpen ((nativePoint A G τ) ⁻¹' U) :=
    (rimChart C τ 0).open_source.preimage (continuous_nativePoint A G τ)
  have hx : x₀ ∈ (nativePoint A G τ) ⁻¹' U := by
    change nativePoint A G τ x₀ ∈ (rimChart C τ 0).source
    rw [hcenter,SSRimCharts.rimChart_source]
    exact ⟨_,original_rim_source A τ b₀,rfl⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x₀ hx
  let d := min (windowSize A) (ε/4)
  have hd : 0 < d := lt_min (windowSize_pos A) (by linarith)
  have hde : d ≤ ε/4 := min_le_right _ _
  let old := (replacement (rootRooms Q)).scale (pointOf A τ b₀)
  have hold₀ : 0 < old := (replacement (rootRooms Q)).pos _
  have hold : old < 1 := center_scale_lt A τ
  let c := max ((1+old)/2) (1-ε/4)
  have hleft : (1+old)/2 ≤ c := le_max_left _ _
  have hright : 1-ε/4 ≤ c := le_max_right _ _
  have hc : 0 < c := by linarith
  have hc' : c < 1 := max_lt (by linarith) (by linarith)
  refine ⟨d,c,hc,hc',hd,min_le_left _ _,by linarith,?_⟩
  intro b t hb ht
  have hbd : dist b b₀ < ε := hb.trans_le (by linarith)
  have htime (s : unitInterval) (hs : 1-ε < s.val) : dist s (1 : unitInterval) < ε := by
    change dist s.val (1 : ℝ) < ε
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr s.property.2)]
    linarith
  have hin (s : unitInterval) (hs : 1-ε < s.val) : nativePoint A G τ (b,s) ∈ U := by
    apply hball
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hbd,htime s hs⟩
  refine ⟨hin t (by linarith),hin _ ?_⟩
  change 1-ε < c * t.val
  have hct : (1-c)*t.val ≤ 1-c := by
    simpa using (mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hc'.le))
  nlinarith

def nativeDomain (τ d : ℝ) : Set (baseWindow A τ × unitInterval) :=
  (Subtype.val ⁻¹' ball (center k τ) d) ×ˢ (Subtype.val ⁻¹' Ioi (1-d))

theorem nativeDomain_connected (τ d : ℝ) (hd : 0 < d) (hle : d ≤ windowSize A) :
    IsConnected (nativeDomain A τ d) := by
  let K := ball (center k τ) d
  let L := Ioi (1-d)
  have hk : IsConnected K := (convex_ball _ _).isConnected ⟨_,mem_ball_self hd⟩
  have htime : IsConnected (Ioc (1-d) (1 : ℝ)) := isConnected_Ioc (by linarith)
  have hsub : K ⊆ baseWindow A τ := fun _ hx => hx.trans_le hle
  have himg : Subtype.val '' (Subtype.val ⁻¹' K : Set (baseWindow A τ)) = K :=
    image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using hsub)
  have htimg : Subtype.val '' (Subtype.val ⁻¹' L : Set unitInterval) = Ioc (1-d) (1 : ℝ) := by
    have hdt : d ≤ 1/8 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,t.property.2⟩
    · intro hs
      exact ⟨⟨s,by constructor; linarith [hs.1]; exact hs.2⟩,hs.1,rfl⟩
  have hB : IsConnected (Subtype.val ⁻¹' K : Set (baseWindow A τ)) := by
    refine ⟨⟨⟨center k τ,center_mem A τ⟩,mem_ball_self hd⟩,?_⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himg]
    exact hk.isPreconnected
  have hT : IsConnected (Subtype.val ⁻¹' L : Set unitInterval) := by
    refine ⟨⟨1,by change 1-d < 1; linarith⟩,?_⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [htimg]
    exact htime.isPreconnected
  exact hB.prod hT

theorem nativeDomain_open (τ d : ℝ) : IsOpen (nativeDomain A τ d) :=
  (isOpen_ball.preimage continuous_subtype_val).prod (isOpen_Ioi.preimage continuous_subtype_val)

def overlapBlock (G : GeometricTower Q 3) (τ : ℝ) (p : baseWindow A τ × unitInterval) : RootBlock Q :=
  cylinderPoint G (pointOf A τ p.1) p.2

theorem continuous_overlapBlock (G : GeometricTower Q 3) (τ : ℝ) :
    Continuous (overlapBlock A G τ) :=
  (rootSpine G).cylinder.continuous.comp
    ((mappingCylinderProduct (rootSpine G).collapse).continuous.comp
      (((continuous_pointOf A τ).comp continuous_fst).prodMk continuous_snd))

theorem exists_connected_shared_overlap (G : GeometricTower Q 3) (τ : ℝ) :
    ∃ (d c : ℝ) (hc : 0 < c) (hc' : c < 1),
      0 < d ∧ d ≤ windowSize A ∧
      (replacement (rootRooms Q)).scale (pointOf A τ ⟨center k τ,center_mem A τ⟩) < c ∧
      IsConnected (overlapBlock A G τ '' nativeDomain A τ d) ∧
      ∀ x ∈ overlapBlock A G τ '' nativeDomain A τ d,
        rootIn Q x ∈ (rimChart (collar Q k) τ 0).source ∧
        rootMap A hc hc' G x ∈ (rimChart (collar Q k) τ 0).source := by
  obtain ⟨d,c,hc,hc',hd,hle,hnew,hchart⟩ := exists_shared_rim_support A G τ
  refine ⟨d,c,hc,hc',hd,hle,hnew,
    (nativeDomain_connected A τ d hd hle).image _ (continuous_overlapBlock A G τ).continuousOn,?_⟩
  rintro _ ⟨⟨b,t⟩,hbt,rfl⟩
  have hm := hchart b t hbt.1 hbt.2
  exact ⟨hm.1,(native_formula A G τ b t hc hc').symm ▸ hm.2⟩

/-- The hardwired scale in `B7OuterCollar.overlap_contMDiffOn` cannot
describe a changed root map. This is its scale-parametric consumer,
with the constant smooth read already discharged on the actual window. -/
theorem overlap_contMDiffOn (G : GeometricTower Q 3) (τ : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    [ChartedSpace (EuclideanHalfSpace 4) (RootBlock Q)]
    [ChartedSpace (EuclideanHalfSpace 4) (Stage Q 3)]
    (U : Set (RootBlock Q)) (V : Set CylinderCoords)
    (read : RootBlock Q → CylinderCoords) (write : CylinderCoords → Stage Q 3)
    (sourceSmooth : ContMDiffOn (𝓡∂ 4) (𝓘(ℝ,CylinderCoords)) ∞ read U)
    (hostSmooth : ContMDiffOn (𝓘(ℝ,CylinderCoords)) (𝓡∂ 4) ∞ write V)
    (target : MapsTo (verticalFormula (fun _ => c) ∘ read) U V)
    (sourceRead : ∀ x ∈ U, ∃ (b : baseWindow A τ) (t : unitInterval),
      x = cylinderPoint G (pointOf A τ b) t ∧ read x = (b.val,t.val))
    (hostRead : ∀ (b : baseWindow A τ) (t : unitInterval), (b.val,t.val) ∈ V →
      write (b.val,t.val) = nativePoint A G τ (b,t)) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (rootMap A hc hc' G) U := by
  have hv : ContMDiff (𝓘(ℝ,CylinderCoords)) (𝓘(ℝ,CylinderCoords)) ∞
      (verticalFormula (fun _ => c)) :=
    (contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)).contMDiff
  apply (hostSmooth.comp (hv.comp_contMDiffOn sourceSmooth) target).congr
  intro x hx
  obtain ⟨b,t,hx',hr⟩ := sourceRead x hx
  have hw : (verticalFormula (fun _ => c) ∘ read) x = (b.val,(constTime c hc.le hc'.le t).val) := by
    rw [Function.comp_apply,hr,verticalFormula]
    change (b.val,t.val*c) = (b.val,c*t.val)
    rw [mul_comm]
  have hm : (b.val,(constTime c hc.le hc'.le t).val) ∈ V := hw ▸ target hx
  rw [Function.comp_apply,hw,hostRead b (constTime c hc.le hc'.le t) hm,hx',native_formula]

end Poincare4D.B7IdentityScale
