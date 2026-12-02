import B2SNativeBornRegularFlow

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

local notation "p" => e (axis B.localBirth.r)

def bornCylinderDomain (δ : ℝ) : Set (ℝ × Circle) := Icc (-δ) δ ×ˢ univ

structure NativeBornRegularCylinder (F : NativeBirthField B O) (ε : ℝ) where
  δ : ℝ
  δ_pos : 0 < δ
  window : ∀ t ∈ Icc (-δ) δ, 0 < ε+t ∧ √(2*(ε+t)) < F.low.r₀ ∧
    (B.f p-ε)-t ∈ Ioo a b ∧
    (∀ x ∈ Z.carrier, B.f x = (B.f p-ε)-t → ¬ IsCriticalPointAt nativeModel B.f x)
  smooth : ContMDiffOn IC nativeModel ∞ (bornCylinder F ε) (bornCylinderDomain δ)
  embeds : IsEmbedding (fun q : bornCylinderDomain δ => bornCylinder F ε q.val)
  rank : ∀ q ∈ bornCylinderDomain δ, Injective (mfderiv IC nativeModel (bornCylinder F ε) q)
  compact : IsCompact (bornCylinder F ε '' bornCylinderDomain δ)
  in_support : bornCylinder F ε '' bornCylinderDomain δ ⊆ F.K
  clear : F.K ⊆ interior Z.carrier \ closure D.N
  physical_interior : ∀ q ∈ bornCylinderDomain δ,
    nativeModel.IsInteriorPoint (bornCylinder F ε q)
  height : ∀ q ∈ bornCylinderDomain δ, B.f (bornCylinder F ε q) = (B.f p-ε)-q.1
  phase : ∀ z : Circle, bornCylinder F ε (0,z) = bornAttachingCircle F ε z
  equation : ∀ q ∈ bornCylinderDomain δ,
    HasMFDerivAt IR fiveModel (fun t => bornCylinder F ε (t,q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight (bornUnitField F (bornCylinder F ε q)))
  flow : NativeBornTubeFlow F (bornCylinder F ε '' bornCylinderDomain δ)
  flow_support : tsupport flow.field ⊆ F.K
  flow_eq : ∀ t ∈ Ioo (-δ) δ, ∀ z : Circle,
    flow.flow (bornAttachingCircle F ε z) t = bornCylinder F ε (t,z)

/-- Extend the already selected attaching circle, keeping both the original height and phase. -/
theorem exists_native_born_regular_cylinder (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) (hb : B.f p - ε ∈ Ioo a b)
    (hreg : ∀ x ∈ Z.carrier, B.f x = B.f p - ε → ¬ IsCriticalPointAt nativeModel B.f x) :
    Nonempty (NativeBornRegularCylinder F ε) := by
  obtain ⟨δ,hδ,hw,hs,he,hcompact,hgeometry⟩ := exists_bornCylinder_core F hε hr hb hreg
  have hR : bornCylinder F ε '' bornCylinderDomain δ ⊆ bornRegularRegion F := by
    rintro _ ⟨q,hq,rfl⟩
    have hg := hgeometry q hq
    have hq₁ : q.1 ∈ Icc (-δ) δ := hq.1
    have ht := hw q.1 hq₁
    have hclear := F.interior_support hg.1
    refine ⟨hg.2.1,hclear,?_⟩
    change dfV fiveModel B.f F.V (bornAttachingCircle F (ε+q.1) q.2) < 0
    rw [bornAttachingCircle_descent F ht.1 ht.2.1 q.2]
    exact neg_neg_of_pos (mul_pos (ModelField.theta_pos F.low.hr₀ _) (by linarith [ht.1]))
  let Q := F.low.χ '' ball (0:E5) F.low.R'
  have hTQ : bornCylinder F ε '' bornCylinderDomain δ ⊆ Q := by
    rintro _ ⟨q,hq,rfl⟩
    have ht := hw q.1 hq.1
    exact ⟨_, bornCylinder_ball F ε q ht.1 ht.2.1, rfl⟩
  obtain ⟨G,hGS⟩ := exists_nativeBornTubeFlow_in F hcompact
    (F.low.isOpen_image_ball.inter (isOpen_bornRegularRegion F))
    (fun _ hx => ⟨hTQ hx,hR hx⟩) inter_subset_right
  refine ⟨⟨δ,hδ,hw,hs,he,fun q hq => (hgeometry q hq).2.2.2,hcompact,
    ?_,F.interior_support,fun q hq => (hgeometry q hq).2.1,
    fun q hq => (hgeometry q hq).2.2.1,bornCylinder_zero F ε,?_,G,hGS.trans (inter_subset_left.trans F.low_in),?_⟩⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (hgeometry q hq).1
  · intro q hq
    have ht := hw q.1 hq.1
    exact bornCylinder_integral F ε q.1 q.2 ht.1 ht.2.1
  · intro t ht z
    have hTube (s : ℝ) (hs : s ∈ Ioo (-δ) δ) (w : Circle) :
        bornCylinder F ε (s,w) ∈ bornCylinder F ε '' bornCylinderDomain δ :=
      ⟨(s,w),⟨Ioo_subset_Icc_self hs,mem_univ _⟩,rfl⟩
    exact (G.eq_core hδ (fun s hs => ⟨(hw s (Ioo_subset_Icc_self hs)).1,
      (hw s (Ioo_subset_Icc_self hs)).2.1⟩) hTube z) ht

variable {F : NativeBirthField B O} {T : Set (W U)}

omit [T2Space P] in
theorem NativeBornRegularCylinder.native_equation {ε : ℝ}
    (C : NativeBornRegularCylinder F ε) {t : ℝ} (ht : t ∈ Ioo (-C.δ) C.δ) (z : Circle) :
    HasMFDerivAt IR nativeModel (fun s => bornCylinder F ε (s,z)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (toNativeField (bornUnitField F) (bornCylinder F ε (t,z)))) := by
  have hev : (fun s => bornCylinder F ε (s,z)) =ᶠ[𝓝 t]
      (fun s => C.flow.flow (bornAttachingCircle F ε z) s) :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (fun s hs => (C.flow_eq s hs z).symm)
  have hG := C.flow.native_integral (bornAttachingCircle F ε z) t
  have hγ : bornCylinder F ε (t,z) ∈ C.flow.region := C.flow.tube_in
    ⟨(t,z),⟨Ioo_subset_Icc_self ht,mem_univ _⟩,rfl⟩
  have he : toNativeField C.flow.field (bornCylinder F ε (t,z)) =
      toNativeField (bornUnitField F) (bornCylinder F ε (t,z)) := by
    unfold toNativeField
    rw [C.flow.field_eq _ hγ]
  have h := hG.congr_of_eventuallyEq hev
  rw [C.flow_eq t ht z, he] at h
  exact h

omit [T2Space P] in
/-- One genuine time window works for all initial points of a compact tube. -/
theorem NativeBornTubeFlow.uniform_stays (G : NativeBornTubeFlow F T) (hT : IsCompact T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (-δ) δ, ∀ x ∈ T, G.flow x t ∈ G.region := by
  let j : ℝ × W U → W U := fun q => G.flow q.2 q.1
  have hopen : IsOpen (j ⁻¹' G.region) := G.open_region.preimage G.smooth.continuous
  have hzero : ({0} : Set ℝ) ×ˢ T ⊆ j ⁻¹' G.region := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    change G.flow x t ∈ G.region
    rw [ht,G.zero]
    exact G.tube_in hx
  obtain ⟨N,V,hN,_,h0,hV,hsub⟩ := generalized_tube_lemma isCompact_singleton hT hopen hzero
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds (h0 (mem_singleton (0:ℝ))))
  refine ⟨r/2, by positivity, fun t ht x hx => ?_⟩
  have htN : t ∈ N := hrN (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  exact hsub (show (t,x) ∈ N ×ˢ V from ⟨htN,hV hx⟩)

theorem NativeBornTubeFlow.germ_old (G : NativeBornTubeFlow F T) {x : W U}
    (hx : x ∈ G.region) (hoff : x ∉ F.K) :
    (fun z => (⟨z,G.field z⟩ : TangentBundle fiveModel (W U))) =ᶠ[𝓝 x]
      (fun z => (⟨z, (-dfV fiveModel S.f S.V z)⁻¹ • S.V z⟩ :
        TangentBundle fiveModel (W U))) :=
  (eventuallyEq_of_mem (G.open_region.mem_nhds hx) (fun z hz =>
    congrArg (fun v : TangentSpace fiveModel z => (⟨z,v⟩ : TangentBundle fiveModel (W U)))
      (G.field_eq z hz))).trans (bornUnitField_germ_off F hoff)

def bornFlowCylinder (G : NativeBornTubeFlow F T) (ε : ℝ) (q : ℝ × Circle) : W U :=
  G.flow (bornAttachingCircle F ε q.2) q.1

omit [T2Space P] in
theorem bornFlowCylinder_smooth (G : NativeBornTubeFlow F T) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ContMDiff IC nativeModel ∞ (bornFlowCylinder G ε) :=
  G.smooth.comp (contMDiff_fst.prodMk ((bornAttachingCircle_smooth F hε hr).comp contMDiff_snd))

/-- Conditional continuation through the actual normalized field to an admitted old slice.
The trajectory clearance and chart-exit membership are hypotheses on the constructed flow. -/
theorem bornFlowCylinder_to_old_slice (G : NativeBornTubeFlow F T)
    {ε L c : ℝ} (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) (hL : 0 < L)
    (hlevel : (B.f p-ε)-L = c)
    (hstays : ∀ t ∈ Icc 0 L, ∀ z : Circle, bornFlowCylinder G ε (t,z) ∈ T)
    (ψ : PartialDiffeomorph IE nativeModel E5 (W U) ∞)
    (hψ : ∀ y ∈ ψ.source, S.f (ψ y) = c + y 0)
    {M : Set E5} (hM : M ⊆ ψ.source)
    (hExit : ∀ z : Circle, bornFlowCylinder G ε (L,z) ∈ (ψ '' M) \ F.K) :
    (∀ t ∈ Icc 0 L, ∀ z : Circle, B.f (bornFlowCylinder G ε (t,z)) = (B.f p-ε)-t) ∧
    IsEmbedding (fun q : (Icc 0 L ×ˢ (univ : Set Circle)) => bornFlowCylinder G ε q.val) ∧
    ContMDiff (𝓡 1) IE ∞ (fun z : Circle => ψ.symm (bornFlowCylinder G ε (L,z))) ∧
    (∀ z : Circle, ψ.symm (bornFlowCylinder G ε (L,z)) ∈ M ∧
      ψ (ψ.symm (bornFlowCylinder G ε (L,z))) = bornFlowCylinder G ε (L,z) ∧
      S.f (bornFlowCylinder G ε (L,z)) = c ∧
      ψ.symm (bornFlowCylinder G ε (L,z)) 0 = 0) := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 L) (z : Circle) :
      B.f (bornFlowCylinder G ε (t,z)) = (B.f p-ε)-t := by
    change B.f (G.flow (bornAttachingCircle F ε z) t) = (B.f p-ε)-t
    rw [G.level_of_stays (x := bornAttachingCircle F ε z) ht.1 (fun s hs => G.tube_in
      (hstays s ⟨hs.1,hs.2.trans ht.2⟩ z)), bornAttachingCircle_level F hε hr z]
  have hs := bornFlowCylinder_smooth G hε hr
  have htarget (z : Circle) : bornFlowCylinder G ε (L,z) ∈ ψ.target := by
    obtain ⟨y,hy,hyx⟩ := (hExit z).1
    rw [← hyx]
    exact ψ.map_source (hM hy)
  have hmark : ContMDiff (𝓡 1) nativeModel ∞
      (fun z : Circle => bornFlowCylinder G ε (L,z)) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hh,?_,?_,?_⟩
  · let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
    let Wt := Icc (0:ℝ) L ×ˢ (univ : Set Circle)
    let : CompactSpace Wt := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
    apply ((hs.continuous.continuousOn (s := Wt)).domRestrict.isClosedEmbedding ?_).isEmbedding
    intro u v he
    have hu := hh u.val.1 u.property.1 u.val.2
    have hv := hh v.val.1 v.property.1 v.val.2
    have ht : u.val.1 = v.val.1 := by
      have h := congrArg B.f he
      change B.f (bornFlowCylinder G ε u.val) = B.f (bornFlowCylinder G ε v.val) at h
      rw [hu,hv] at h
      linarith
    have hz := congrArg (fun x => G.flow x (-u.val.1)) he
    change G.flow (G.flow (bornAttachingCircle F ε u.val.2) u.val.1) (-u.val.1) =
      G.flow (G.flow (bornAttachingCircle F ε v.val.2) v.val.1) (-u.val.1) at hz
    rw [← ht, ← G.add, ← G.add, neg_add_cancel, G.zero, G.zero] at hz
    exact Subtype.ext (Prod.ext ht ((bornAttachingCircle_embedding F hε hr).injective hz))
  · intro z
    exact (ψ.symm.contMDiffOn_toFun _ (htarget z)).contMDiffAt
      (ψ.open_target.mem_nhds (htarget z)) |>.comp z (hmark z)
  · intro z
    let x := bornFlowCylinder G ε (L,z)
    have hx := hExit z
    obtain ⟨y,hy,hxy⟩ := hx.1
    have hinv : ψ.symm x = y := by
      change ψ y = x at hxy
      rw [← hxy]
      exact ψ.left_inv (hM hy)
    have hold : S.f x = c := by
      have hf := (B.germ_off x (fun h => hx.2 (F.contains_height_support h))).eq_of_nhds
      exact hf.symm.trans ((hh L ⟨hL.le,le_rfl⟩ z).trans hlevel)
    refine ⟨hinv.symm ▸ hy,ψ.right_inv (htarget z),hold,?_⟩
    rw [hinv]
    have hc := hψ y (hM hy)
    rw [hxy,hold] at hc
    linarith

end Poincare4D.B2S
