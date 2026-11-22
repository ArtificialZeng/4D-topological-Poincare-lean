import B2SNativeBornAttachingCircle
import DifferentialGeometry.Topology.Manifold.InteriorChart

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
local notation "IS" => (𝓡 1)
local notation "IC" => (ModelWithCorners.prod IR IS)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

def bornUnitField (F : NativeBirthField B O) (x : W U) : TangentSpace fiveModel x :=
  (-dfV fiveModel B.f F.V x)⁻¹ • F.V x

def bornCylinder (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle) : W U :=
  bornAttachingCircle F (ε + q.1) q.2

local notation "p" => e (axis B.localBirth.r)

omit [T2Space P] in
theorem bornCylinder_zero (F : NativeBirthField B O) (ε : ℝ) (z : Circle) :
    bornCylinder F ε (0,z) = bornAttachingCircle F ε z := by
  simp [bornCylinder]

omit [T2Space P] in
theorem bornUnitField_rate (F : NativeBirthField B O) {x : W U}
    (hx : dfV fiveModel B.f F.V x < 0) :
    dfV fiveModel B.f (bornUnitField F) x = -1 := by
  rw [← dfL_apply]
  simp only [bornUnitField, map_smul, dfL_apply, smul_eq_mul]
  field_simp [ne_of_lt hx]

theorem bornUnitField_germ_off (F : NativeBirthField B O) {x : W U} (hx : x ∉ F.K) :
    (fun z => (⟨z, bornUnitField F z⟩ : TangentBundle fiveModel (W U))) =ᶠ[𝓝 x]
      (fun z => (⟨z, (-dfV fiveModel S.f S.V z)⁻¹ • S.V z⟩ :
        TangentBundle fiveModel (W U))) := by
  have hopen := F.compact.isClosed.isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with z hz
  have hf := (B.germ_off z (fun h => hz (F.contains_height_support h))).mfderiv_eq
    (I := fiveModel) (I' := IR)
  have he := congrArg (fun L : TangentSpace fiveModel z →L[ℝ] ℝ => L (S.V z)) hf
  have hrate : dfV fiveModel B.f F.V z = dfV fiveModel S.f S.V z := by
    unfold dfV
    rw [F.eq_off z hz]
    exact he
  simp only [bornUnitField, hrate, F.eq_off z hz]

omit [T2Space P] in
theorem bornCylinder_integral (F : NativeBirthField B O) (ε t : ℝ) (z : Circle)
    (ht : 0 < ε + t) (hr : √(2 * (ε + t)) < F.low.r₀) :
    HasMFDerivAt IR fiveModel (fun s => bornCylinder F ε (s,z)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (bornUnitField F (bornCylinder F ε (t,z)))) := by
  have h := bornAttachingCircle_heightParameter_derivative F ht hr z
  have ha : HasDerivAt (fun s : ℝ => ε + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add ε
  have ha' : HasMFDerivAt IR IR (fun s : ℝ => ε+s) t (1 : ℝ →L[ℝ] ℝ) := by
    apply ha.hasFDerivAt.hasMFDerivAt.congr_mfderiv
    apply ContinuousLinearMap.ext_ring
    simp
  have hd := h.comp t ha'
  apply hd.congr_mfderiv
  change _ ∘L (ContinuousLinearMap.id ℝ ℝ) = _
  rw [ContinuousLinearMap.comp_id]
  simp only [bornCylinder, bornUnitField, bornAttachingCircle_descent F ht hr z, neg_neg]
  rfl

omit [T2Space P] in
theorem bornCylinder_level (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) (hr : √(2*(ε+q.1)) < F.low.r₀) :
    B.f (bornCylinder F ε q) = (B.f p - ε) - q.1 := by
  unfold bornCylinder
  rw [bornAttachingCircle_level F ht hr]
  ring

omit [T2Space P] in
theorem bornCylinder_ball (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) (hr : √(2*(ε+q.1)) < F.low.r₀) :
    bornAttachingCoordinates F (ε+q.1) q.2.val ∈ ball (0:E5) F.low.R' := by
  have hm := F.low.leftModelSphere_subset (ε+q.1) (bornAttachingCoordinates_mem F _ ht.le q.2)
  have hR : F.low.r₀ < F.low.R := by linarith [F.low.hr₀, F.low.hr₀R]
  exact mem_ball_of_morseNorm_lt (hm.trans_lt (hr.trans (hR.trans F.low.hRR')))

omit [T2Space P] in
theorem bornCylinder_coord_smoothAt (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) :
    ContMDiffAt IC IE ∞ (fun v : ℝ × Circle =>
      bornAttachingCoordinates F (ε+v.1) v.2.val) q := by
  have hscalar : ContDiffAt ℝ ∞ (fun t : ℝ => √(2*(ε+t))) q.1 :=
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).sqrt
      (mul_ne_zero two_ne_zero ht.ne')
  have hs : ContMDiffAt IC IR ∞ (fun v : ℝ × Circle => √(2*(ε+v.1))) q :=
    hscalar.contMDiffAt.comp q contMDiffAt_fst
  have hc : ContMDiff IC 𝓘(ℝ,ℂ) ∞ (fun v : ℝ × Circle => v.2.val) :=
    (contMDiff_coe_sphere : ContMDiff IS 𝓘(ℝ,ℂ) ∞ (Subtype.val : Circle → ℂ)).comp
      contMDiff_snd
  have ha := ((bornNegativeCoordinates F.low.k F.low_index).contDiff.contMDiff.comp hc) q
  let g := fun v : ℝ × Circle =>
    (√(2*(ε+v.1)) • bornNegativeCoordinates F.low.k F.low_index v.2.val,
      (0 : EuclideanSpace ℝ (Fin (5-F.low.k))))
  have hg : ContMDiffAt IC 𝓘(ℝ, EuclideanSpace ℝ (Fin F.low.k) ×
      EuclideanSpace ℝ (Fin (5-F.low.k))) ∞ g q :=
    (contMDiffAt_prod_module_iff g).2 ⟨hs.smul ha, contMDiffAt_const⟩
  have hd := ((ModelField.recombineL F.low.hk).contDiff.contMDiff (g q)).comp q hg
  convert hd using 1
  funext v
  exact (bornAttachingCoordinates_apply F (ε+v.1) v.2.val).trans
    (ModelField.recombineL_apply F.low.hk _ _).symm

omit [T2Space P] in
theorem bornCylinder_smoothAt (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) (hr : √(2*(ε+q.1)) < F.low.r₀) :
    ContMDiffAt IC nativeModel ∞ (bornCylinder F ε) q :=
  ((modelChange U).symm.contMDiff _).comp q
    ((F.low.contMDiffAt_chart (bornCylinder_ball F ε q ht hr)).comp q
      (bornCylinder_coord_smoothAt F ε q ht))

omit [T2Space P] in
/-- The physical normalized chart maps its actual ball into the interior of the native manifold. -/
theorem bornLow_isInterior (F : NativeBirthField B O) {y : E5}
    (hy : y ∈ ball (0:E5) F.low.R') : nativeModel.IsInteriorPoint (F.low.χ y) := by
  let χ := F.low.χ.restr (ball (0:E5) F.low.R')
  have hs : χ.source = ball (0:E5) F.low.R' := by
    rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_ball, inter_eq_right.mpr F.low.hball]
  have ht : χ.target = F.low.χ '' ball (0:E5) F.low.R' := by
    rw [← χ.image_source_eq_target, hs]
    rfl
  let d : PartialDiffeomorph IE fiveModel E5 (W U) ∞ :=
    { toPartialEquiv := χ.toPartialEquiv
      open_source := χ.open_source
      open_target := χ.open_target
      contMDiffOn_toFun := hs ▸ F.low.hχ
      contMDiffOn_invFun := ht ▸ F.low.hχsymm }
  have hi : fiveModel.IsInteriorPoint (F.low.χ y) :=
    DifferentialGeometry.Manifold.isInteriorPoint_of_model_partialDiffeomorph fiveModel ∞ d (by simp)
      (hs.symm ▸ hy)
  exact (((modelChange U).symm.isLocalDiffeomorph (F.low.χ y)).isInteriorPoint_iff (by simp)).mp hi

omit [T2Space P] in
/-- A uniform compact time window in the literal original regular band. -/
theorem exists_bornCylinder_window (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) (hb : B.f p - ε ∈ Ioo a b)
    (hreg : ∀ x ∈ Z.carrier, B.f x = B.f p - ε → ¬ IsCriticalPointAt nativeModel B.f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (-δ) δ, 0 < ε+t ∧ √(2*(ε+t)) < F.low.r₀ ∧
      (B.f p - ε)-t ∈ Ioo a b ∧
      (∀ x ∈ Z.carrier, B.f x = (B.f p - ε)-t → ¬ IsCriticalPointAt nativeModel B.f x) := by
  let C := {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f x}
  have hc : C.Finite := by
    change {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f x}.Finite
    rw [B.critical_exact]
    exact S.critical.union ((finite_singleton _).insert _)
  have hopen : IsOpen ((B.f '' C)ᶜ) := (hc.image B.f).isClosed.isOpen_compl
  have hcenter : B.f p - ε ∈ (B.f '' C)ᶜ := by
    rintro ⟨x, ⟨hx,hxc⟩, he⟩
    exact hreg x hx he hxc
  have hplus : Continuous (fun t : ℝ => ε+t) := continuous_const.add continuous_id
  have hminus : Continuous (fun t : ℝ => (B.f p-ε)-t) := continuous_const.sub continuous_id
  let V : Set ℝ := {t | 0 < ε+t ∧ √(2*(ε+t)) < F.low.r₀ ∧
    (B.f p-ε)-t ∈ Ioo a b ∧ (B.f p-ε)-t ∈ (B.f '' C)ᶜ}
  have hv : IsOpen V :=
    (isOpen_lt continuous_const hplus).inter
      ((isOpen_lt (Real.continuous_sqrt.comp (continuous_const.mul hplus)) continuous_const).inter
        ((isOpen_Ioo.preimage hminus).inter (hopen.preimage hminus)))
  have h0 : (0:ℝ) ∈ V := by simpa only [V, mem_ofPred_eq, add_zero, sub_zero] using ⟨hε, hr, hb, hcenter⟩
  obtain ⟨r,hr0,hrV⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds h0)
  refine ⟨r/2, by positivity, fun t ht => ?_⟩
  have htV := hrV (show t ∈ ball (0:ℝ) r from by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨htV.1, htV.2.1, htV.2.2.1, fun x hx hf hxc =>
    htV.2.2.2 ⟨x, ⟨hx,hxc⟩, hf⟩⟩

def bornCylinderRead (F : NativeBirthField B O) (ε : ℝ) (x : W U) : ℝ × ℂ :=
  ((B.f p-ε)-B.f x,
    (√(2*(B.f p-B.f x)))⁻¹ •
      (bornNegativeCoordinates F.low.k F.low_index).symm (negPart F.low.hk (F.low.χ.symm x)))

omit [T2Space P] in
theorem bornCylinder_read (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) (hr : √(2*(ε+q.1)) < F.low.r₀) :
    bornCylinderRead F ε (bornCylinder F ε q) = (q.1,q.2.val) := by
  have h := bornCylinder_level F ε q ht hr
  have hdiff : B.f p - B.f (bornCylinder F ε q) = ε+q.1 := by rw [h]; ring
  apply Prod.ext
  · change (B.f p-ε)-B.f (bornCylinder F ε q) = q.1
    rw [h]
    ring
  · change (√(2*(B.f p-B.f (bornCylinder F ε q))))⁻¹ • _ = _
    have hi := bornAttachingCircle_chart_inverse F ht hr q.2
    change F.low.χ.symm (bornCylinder F ε q) = _ at hi
    rw [hdiff, hi, bornAttachingCoordinates_apply, ModelField.negPart_recombine,
      map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by positivity)), one_smul]

omit [T2Space P] in
theorem bornCylinderRead_smoothAt (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) (hr : √(2*(ε+q.1)) < F.low.r₀) :
    ContMDiffAt nativeModel (ModelWithCorners.prod IR 𝓘(ℝ,ℂ)) ∞
      (bornCylinderRead F ε) (bornCylinder F ε q) := by
  let x := bornCylinder F ε q
  have hx : x ∈ F.low.χ '' ball (0:E5) F.low.R' :=
    ⟨_, bornCylinder_ball F ε q ht hr, rfl⟩
  have hχ : ContMDiffAt nativeModel IE ∞ F.low.χ.symm x :=
    (F.low.contMDiffAt_symm hx).comp x ((modelChange U).contMDiff x)
  have hcoord := ((bornNegativeCoordinates F.low.k F.low_index).symm.contDiff.contMDiff _).comp x
    (((ModelField.negPartL F.low.hk).contDiff.contMDiff _).comp x hχ)
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => (√(2*(B.f p-s)))⁻¹) (B.f x) := by
    have hs : 0 < 2*(B.f p-B.f x) := by
      change 0 < 2*(B.f p-B.f (bornCylinder F ε q))
      rw [bornCylinder_level F ε q ht hr]
      linarith
    exact ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).sqrt
      hs.ne').inv (Real.sqrt_ne_zero'.2 hs)
  exact (contMDiffAt_const.sub (B.smooth x)).prodMk
    ((hc.contMDiffAt.comp x (B.smooth x)).smul hcoord)

omit [T2Space P] in
theorem bornCylinder_rank (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) (hr : √(2*(ε+q.1)) < F.low.r₀) :
    Injective (mfderiv IC nativeModel (bornCylinder F ε) q) := by
  let read := bornCylinderRead F ε
  let ι : ℝ × Circle → ℝ × ℂ := fun v => (v.1,v.2.val)
  have hev : (read ∘ bornCylinder F ε) =ᶠ[𝓝 q] ι := by
    have hu : IsOpen {v : ℝ × Circle | 0 < ε+v.1 ∧ √(2*(ε+v.1)) < F.low.r₀} :=
      (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
        (isOpen_lt (Real.continuous_sqrt.comp
          (continuous_const.mul (continuous_const.add continuous_fst))) continuous_const)
    exact eventuallyEq_of_mem (hu.mem_nhds ⟨ht,hr⟩)
      fun v hv => bornCylinder_read F ε v hv.1 hv.2
  have hd := mfderiv_comp q ((bornCylinderRead_smoothAt F ε q ht hr).mdifferentiableAt (by simp))
    ((bornCylinder_smoothAt F ε q ht hr).mdifferentiableAt (by simp))
  have hc : MDifferentiableAt IS 𝓘(ℝ,ℂ) (Subtype.val : Circle → ℂ) q.2 :=
    (contMDiff_coe_sphere q.2).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hι : Injective (mfderiv IC (ModelWithCorners.prod IR 𝓘(ℝ,ℂ)) ι q) := by
    change Injective (mfderiv IC (ModelWithCorners.prod IR 𝓘(ℝ,ℂ))
      (Prod.map id (Subtype.val : Circle → ℂ)) q)
    rw [mfderiv_prodMap mdifferentiableAt_id hc, mfderiv_id]
    intro u v heq
    refine Prod.ext (congrArg (fun x : ℝ × ℂ => x.1) heq) ?_
    have hs := injective_mvfderiv_subtypeVal_sphere (n := 1) q.2
    exact hs (congrArg (fun a => (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2.val) a.2) heq)
  intro u v heq
  apply hι
  have hh := hev.mfderiv_eq (I := IC) (I' := ModelWithCorners.prod IR 𝓘(ℝ,ℂ))
  exact (DFunLike.congr_fun hh u).symm.trans
    ((DFunLike.congr_fun hd u).trans ((congrArg _ heq).trans
      ((DFunLike.congr_fun hd v).symm.trans (DFunLike.congr_fun hh v))))

/-- The same circle sweeps a compact, physically interior regular cylinder. -/
theorem exists_bornCylinder_core (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) (hb : B.f p - ε ∈ Ioo a b)
    (hreg : ∀ x ∈ Z.carrier, B.f x = B.f p - ε → ¬ IsCriticalPointAt nativeModel B.f x) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Icc (-δ) δ, 0 < ε+t ∧ √(2*(ε+t)) < F.low.r₀ ∧
        (B.f p-ε)-t ∈ Ioo a b ∧
        (∀ x ∈ Z.carrier, B.f x = (B.f p-ε)-t → ¬ IsCriticalPointAt nativeModel B.f x)) ∧
      ContMDiffOn IC nativeModel ∞ (bornCylinder F ε) (Icc (-δ) δ ×ˢ univ) ∧
      IsEmbedding (fun q : (Icc (-δ) δ ×ˢ (univ : Set Circle)) => bornCylinder F ε q.val) ∧
      IsCompact (bornCylinder F ε '' (Icc (-δ) δ ×ˢ univ)) ∧
      ∀ q ∈ Icc (-δ) δ ×ˢ (univ : Set Circle),
        bornCylinder F ε q ∈ F.K ∧ nativeModel.IsInteriorPoint (bornCylinder F ε q) ∧
        B.f (bornCylinder F ε q) = (B.f p-ε)-q.1 ∧
        Injective (mfderiv IC nativeModel (bornCylinder F ε) q) := by
  obtain ⟨δ,hδ,hw⟩ := exists_bornCylinder_window F hε hr hb hreg
  let T := Icc (-δ) δ ×ˢ (univ : Set Circle)
  have hs : ContMDiffOn IC nativeModel ∞ (bornCylinder F ε) T := fun q hq =>
    (bornCylinder_smoothAt F ε q (hw _ hq.1).1 (hw _ hq.1).2.1).contMDiffWithinAt
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  have hT : IsCompact T := isCompact_Icc.prod isCompact_univ
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  refine ⟨δ,hδ,hw,hs,(hs.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding,
    hT.image_of_continuousOn hs.continuousOn,?_⟩
  · intro u v he
    have hu := bornCylinder_read F ε u.val (hw _ u.property.1).1 (hw _ u.property.1).2.1
    have hv := bornCylinder_read F ε v.val (hw _ v.property.1).1 (hw _ v.property.1).2.1
    have hpair := hu.symm.trans ((congrArg (bornCylinderRead F ε) he).trans hv)
    exact Subtype.ext (Prod.ext (congrArg (fun x : ℝ × ℂ => x.1) hpair) (Subtype.ext (congrArg (fun x : ℝ × ℂ => x.2) hpair)))
  · intro q hq
    have ht := hw _ hq.1
    have hy := bornCylinder_ball F ε q ht.1 ht.2.1
    exact ⟨F.low_in ⟨_,hy,rfl⟩, bornLow_isInterior F hy,
      bornCylinder_level F ε q ht.1 ht.2.1, bornCylinder_rank F ε q ht.1 ht.2.1⟩

end Poincare4D.B2S
