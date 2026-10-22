import SourceCornerPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open PrescribedLocalCornerPatch PrescribedCornerImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Exact full normal coordinates of the OLD prescribed patch, on its real
open square. This extracts actual geometry, without choosing a new normal
field or assuming agreement with a separately constructed ribbon. -/
theorem corner_patch_normal_coordinates {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src) {z : Plane}
    (hz : z∈openSquare C.radius) :
    ambientNormal O T (C.map z)=a.val+(C.chart.chart (B z.2)).1 ∧
    ambientNormal Q S (C.map z)=b.val+(C.chart.chart (A z.1)).2 := by
  have hc := C.chart.coordinate_eq (C.patch.image_source z hz)
  have he : C.chart.chart (C.map z)=mixedCornerCoordinates O T Q S a b C.chart A B z := by
    rw [C.patch.formula]
    exact C.chart.chart.right_inv (C.patch.coordinates_target z hz)
  have hpair : pairedNormal O T Q S a b (C.map z)=
      mixedCornerCoordinates O T Q S a b C.chart A B z := hc.symm.trans he
  constructor
  · have h := congrArg Prod.fst hpair
    change ambientNormal O T (C.map z)-a.val=(C.chart.chart (B z.2)).1 at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  · have h := congrArg Prod.snd hpair
    change ambientNormal Q S (C.map z)-b.val=(C.chart.chart (A z.1)).2 at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The corner at zero in the frozen polynomial lens has a literal
normal-coordinate formula on its WHOLE open source germ. -/
theorem zero_corner_normal_coordinates {p : X} {A B : ℝ→X}
    (C : CornerPiece O T Q S a b p A B cornerSourceZero) {w : Plane}
    (hw : w∈cornerSourceZero '' openSquare C.width) :
    ambientNormal O T ((C.map ∘ sourceCornerHomeoZero.symm) w)=
        a.val+(C.chart.chart (B (w.2/(1-w.1)))).1 ∧
    ambientNormal Q S ((C.map ∘ sourceCornerHomeoZero.symm) w)=
        b.val+(C.chart.chart (A (w.1-w.2/(1-w.1)))).2 := by
  have him := image_eq_of_agree sourceCornerHomeoZero cornerSourceZero (openSquare C.width)
    (fun _ hz=>sourceCornerHomeoZero_eq C.width_le_eighth hz)
  have hw' : w∈sourceCornerHomeoZero '' openSquare C.width := him.symm ▸ hw
  have hpre : sourceCornerHomeoZero.symm w∈openSquare C.width := by
    obtain ⟨z,hz,rfl⟩ := hw'
    simpa only [sourceCornerHomeoZero.symm_apply_apply] using hz
  have hx : w.1<(1/2:ℝ) := by
    obtain ⟨z,hz,rfl⟩ := hw
    change z.1+z.2<(1/2:ℝ)
    linarith [hz.1.2,hz.2.2,C.width_le_eighth]
  have hscale : sourceScale w.1=1-w.1 := max_eq_right (by linarith)
  have H := corner_patch_normal_coordinates O T Q S a b C
    (openSquare_mono C.width_le_radius hpre)
  have h1 : (sourceCornerHomeoZero.symm w).1=w.1-w.2/(1-w.1) := by
    change w.1-w.2/sourceScale w.1=_
    rw [hscale]
  have h2 : (sourceCornerHomeoZero.symm w).2=w.2/(1-w.1) := by
    change w.2/sourceScale w.1=_
    rw [hscale]
  simpa only [Function.comp_apply,h1,h2] using H

/-- Same exact full normal-coordinate formula at vertex one. The reversal
belongs to the original corner piece's A/B, not to a new choice of arcs. -/
theorem one_corner_normal_coordinates {p : X} {A B : ℝ→X}
    (C : CornerPiece O T Q S a b p A B cornerSourceOne) {w : Plane}
    (hw : w∈cornerSourceOne '' openSquare C.width) :
    ambientNormal O T ((C.map ∘ sourceCornerHomeoOne.symm) w)=
        a.val+(C.chart.chart (B (w.2/w.1))).1 ∧
    ambientNormal Q S ((C.map ∘ sourceCornerHomeoOne.symm) w)=
        b.val+(C.chart.chart (A (1-w.1-w.2/w.1))).2 := by
  have him := image_eq_of_agree sourceCornerHomeoOne cornerSourceOne (openSquare C.width)
    (fun _ hz=>sourceCornerHomeoOne_eq C.width_le_eighth hz)
  have hw' : w∈sourceCornerHomeoOne '' openSquare C.width := him.symm ▸ hw
  have hpre : sourceCornerHomeoOne.symm w∈openSquare C.width := by
    obtain ⟨z,hz,rfl⟩ := hw'
    simpa only [sourceCornerHomeoOne.symm_apply_apply] using hz
  have hx : (1/2:ℝ)<w.1 := by
    obtain ⟨z,hz,rfl⟩ := hw
    change (1/2:ℝ)<1-z.1-z.2
    linarith [hz.1.2,hz.2.2,C.width_le_eighth]
  have hscale : sourceScale (1-w.1)=w.1 := by
    unfold sourceScale
    rw [show (1:ℝ)-(1-w.1)=w.1 by ring,max_eq_right (le_of_lt hx)]
  have H := corner_patch_normal_coordinates O T Q S a b C
    (openSquare_mono C.width_le_radius hpre)
  have h1 : (sourceCornerHomeoOne.symm w).1=1-w.1-w.2/w.1 := by
    change 1-w.1-w.2/sourceScale (1-w.1)=_
    rw [hscale]
  have h2 : (sourceCornerHomeoOne.symm w).2=w.2/w.1 := by
    change w.2/sourceScale (1-w.1)=_
    rw [hscale]
  simpa only [Function.comp_apply,h1,h2] using H

/-- Actual nonzero normal velocities, deduced from the same old chart and
sheet curves by its already proved two-vector argument. No transverse
field or endpoint normal-rank success premise is supplied. -/
theorem corner_normal_velocities {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAs : ∀t,A t∈range (normalSlice O T a))
    (hBs : ∀t,B t∈range (normalSlice Q S b))
    (hAr : ∀t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t))
    (hBr : ∀t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t)) :
    fderiv ℝ (fun t=>(C.chart.chart (B t)).1) 0 1≠0 ∧
    fderiv ℝ (fun t=>(C.chart.chart (A t)).2) 0 1≠0 := by
  have h0 : (0:ℝ)∈Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  exact ⟨second_curve_coordinate_velocity_ne_zero O T Q S a b C.chart B hB hBs
      isOpen_Ioo (fun t ht=>(C.patch.curves_source t ht).2) h0
      (curve_velocity_ne_zero B hBr 0),
    first_curve_coordinate_velocity_ne_zero O T Q S a b C.chart A hA hAs
      isOpen_Ioo (fun t ht=>(C.patch.curves_source t ht).1) h0
      (curve_velocity_ne_zero A hAr 0)⟩


/-- On each actual corner-induced LOWER edge ribbon, the complete normal
germ equals the original second curve's normal germ. Hence its inward
normal derivative is the SAME nonzero vector at every nearby edge time.
This is a whole-neighbourhood identity before differentiation. -/
theorem corner_lower_inward_derivative {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hBs : ∀t,B t∈range (normalSlice Q S b))
    (hBr : ∀t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t))
    {x : ℝ} (hx : |x|<C.radius) :
    let ν := fderiv ℝ (fun t=>(C.chart.chart (B t)).1) 0 1
    ((fun v=>ambientNormal O T (C.map (x-v,v))) =ᶠ[𝓝 (0:ℝ)]
      (fun v=>a.val+(C.chart.chart (B v)).1)) ∧
    HasDerivAt (fun v=>ambientNormal O T (C.map (x-v,v))) ν 0 ∧ ν≠0 := by
  have h0 : (0:ℝ)∈Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  have hbase : (x,(0:ℝ))∈openSquare C.radius := by
    rcases abs_lt.mp hx with ⟨hl,hu⟩
    exact ⟨⟨by linarith [C.radius_pos],by linarith [C.radius_pos]⟩,h0⟩
  have hc : Continuous (fun v : ℝ=>(x-v,v)) := by fun_prop
  have hn : ∀ᶠ v in 𝓝 (0:ℝ),(x-v,v)∈openSquare C.radius :=
    hc.continuousAt.eventually ((show IsOpen (openSquare C.radius) from isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (by simpa only [sub_zero] using hbase))
  have heq : (fun v=>ambientNormal O T (C.map (x-v,v))) =ᶠ[𝓝 (0:ℝ)]
      (fun v=>a.val+(C.chart.chart (B v)).1) := by
    filter_upwards [hn] with v hv
    exact (corner_patch_normal_coordinates O T Q S a b C hv).1
  have hd := (chart_curve_differentiableAt O T Q S a b C.chart B hB 0
    (C.patch.curves_source 0 h0).2).fst.hasFDerivAt.hasDerivAt
  refine ⟨heq,heq.hasDerivAt_iff.mpr (hd.const_add a.val),?_⟩
  exact second_curve_coordinate_velocity_ne_zero O T Q S a b C.chart B hB hBs
    isOpen_Ioo (fun t ht=>(C.patch.curves_source t ht).2) h0
    (curve_velocity_ne_zero B hBr 0)

/-- The upper edge's inward source direction has the corresponding complete
first-curve normal germ, with a genuine nonzero derivative. -/
theorem corner_upper_inward_derivative {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hAs : ∀t,A t∈range (normalSlice O T a))
    (hAr : ∀t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t))
    {x : ℝ} (hx : |x|<C.radius) :
    let ν := fderiv ℝ (fun t=>(C.chart.chart (A t)).2) 0 1
    ((fun v=>ambientNormal Q S (C.map (v,x-v))) =ᶠ[𝓝 (0:ℝ)]
      (fun v=>b.val+(C.chart.chart (A v)).2)) ∧
    HasDerivAt (fun v=>ambientNormal Q S (C.map (v,x-v))) ν 0 ∧ ν≠0 := by
  have h0 : (0:ℝ)∈Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  have hbase : ((0:ℝ),x)∈openSquare C.radius := by
    rcases abs_lt.mp hx with ⟨hl,hu⟩
    exact ⟨h0,⟨by linarith [C.radius_pos],by linarith [C.radius_pos]⟩⟩
  have hc : Continuous (fun v : ℝ=>(v,x-v)) := by fun_prop
  have hn : ∀ᶠ v in 𝓝 (0:ℝ),(v,x-v)∈openSquare C.radius :=
    hc.continuousAt.eventually ((show IsOpen (openSquare C.radius) from isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (by simpa only [sub_zero] using hbase))
  have heq : (fun v=>ambientNormal Q S (C.map (v,x-v))) =ᶠ[𝓝 (0:ℝ)]
      (fun v=>b.val+(C.chart.chart (A v)).2) := by
    filter_upwards [hn] with v hv
    exact (corner_patch_normal_coordinates O T Q S a b C hv).2
  have hd := (chart_curve_differentiableAt O T Q S a b C.chart A hA 0
    (C.patch.curves_source 0 h0).1).snd.hasFDerivAt.hasDerivAt
  refine ⟨heq,heq.hasDerivAt_iff.mpr (hd.const_add b.val),?_⟩
  exact first_curve_coordinate_velocity_ne_zero O T Q S a b C.chart A hA hAs
    isOpen_Ioo (fun t ht=>(C.patch.curves_source t ht).1) h0
    (curve_velocity_ne_zero A hAr 0)

/-- Literal full-map overlap equations, not only matching first jets. The
normal ribbon coordinates are regular along both lens edges near vertex 0. -/
theorem zero_corner_ribbon_overlap {p : X} {A B : ℝ→X}
    (C : CornerPiece O T Q S a b p A B cornerSourceZero) {x v : ℝ}
    (hl : (x-v,v)∈openSquare C.width) (hu : (v,x-v)∈openSquare C.width) :
    (C.map ∘ sourceCornerHomeoZero.symm) (x,(1-x)*v)=C.map (x-v,v) ∧
    (C.map ∘ sourceCornerHomeoZero.symm) (x,(1-x)*(x-v))=C.map (v,x-v) := by
  have h := corner_zero_pullback O T Q S a b C
  constructor
  · convert h.2.2 (x-v,v) hl using 1 <;> congr 1 <;> unfold cornerSourceZero <;> ext <;> dsimp <;> ring
  · convert h.2.2 (v,x-v) hu using 1 <;> congr 1 <;> unfold cornerSourceZero <;> ext <;> dsimp <;> ring

/-- The identical full-map overlap at vertex 1, with the genuine reversed
arc parameters already retained in the original corner piece. -/
theorem one_corner_ribbon_overlap {p : X} {A B : ℝ→X}
    (C : CornerPiece O T Q S a b p A B cornerSourceOne) {x v : ℝ}
    (hl : (1-x-v,v)∈openSquare C.width) (hu : (v,1-x-v)∈openSquare C.width) :
    (C.map ∘ sourceCornerHomeoOne.symm) (x,x*v)=C.map (1-x-v,v) ∧
    (C.map ∘ sourceCornerHomeoOne.symm) (x,x*(1-x-v))=C.map (v,1-x-v) := by
  have h := corner_one_pullback O T Q S a b C
  constructor
  · convert h.2.2 (1-x-v,v) hl using 1 <;> congr 1 <;> unfold cornerSourceOne <;> ext <;> dsimp <;> ring
  · convert h.2.2 (v,1-x-v) hu using 1 <;> congr 1 <;> unfold cornerSourceOne <;> ext <;> dsimp <;> ring

end Poincare4D.WholeWhitneyCollar
