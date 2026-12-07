import Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D
import Batteries.Tactic.OpenPrivate

/-! A concrete regular product source for non-vacuity of the Step 1B
bounded-spread package. The horizontal control is obtained by smoothing the
restriction of a genuine proper control witness to the bottom; the vertical
homotopy makes that restriction uniformly close along the whole cylinder. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private euc4ProdRealIsoEuc5_symm_e4 from
  Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerExt5D

/-- The proper end data on the actual product Euc4 × [0,1]. -/
def w2ModelCappedEndData : CappedProperEndData (Set.univ : Set Euc4) :=
      { r₀ := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
        R₀ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
                mul_nonneg p.1.2.1 p.2.1.2.2.1,
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                (((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedBottom])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₀_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
            { toFun := fun w => w.1
              invFun := fun q => ⟨q, Or.inr trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk _ }
          have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; constructor
              · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
              · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image eC.symm.continuous
          refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
            (hK.isClosed.preimage ?_) (fun ⟨t, w⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩)
          exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            (((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
        r₁ := ⟨fun w => ⟨w.1.1, trivial⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
        R₁ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨1 - (p.1 : ℝ) * (1 - (p.2.1.2 : ℝ)),
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2],
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_const.sub (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedTop])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₁_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
            { toFun := fun w => w.1
              invFun := fun q => ⟨q, Or.inr trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk _ }
          have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; constructor
              · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
              · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image eC.symm.continuous
          refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
            (hK.isClosed.preimage ?_) (fun ⟨t, w⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩)
          exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_const.sub (continuous_subtype_val.comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _ }

/-- A concrete positive constant control radius for the product model. -/
def w2ModelRadius : ControlRadius := ControlRadius.const (1/32) (by norm_num)

private abbrev Umod : Set Euc4 := Set.univ
private abbrev Wmod := CappedCylinder Umod
private abbrev Mmod := CappedInterior Umod

/-- Every smooth horizontal function on the Euclidean model lifts smoothly
to the actual open cylinder. -/
private theorem w2_model_smooth_horizontal
    (g : Euc4 → ℝ) (hg : ContMDiff (𝓘(ℝ,Euc4)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (fun w : Mmod => g w.1.1.1) := by
  let hU : IsOpen Umod := isOpen_univ
  letI := cappedChartedSpace hU
  letI := isManifold_cappedCylinder hU
  have hval : ContMDiff ((𝓘(ℝ,Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ,Euc4)).prod (𝓡∂ 1)) ∞
      (Subtype.val : cappedOpen hU → Euc4 × unitInterval) := contMDiff_subtype_val
  exact (hg.comp (contMDiff_fst.comp hval)).comp (contMDiff_cappedInterior_val hU)

/-- The local representative of the horizontal function in a preferred
product chart is independent of the fifth coordinate. -/
private theorem w2_model_horizontal_localRep (g : Euc4 → ℝ) (w : Mmod) (z : Euc5) :
    localRep 5 (fun v : Mmod => g v.1.1.1) w z = g (euc4ProdRealIsoEuc5.symm z).1 := by
  rfl

private theorem w2_model_vertical_lie_horizontal
    (g : Euc4 → ℝ) (hg : ContMDiff (𝓘(ℝ,Euc4)) 𝓘(ℝ,ℝ) ∞ g)
    (w : Mmod) :
    (w2_verticalInteriorVF : SmoothVectorField 5 Mmod).lieDeriv
        (fun v : Mmod => g v.1.1.1) w = 0 := by
  have hsm := w2_model_smooth_horizontal g hg
  unfold SmoothVectorField.lieDeriv
  rw [mfderivReal_eq_localRep ((hsm w).mdifferentiableAt (by simp))]
  change fderiv ℝ (localRep 5 (fun v : Mmod => g v.1.1.1) w) (extChartAt (𝓘(ℝ,Euc5)) w w)
    (EuclideanSpace.single (4:Fin 5) (1:ℝ)) = 0
  let π : Euc5 →L[ℝ] Euc4 :=
    (ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap
  have heq : localRep 5 (fun v : Mmod => g v.1.1.1) w = g ∘ π := by
    funext z
    exact w2_model_horizontal_localRep g w z
  rw [heq]
  let z₀ := extChartAt (𝓘(ℝ,Euc5)) w w
  have hder := ((hg.contDiff.differentiable (by simp)) (π z₀)).hasFDerivAt.comp z₀ π.hasFDerivAt
  rw [hder.fderiv]
  change fderiv ℝ g (π z₀) (π (EuclideanSpace.single (4:Fin 5) (1:ℝ))) = 0
  have hπ : π (EuclideanSpace.single (4:Fin 5) (1:ℝ)) = 0 := by
    change (euc4ProdRealIsoEuc5.symm (EuclideanSpace.single (4:Fin 5) (1:ℝ))).1 = 0
    rw [euc4ProdRealIsoEuc5_symm_e4]
  rw [hπ,map_zero]

private theorem w2_model_vertical_lie_height (w : Mmod) :
    (w2_verticalInteriorVF : SmoothVectorField 5 Mmod).lieDeriv
        (fun v : Mmod => 6*cappedHeight Umod v.1 - 1/2) w = 6 := by
  have hsm : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞
      (fun v : Mmod => 6*cappedHeight Umod v.1 - 1/2) :=
    (contMDiff_const.mul (contMDiff_cappedHeight_interior Umod)).sub contMDiff_const
  unfold SmoothVectorField.lieDeriv
  rw [mfderivReal_eq_localRep ((hsm w).mdifferentiableAt (by simp))]
  change fderiv ℝ (localRep 5 (fun v : Mmod => 6*cappedHeight Umod v.1 - 1/2) w)
    (extChartAt (𝓘(ℝ,Euc5)) w w) (EuclideanSpace.single (4:Fin 5) (1:ℝ)) = 6
  let e := chartAt Euc5 w
  have hw_tgt : e w ∈ e.target := e.map_source (mem_chart_source Euc5 w)
  have hev : localRep 5 (fun v : Mmod => 6*cappedHeight Umod v.1 - 1/2) w
      =ᶠ[𝓝 (extChartAt (𝓘(ℝ,Euc5)) w w)] (fun z : Euc5 => 6*z 4-1/2) := by
    change (fun z : Euc5 => 6*cappedHeight Umod (e.symm z).1 - 1/2)
      =ᶠ[𝓝 (e w)] (fun z : Euc5 => 6*z 4-1/2)
    filter_upwards [e.open_target.mem_nhds hw_tgt] with z hz
    change 6*((e.symm z).1.1.2:ℝ)-1/2 = 6*z 4-1/2
    have hh : (((e.symm z).1.1.2 : ℝ)) = z 4 :=
      mkCappedInteriorChart_symm_height Umod (chartAt Euc4 w.1.1.1) hz
    rw [hh]
  rw [hev.fderiv_eq]
  let L : Euc5 →L[ℝ] ℝ := EuclideanSpace.proj (4:Fin 5)
  have hEq : (fun z : Euc5 => 6*z 4-1/2) = fun z => 6*L z-1/2 := rfl
  rw [hEq,fderiv_sub_const,fderiv_const_mul L.differentiableAt,ContinuousLinearMap.fderiv]
  simp [L]

/-- Concrete globally regular, vertically flowing model of the starting
bounded-spread structure. It has genuine proper controlled loop filling,
horizontal collar radii, and the actual linear boundary height profile. -/
theorem w2_exists_regular_vertical_model_source :
    ∃ (S : BoundedSpreadMorseStructure5D isOpen_univ w2ModelCappedEndData
      (Homeomorph.Set.univ Euc4) w2ModelRadius)
      (C : BoundedSpreadBoundaryCollar5D S),
      (∀ w : Mmod, ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) ∧
      (∀ w : Mmod, tangentSpaceCastModel (𝓘(ℝ,Euc5)) w (S.X_self.toFun w) =
        EuclideanSpace.single (4:Fin 5) (1:ℝ)) ∧
      (∀ w : Wmod, S.F_self w = 6*cappedHeight Umod w - 1/2) ∧
      (∀ w : Wmod, S.r_sm w = S.r_sm (cappedBottom Umod w.1.1)) ∧
      C.V₀ = {w : Wmod | cappedHeight Umod w < 1/8} ∧
      C.V₁ = {w : Wmod | 7/8 < cappedHeight Umod w} := by
  classical
  let D := w2ModelCappedEndData
  let E := Homeomorph.Set.univ Euc4
  let H := singleEndProperHCobordismOfCapped (U := Umod) isOpen_univ D E
  obtain ⟨r,hr,hproper,htrack0,htrack1,hloop⟩ :=
    exists_proper_control_map_cappedCylinder (U := Umod) isOpen_univ D E w2ModelRadius
  let Wctrl : ProperControlMapWitness H w2ModelRadius :=
    ⟨r,hr,hproper,htrack0,htrack1,hloop⟩
  let r0 : Euc4 → ℝ := fun x => (r (cappedBottom Umod x)).1
  have hr0 : Continuous r0 := continuous_subtype_val.comp (hr.comp (cappedBottom Umod).continuous)
  obtain ⟨f,hf,hfclose,_,_⟩ :=
    exists_smooth_proper_approx_rel (𝓘(ℝ,Euc4)) hr0
      (ε := fun _ : Euc4 => (1/32:ℝ)) continuous_const (fun _ => by norm_num)
      (C := ∅) (U := ∅) isClosed_empty isOpen_empty Subset.rfl contMDiffOn_empty
  let rsm : Wmod → ℝ := fun w => f w.1.1
  have hrsm : Continuous rsm := hf.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hrsmi : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (rsm ∘ Subtype.val : Mmod → ℝ) :=
    w2_model_smooth_horizontal f hf
  have htrack (w : Wmod) : |(r w).1-r0 w.1.1| < (1/32:ℝ) := by
    have h := Wctrl.track_H₀ w 0 1
    change dist (r (H.H₀ (w,0))) (r (H.H₀ (w,1))) < w2ModelRadius (r (H.H₀ (w,0))) at h
    have hone : H.H₀ (w,1) = cappedBottom Umod w.1.1 := by
      change D.R₀ (unitInterval.symm 1,w) = cappedBottom Umod w.1.1
      rw [unitInterval.symm_one,D.R₀.apply_zero]
      rfl
    rw [H.H₀_zero,hone] at h
    change dist ((r w).1) ((r (cappedBottom Umod w.1.1)).1) < (1/32:ℝ) at h
    rw [Real.dist_eq] at h
    exact h
  have hrclose (w : Wmod) : |rsm w-(r w).1| < (1/8:ℝ) := by
    have hh := hfclose w.1.1
    have htrack' : |r0 w.1.1-(r w).1| < (1/32:ℝ) := by rw [abs_sub_comm]; exact htrack w
    calc
      |rsm w-(r w).1| ≤ |f w.1.1-r0 w.1.1| + |r0 w.1.1-(r w).1| := abs_sub_le _ _ _
      _ < 1/8 := by linarith
  have hrproper : Tendsto rsm (cocompact Wmod) atTop :=
    tendsto_cocompact_of_abs_sub_le (tendsto_cocompact_halfLine_val hproper)
      (fun w => (hrclose w).le)
  let F : Wmod → ℝ := fun w => 6*cappedHeight Umod w-1/2
  have hF : Continuous F := (continuous_const.mul (continuous_cappedHeight Umod)).sub continuous_const
  have hFi : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (F ∘ Subtype.val : Mmod → ℝ) :=
    (contMDiff_const.mul (contMDiff_cappedHeight_interior Umod)).sub contMDiff_const
  let X : SmoothVectorField 5 Mmod := w2_verticalInteriorVF
  have hLieF (w : Mmod) : X.lieDeriv (F ∘ Subtype.val) w = 6 := w2_model_vertical_lie_height w
  have hLier (w : Mmod) : X.lieDeriv (rsm ∘ Subtype.val) w = 0 :=
    w2_model_vertical_lie_horizontal f hf w
  have hregular (w : Mmod) : ¬ IsCriticalPt 5 (F ∘ Subtype.val) w := by
    intro hcrit
    have hzero := (mfderivReal_eq_zero_iff 5 (F ∘ Subtype.val) w).mpr hcrit
    have hh := hLieF w
    unfold SmoothVectorField.lieDeriv at hh
    rw [hzero] at hh
    simp at hh
  have hspread (a b : ℝ) (hab : a≤b) (γ : ℝ → Mmod) (hγ : IsPosCollinearCurve X γ a b) :
      |rsm (γ b).1-rsm (γ a).1| ≤ 1 := by
    have hmono := isPosCollinearCurve_monotoneOn hγ hrsmi (fun x => (hLier x).ge)
    have hneg : ∀ w : Mmod, 0 ≤ X.lieDeriv (fun v : Mmod => -(rsm v.1)) w := by
      intro w
      have hh := w2_model_vertical_lie_horizontal (fun x => -f x) hf.neg w
      exact hh.ge
    have hanti := isPosCollinearCurve_monotoneOn hγ hrsmi.neg hneg
    have h1 := hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    have h2 := hanti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    have heq : rsm (γ b).1 = rsm (γ a).1 := by
      change rsm (γ a).1 ≤ rsm (γ b).1 at h1
      change -rsm (γ a).1 ≤ -rsm (γ b).1 at h2
      linarith
    simp [heq]
  let S : BoundedSpreadMorseStructure5D isOpen_univ D E w2ModelRadius :=
    { Wctrl := Wctrl
      r_sm := rsm
      F_self := F
      X_self := X
      critIdx := fun _ => 0
      R_spread := 1
      R_spread_pos := by norm_num
      r_sm_continuous := hrsm
      r_sm_smooth_int := hrsmi
      r_sm_close := hrclose
      r_sm_proper := hrproper
      F_self_continuous := hF
      F_self_bot := fun x => by simp [F,cappedHeight,cappedBottom]
      F_self_top := fun u => by norm_num [F,cappedHeight,cappedTop]
      F_self_int_bounds := fun w => by
        have h1 : (0:ℝ) < w.1.1.2 := w.2.1
        have h2 : (w.1.1.2:ℝ) < 1 := w.2.2
        change -(1/2:ℝ) < 6*(w.1.1.2:ℝ)-1/2 ∧ 6*(w.1.1.2:ℝ)-1/2 < 11/2
        constructor <;> linarith
      F_self_smooth_int := hFi
      F_self_isMorse := fun w _ hw => False.elim (hregular w hw)
      crit_in_sublevel_finite := fun R => Set.finite_empty.subset (fun w hw => (hregular w hw.1).elim)
      critIdx_unique := fun p hp => False.elim (hregular p hp)
      self_indexed := fun w hw => False.elim (hregular w hw)
      X_self_nn := fun w => by rw [hLieF]; norm_num
      X_self_pos := fun w => ⟨fun _ => hregular w,fun _ => by rw [hLieF]; norm_num⟩
      X_self_spread := hspread }
  let V₀ : Set Wmod := {w | cappedHeight Umod w < 1/8}
  let V₁ : Set Wmod := {w | 7/8 < cappedHeight Umod w}
  let C : BoundedSpreadBoundaryCollar5D S :=
    { V₀ := V₀
      V₁ := V₁
      β := fun _ => 0
      hV₀_open := isOpen_lt (continuous_cappedHeight Umod) continuous_const
      hV₁_open := isOpen_lt continuous_const (continuous_cappedHeight Umod)
      hV₀₁_disj := by
        rw [Set.disjoint_left]
        intro w hw₀ hw₁
        change cappedHeight Umod w < 1/8 at hw₀
        change 7/8 < cappedHeight Umod w at hw₁
        linarith
      hM₀_V₀ := by rintro _ ⟨x,rfl⟩; norm_num [V₀,cappedHeight,cappedBottom]
      hM₁_V₁ := by rintro _ ⟨u,rfl⟩; norm_num [V₁,cappedHeight,cappedTop]
      hV₁_sub := fun w hw => ⟨by change 7/8 < (w.1.2:ℝ) at hw; linarith,Set.mem_univ _⟩
      hβ_sm := contDiff_const
      hβ_bound := by intro s; norm_num
      hF_collar := fun w _ => by change F w = _; simp [F,cappedHeight]
      hr_bot_indep := fun w _ => rfl
      hr_top_indep := fun w _ hw => rfl
      hr_bot_sm := hf
      hr_top_sm := hf.comp contMDiff_subtype_val }
  refine ⟨S,C,hregular,fun w => ?_,fun _ => rfl,fun _ => rfl,rfl,rfl⟩
  rfl

#print axioms w2_exists_regular_vertical_model_source
end Poincare4DModern.Outer
