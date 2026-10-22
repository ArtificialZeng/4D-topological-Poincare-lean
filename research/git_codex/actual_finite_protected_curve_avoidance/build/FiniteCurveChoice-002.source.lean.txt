import CurveMasterRegions
import FiniteTransverseChoice

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ManifoldRelativeImmersion ActualProtectedCurveAvoidance
open FiniteNativePatchFamily ActualFiniteSelfTransversality CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem continuous_update_parameter {n : ℕ} (v : Parameters n) (i : Fin n) :
    Continuous (fun w : Ambient=>Function.update v i w) := by
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j
    have he : (fun w : Ambient=>Function.update v i w i)=(fun w : Ambient=>w) := by
      funext w
      exact Function.update_self i w v
    rw [he]
    exact continuous_id
  · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : Ambient=>v j))

/-- Genuine finite same-master Sard selection. Each update's OPEN parameter
gate retains compact processed regions for ALL other curves too, rather than
passing them falsely as regions of the current curve. -/
theorem exists_finite_curve_clean_master_parameter {m n : ℕ}
    (d : ℂ → X) (c : Fin m → ℝ → ℂ) (hc : ∀ a,ContDiff ℝ ∞ (c a))
    (U : Set ℂ) (D : Fin n → IndexedCurvePacket d c U)
    (η : ℝ) (hη : 0<η) (R : Fin m → Set CurvePair) (hR : ∀ a,IsCompact (R a))
    (hinit : ∀ a,CurveFreeOn d (c a) (R a))
    (hjoint : ContMDiffOn (JointModel n) JFour ∞
      (uncurry (masterFamily (curveMasterCharts D) (curveMasterBumps D) d)) (ball 0 η ×ˢ univ))
    (hchart : ∀ v : Parameters n,‖v‖<η → ∀ j,
      MapsTo (masterFamily (curveMasterCharts D) (curveMasterBumps D) d v)
        (D j).data.sourceBuffer (D j).data.chart.source) :
    ∃ v : Parameters n,‖v‖<η ∧ ∀ a,
      CurveFreeOn (masterFamily (curveMasterCharts D) (curveMasterBumps D) d v) (c a)
        (processedCurveRegion R (fun j=>(D j).curveIndex) (fun j=>(D j).data.core) a n) := by
  classical
  let e := curveMasterCharts D
  let ρ := curveMasterBumps D
  let label := fun j=>(D j).curveIndex
  let A := fun j=>(D j).data.core
  let f := masterFamily e ρ d
  have hzero : f 0=d := ordered_zero e ρ d (List.finRange n)
  have hsmooth (v : Parameters n) (hv : ‖v‖<η) : ContMDiff IPlane JFour ∞ (f v) :=
    master_slice_smooth e ρ d η hjoint v hv
  have hmAt (v : Parameters n) (hv : ‖v‖<η) (z : ℂ) : ContinuousAt (uncurry f) (v,z) :=
    (hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa only [mem_ball,dist_zero_right] using hv,mem_univ _⟩)).continuousAt
  have H : ∀ k : ℕ,k≤n → ∃ v : Parameters n,‖v‖<η ∧
      (∀ j,k≤j.val → v j=0) ∧
      ∀ a,CurveFreeOn (f v) (c a) (processedCurveRegion R label A a k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0,by simpa only [norm_zero] using hη,fun _ _=>rfl,?_⟩
      intro a
      rw [hzero,processedCurveRegion_zero]
      exact hinit a
    | succ k ih =>
      intro hk
      obtain ⟨v,hv,htail,hfree⟩ := ih (by omega)
      let i : Fin n := ⟨k,by omega⟩
      have hik : i.val=k := rfl
      have hcur : f v=prefixFamily e ρ d i.val v := master_eq_prefix_of_tail_zero e ρ d i.val v htail
      have hu := continuous_update_parameter v i
      have hu0 : Function.update v i 0=v := Function.update_eq_self_iff.mpr (htail i (by rfl)).symm
      let F : Ambient → ℂ → X := fun w=>f (Function.update v i w)
      have hF0 : F 0=f v := by dsimp only [F];rw [hu0]
      have hFAt (z : ℂ) : ContinuousAt (uncurry F) ((0:Ambient),z) :=
        ContinuousAt.comp_of_eq (g:=uncurry f)
          (f:=fun p : Ambient × ℂ=>(Function.update v i p.1,p.2))
          (hmAt v hv z) ((hu.comp continuous_fst).prodMk continuous_snd).continuousAt
          (by change (Function.update v i 0,z)=(v,z);rw [hu0])
      have hOld (a : Fin m) : ∀ᶠ w : Ambient in 𝓝 0,
          CurveFreeOn (F w) (c a) (processedCurveRegion R label A a k) := by
        have hL := processedCurveRegion_compact R hR label A (fun j=>(D j).data.compact_core) a k
        have hfree0 : CurveFreeOn (F 0) (c a) (processedCurveRegion R label A a k) := by
          rw [hF0]
          exact hfree a
        obtain ⟨V,hVo,h0V,hV⟩ := exists_open_curve_free_parameter_tube F (c a) (hc a).continuous
          (processedCurveRegion R label A a k) hL
          (fun q _=>⟨hFAt (c a q.1),hFAt q.2⟩) hfree0
        filter_upwards [hVo.mem_nhds h0V] with w hw
        exact hV w hw
      have hball : ∀ᶠ w : Ambient in 𝓝 0,Function.update v i w∈ball 0 η :=
        hu.continuousAt.eventually (isOpen_ball.mem_nhds (by
          change Function.update v i 0∈ball 0 η
          rw [hu0]
          simpa only [mem_ball,dist_zero_right] using hv))
      have hgood : ∀ᶠ w : Ambient in 𝓝 0,Function.update v i w∈ball 0 η ∧
          ∀ a,CurveFreeOn (F w) (c a) (processedCurveRegion R label A a k) :=
        hball.and (Filter.eventually_all.mpr hOld)
      obtain ⟨δ,hδ,hδgood⟩ := Metric.eventually_nhds_iff.mp hgood
      have hcurB := hchart v hv i
      have hsupp : tsupport (D i).data.bump⊆(f v) ⁻¹' (D i).data.chart.source :=
        fun z hz=>hcurB ((D i).data.support_buffer hz)
      have hb : ∀ z,‖(D i).data.bump z‖≤1 := by
        intro z
        rw [Real.norm_of_nonneg ((D i).data.bounds z).1]
        exact ((D i).data.bounds z).2
      have hpoints : ∀ q∈(D i).data.buffer,
          f v (c (label i) q.1)∈(D i).data.chart.source ∧ f v q.2∈(D i).data.chart.source :=
        fun q hq=>⟨hcurB ((D i).data.curve_buffer hq),hcurB ((D i).data.disk_buffer hq)⟩
      obtain ⟨w,β,_hw,hwG,hdef,_hβ,_hrel,_hfixed,hclean⟩ :=
        fixedCurvePatchStepTarget_holds X (D i).data.chart (f v) (hsmooth v hv)
          (c (label i)) (hc (label i)) (D i).data.bump (D i).data.smooth
          (D i).data.compact_support hb hsupp U (D i).data.support_permitted
          (D i).data.buffer (D i).data.open_buffer hpoints (D i).data.plateau
          ∅ isCompact_empty (by intro q hq;exact False.elim hq)
          (ball 0 δ) isOpen_ball (by simpa only [mem_ball,dist_self] using hδ) 1 (by norm_num)
      have hwδ : dist w 0<δ := hwG
      have hg := hδgood hwδ
      have hnew : f (Function.update v i w)=β := by
        change masterFamily e ρ d (Function.update v i w)=β
        rw [master_after_coordinate_update e ρ d i v w (fun j hj=>htail j (by omega)),←hcur]
        exact hdef.symm
      refine ⟨Function.update v i w,?_,?_,?_⟩
      · simpa only [mem_ball,dist_zero_right] using hg.1
      · intro j hj
        have hji : j≠i := by intro h;subst j;change k+1≤k at hj;omega
        rw [Function.update_of_ne hji]
        exact htail j (by omega)
      · intro a q hq
        rcases hq with hq|hq
        · exact hg.2 a q (Or.inl hq)
        · obtain ⟨j,hja,hjk,hqcore⟩ := mem_iUnion.mp hq
          by_cases hprev : j.val<k
          · exact hg.2 a q (Or.inr (mem_iUnion.mpr ⟨j,hja,hprev,hqcore⟩))
          · have hji : j=i := Fin.ext (by dsimp only [i];omega)
            subst j
            rw [hnew,←hja]
            exact hclean q (Or.inr ((D i).data.core_buffer hqcore))
  obtain ⟨v,hv,_htail,hclean⟩ := H n le_rfl
  exact ⟨v,hv,hclean⟩

end Poincare4D.ActualFiniteProtectedCurveAvoidance
