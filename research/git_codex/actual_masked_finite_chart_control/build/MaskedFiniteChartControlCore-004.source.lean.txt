import MaskedFiniteChartControlGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedFiniteChartControl
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedTransversality ActualMaskedCapSphereFeet

/-- Finite intersection of genuine zero-parameter open rooms. The finite
intersection and the chart function also handle an empty old label type. -/
theorem maskedFiniteChartControlTarget_holds : maskedFiniteChartControlTarget := by
  intro X _ _ _ _ cap g C _hC P G Q χ eta0 heta0 _hetarho
    _hcap hg hcapInt _hχ _hχrange hsupport hχone _hjoint e he0 he _htrans
  classical
  let : Fintype (oldMixed cap g C) := Q.finite_pairs.fintype
  have hΩ : ∀ j : oldMixed cap g C,j.val.1∈G.Omega := by
    intro j
    have hx1 : χ j.val.1=1 := (hχone j).self_of_nhds
    exact hsupport (subset_closure (show j.val.1∈Function.support χ from by
      change χ j.val.1≠0
      rw [hx1]
      exact one_ne_zero))
  have hInv := fun j : oldMixed cap g C=>
    same_g_zero_inverse_chart G j.val.1 (hΩ j) (hcapInt _ j.property.1)
  choose charts hbase hzero rad hrad _hradρ hrooms using hInv
  have hMask : ∀ j : oldMixed cap g C,
      ∃ U : Set ℂ,IsOpen U ∧ j.val.1∈U ∧ ∀ z∈U,χ z=1 := by
    intro j
    obtain ⟨U,hsub,hopen,hx⟩ := _root_.mem_nhds_iff.mp (hχone j)
    exact ⟨U,hopen,hx,fun z hz=>hsub hz⟩
  choose U hUopen hxU hUχ using hMask
  have hfoot : ∀ j : oldMixed cap g C,
      Continuous (fun v : ball (0:ℂ) eta0=>(e v j).val) :=
    fun j=>he.comp (continuous_id.prodMk continuous_const)
  have hleft : ∀ j : oldMixed cap g C,
      Continuous (fun v : ball (0:ℂ) eta0=>(e v j).val.1) :=
    fun j=>continuous_fst.comp (hfoot j)
  have hcoord : ∀ j : oldMixed cap g C,
      Continuous (fun v : ball (0:ℂ) eta0=>((e v j).val.1-j.val.1,v.val)) :=
    fun j=>((hleft j).sub continuous_const).prodMk continuous_subtype_val
  let V : Set (ball (0:ℂ) eta0) := ⋂ j : oldMixed cap g C,
    (fun v : ball (0:ℂ) eta0=>(e v j).val.1) ⁻¹' U j ∩
      (fun v : ball (0:ℂ) eta0=>((e v j).val.1-j.val.1,v.val)) ⁻¹'
        ball (0:ℂ × ℂ) (rad j)
  have hVopen : IsOpen V := isOpen_iInter_of_finite fun j=>
    ((hUopen j).preimage (hleft j)).inter (isOpen_ball.preimage (hcoord j))
  let v0 : ball (0:ℂ) eta0 := ⟨0,mem_ball_self heta0⟩
  have hV0 : v0∈V := by
    refine mem_iInter.mpr fun j=>?_
    have h0 : (e v0 j).val.1=j.val.1 := congrArg Prod.fst (he0 j)
    refine ⟨?_,?_⟩
    · change (e v0 j).val.1∈U j
      rw [h0]
      exact hxU j
    · change ((e v0 j).val.1-j.val.1,(0:ℂ))∈ball (0:ℂ × ℂ) (rad j)
      simpa [h0] using (mem_ball_self (hrad j) : (0:ℂ × ℂ)∈ball 0 (rad j))
  obtain ⟨b,hb,hbV⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hV0)
  let eta := min b eta0/2
  have heta : 0<eta := by dsimp [eta]; positivity
  have hetab : eta<b := by dsimp [eta]; have := min_le_left b eta0; linarith
  have hetaeta0 : eta<eta0 := by dsimp [eta]; have := min_le_right b eta0; linarith
  let inc : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
    fun v=>⟨v.val,ball_subset_ball hetaeta0.le v.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hincV : ∀ v : ball (0:ℂ) eta,inc v∈V := by
    intro v
    apply hbV
    change dist v.val 0<b
    exact (mem_ball.mp v.property).trans hetab
  have hall : ∀ (v : ball (0:ℂ) eta) (j : oldMixed cap g C),
      maskedParallel G χ v.val (e (inc v) j).val.1∈(charts j).source ∧
      g (e (inc v) j).val.2∈(charts j).source ∧
      (fun z : ℂ=>charts j (maskedParallel G χ v.val z)) =ᶠ[𝓝 (e (inc v) j).val.1]
        (fun z : ℂ=>(z-j.val.1,v.val)) ∧
      fderiv ℝ (fun z : ℂ=>charts j (maskedParallel G χ v.val z))
        (e (inc v) j).val.1=ContinuousLinearMap.inl ℝ ℂ ℂ ∧
      ContDiffAt ℝ ∞ (fun y : ℂ=>charts j (g y)) (e (inc v) j).val.2 := by
    intro v j
    have hvj := mem_iInter.mp (hincV v) j
    change (e (inc v) j).val.1∈U j ∧
      ((e (inc v) j).val.1-j.val.1,v.val)∈ball (0:ℂ × ℂ) (rad j) at hvj
    obtain ⟨hsource,hgerm⟩ := masked_chart_source_germ G χ (charts j)
      j.val.1 (rad j) (hrooms j) (U j) (hUopen j) (hUχ j)
      (e (inc v) j).val.1 v.val hvj.1 hvj.2
    have hsourceg : g (e (inc v) j).val.2∈(charts j).source :=
      (e (inc v) j).property.2.2 ▸ hsource
    exact ⟨hsource,hsourceg,hgerm,masked_chart_first_fderiv _ _ _ _ hgerm,
      written_opposing_contDiffAt g hg (charts j) _ hsourceg⟩
  refine ⟨eta,heta,hetaeta0,charts,fun j=>⟨hbase j,hzero j⟩,hall,?_⟩
  intro j
  have hright : Continuous (fun v : ball (0:ℂ) eta=>(e (inc v) j).val.2) :=
    continuous_snd.comp ((hfoot j).comp hinc)
  apply continuous_iff_continuousAt.mpr
  intro v
  have hd : ContinuousAt (fderiv ℝ (fun y : ℂ=>charts j (g y)))
      (e (inc v) j).val.2 :=
    (hall v j).2.2.2.2.continuousAt_fderiv (by simp)
  exact ContinuousAt.comp
    (f := fun w : ball (0:ℂ) eta=>(e (inc w) j).val.2)
    (g := fderiv ℝ (fun y : ℂ=>charts j (g y))) (x := v)
    hd (hright.continuousAt (x := v))

end Poincare4D.ActualMaskedFiniteChartControl
#print axioms Poincare4D.ActualMaskedFiniteChartControl.maskedFiniteChartControlTarget_holds
