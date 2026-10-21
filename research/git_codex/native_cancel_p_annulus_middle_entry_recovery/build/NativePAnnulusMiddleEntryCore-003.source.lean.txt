import NativePAnnulusMiddleEntryHelpers

/-! Actual same-radius annulus barriers and first outer-sphere hit.
The separate annulus finite-exit producer is an EXPLICIT conditional input.
This core is not a proof of the original raw middle-entry terminal.
Faithful specialization of reference CancelFlow2025--2105; the pointwise
outer-face/middle bridge is deliberately left to the independent supplier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePFirstAxialEntryTargets PAnnulusMiddleEntryTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Conditional core only. Both the inner radial barrier and side-defect
barrier are proved from actual same-field derivative suppliers. No successful
stay or first-hit assertion is supplied. -/
theorem nativePAnnulusOuterFaceTarget_of_exit
    (Hexit : NativePAxialAnnulusExitTargets.nativePAxialAnnulusExitTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativePAnnulusOuterFaceTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G ρs hAs hsB hcut Φ k hΦ x hx
  have hspos : 0<ρs := C.data.rhoA_pos.trans_le hAs
  obtain ⟨t₀,ht₀,hexit⟩ := Hexit D F hg hp hq hε hchart hlt C K G ρs hAs hsB hcut Φ hΦ x hx
  have hγ : Continuous (fun t:ℝ=>Φ t x) := (hΦ x).continuous
  let Ob : Set (CappedCylinder (U:Set P)) := (D.chart p hp).χ '' {y | morseNorm 5 y<C.data.ρB}
  have hObopen : IsOpen Ob := PFirstAxialEntry.isOpen_innerBall C
  have hObsymm : ∀ {z : CappedCylinder (U:Set P)},z∈Ob →
      morseNorm 5 ((D.chart p hp).χ.symm z)<C.data.ρB := by
    rintro z ⟨y,hy,rfl⟩
    rw [(D.chart p hp).χ.left_inv (PFirstAxialEntry.closed_coordinate_source C hy.le)]
    exact hy
  have hinv : ∀ t : ℝ,0≤t → (∀ s∈Icc 0 t,Φ s x∈Ob) →
      ∀ s∈Icc 0 t,Φ s x∈pAxialAnnulus C K ρs := by
    intro t _ hltOb
    have hQ : IsClosed {s:ℝ | Φ s x∈pAxialAnnulus C K ρs} :=
      (PFirstAxialEntry.isCompact_annulus C K hAs).isClosed.preimage hγ
    refine Icc_subset_of_isClosed_of_step hQ (by
      change Φ 0 x∈pAxialAnnulus C K ρs
      rw [Φ.map_zero_apply]
      exact hx) fun s hs hIcc=>?_
    have hsW : Φ s x∈pAxialAnnulus C K ρs := hIcc (right_mem_Icc.2 hs.1)
    have hsWb := PFirstAxialEntry.annulus_subset_closedBall C K ρs hsW
    have hsT := PFirstAxialEntry.closedBall_target C hsWb
    have hsO := annulus_subset_openAnnulus C K hε hchart hAs hsW
    obtain ⟨h1,h2,h3⟩ := inverse_mem_annulus C K hsW
    have hy3 := (inverse_mem_openAnnulus C hchart hsO).2
    obtain ⟨d₁,hd₁,hO⟩ := exists_Icc_curve_mem_open hγ
      (isOpen_pOpenAnnulus C hchart (ρs/2)) hsO
    have hev₁ : ∀ᶠ u in 𝓝[>] s,ρs≤morseNorm 5 ((D.chart p hp).χ.symm (Φ u x)) := by
      rcases h1.lt_or_eq with hltN | heqN
      · have hmem : Φ s x∈pOpenAnnulus C ρs :=
          ⟨(D.chart p hp).χ.symm (Φ s x),⟨hltN,hy3⟩,(D.chart p hp).χ.right_inv hsT⟩
        have hev : ∀ᶠ u in 𝓝[>] s,Φ u x∈pOpenAnnulus C ρs :=
          nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds
            ((isOpen_pOpenAnnulus C hchart ρs).mem_nhds hmem))
        filter_upwards [hev] with u hu
        exact (inverse_mem_openAnnulus C hchart hu).1.le
      · have hd := PFirstAxialEntry.morseNormSq_rate k Φ hΦ x s
          (openAnnulus_subset_ball C (ρs/2) hsO)
        have hpos := PAxialAnnulusGeometry.inner_sphere_dot_positive
          hg hε hchart hlt C K ρs hAs hsB hcut heqN.symm h3
        have hev := PFirstAxialEntry.eventually_gt_of_hasDerivAt_pos (by linarith :
          0<2*CancelModel.dot ((D.chart p hp).χ.symm (Φ s x))
            (PChartFlowRates.actualPVelocity k ((D.chart p hp).χ.symm (Φ s x)))) hd
        filter_upwards [hev] with u hu
        have hsq : ρs^2<morseNorm 5 ((D.chart p hp).χ.symm (Φ u x))^2 := by
          rw [heqN]
          exact hu
        exact ((pow_lt_pow_iff_left₀ hspos.le (ModelField.morseNorm_nonneg _) two_ne_zero).1 hsq).le
    obtain ⟨u₁,hu₁,hsub₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev₁
    refine mem_nhdsGT_iff_exists_Ioc_subset.2
      ⟨min (min u₁ (s+d₁)) t,lt_min (lt_min hu₁ (by linarith)) hs.2,fun u hu=>?_⟩
    have huu : u≤u₁ := hu.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hud : u ≤ s+d₁ := hu.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hut : u≤t := hu.2.trans (min_le_right _ _)
    have hOp : ∀ v∈Icc s u,Φ v x∈pOpenAnnulus C (ρs/2) := fun v hv=>
      hO v ⟨hv.1,hv.2.trans hud⟩
    have hanti := axialDefect_antitone_on hg hε hchart hlt C K Φ hΦ x
      (by linarith : 0≤ρs/2) hOp
    have hB' := hanti (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le) hu.1.le
    have huOb := hltOb u ⟨hs.1.trans hu.1.le,hut⟩
    have huT : Φ u x∈(D.chart p hp).χ.target := by
      obtain ⟨y,hy,hyx⟩ := huOb
      exact PFirstAxialEntry.closedBall_target C
        ⟨y,(show morseNorm 5 y<C.data.ρB from hy).le,hyx⟩
    exact ⟨(D.chart p hp).χ.symm (Φ u x),
      ⟨hsub₁ ⟨hu.1,huu⟩,(hObsymm huOb).le,hB'.trans h3⟩,(D.chart p hp).χ.right_inv huT⟩
  have hhit : ∃ s∈Icc 0 t₀,Φ s x∈Obᶜ := by
    by_contra h
    push Not at h
    exact hexit (hinv t₀ ht₀ (fun s hs=>not_not.1 (h s hs)) t₀ (right_mem_Icc.2 ht₀))
  obtain ⟨s₀,hs₀,hs₀E,hmin⟩ := PFirstAxialEntry.exists_first_time hObopen.isClosed_compl hγ hhit
  have hbefore : ∀ s∈Ico 0 s₀,Φ s x∈pAxialAnnulus C K ρs := fun s hs=>
    hinv s hs.1 (fun u hu=>not_not.1 (hmin u ⟨hu.1,hu.2.trans_lt hs.2⟩)) s
      (right_mem_Icc.2 hs.1)
  have hs₀W : Φ s₀ x∈pAxialAnnulus C K ρs := by
    rcases hs₀.1.eq_or_lt with h | h
    · rw [←h,Φ.map_zero_apply]
      exact hx
    · refine (PFirstAxialEntry.isCompact_annulus C K hAs).isClosed.mem_of_tendsto
        (hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio s₀))) ?_
      filter_upwards [Ico_mem_nhdsLT h] with s hs using hbefore s hs
  have hall : ∀ s∈Icc 0 s₀,Φ s x∈pAxialAnnulus C K ρs := fun s hs=>by
    rcases hs.2.eq_or_lt with h | h
    · rw [h]
      exact hs₀W
    · exact hbefore s ⟨hs.1,h⟩
  obtain ⟨_,h2,_⟩ := inverse_mem_annulus C K hs₀W
  have hρ : morseNorm 5 ((D.chart p hp).χ.symm (Φ s₀ x))=C.data.ρB := by
    refine le_antisymm h2 ?_
    by_contra h
    push Not at h
    exact hs₀E ⟨(D.chart p hp).χ.symm (Φ s₀ x),h,
      (D.chart p hp).χ.right_inv (PFirstAxialEntry.closedBall_target C
        (PFirstAxialEntry.annulus_subset_closedBall C K ρs hs₀W))⟩
  exact ⟨s₀,hs₀.1,hs₀W,hρ,hall⟩

#print axioms nativePAnnulusOuterFaceTarget_of_exit
end Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry
