import HLFLocal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem hlf_rate_smoothOn {f : W U → ℝ} {O : Set (W U)} (hO : IsOpen O)
    (hf : ContMDiffOn nativeModel 𝓘(ℝ) ∞ f O)
    {V : (w : W U) → TangentSpace nativeModel w}
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun w => (⟨w,V w⟩ : TangentBundle nativeModel (W U)))) :
    ContMDiffOn nativeModel 𝓘(ℝ) ∞ (fun w => haD f w (V w)) O := by
  intro w hw
  exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).contMDiffAt.comp w
    (((hf.contMDiffAt (hO.mem_nhds hw)).contMDiffAt_tangentMap (by simp)).comp w
      hV.contMDiffAt)).contMDiffWithinAt

theorem hlf_finish_field {X : Set (W U)} (N : NeatFrontier U X) (K : Set (W U))
    (V : (w : W U) → TangentSpace nativeModel w)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun w => (⟨w,V w⟩ : TangentBundle nativeModel (W U))))
    (ht : NativeFlow.TangentToEnds U V) (hc : IsCompact (tsupport V))
    (O : Set (W U)) (hO : IsOpen O) (hKO : K ⊆ O)
    (hr : ∀ w ∈ O, haD N.ρ w (V w) = 1) : Nonempty (HALevelFieldData N K) := by
  have hB : IsOpen {w : W U | 0 < haD (haQb N) w (V w)} :=
    isOpen_Ioi.preimage (contMDiffOn_univ.mp
      (hlf_rate_smooth (hlf_Qb_smooth N) (hV.contMDiffOn (s := univ)))).continuous
  let T : Set (W U) := {w | haPi U w ∈ U}
  have hT : IsOpen T := U.isOpen.preimage haPi_smooth.continuous
  have hTC : IsOpen (T ∩ {w | 0 < haD (haQt N) w (V w)}) :=
    (hlf_rate_smoothOn hT (hlf_Qt_smooth N) hV).continuousOn.isOpen_inter_preimage hT isOpen_Ioi
  refine ⟨{
    V := V
    smooth := hV
    tangent := ht
    compact := hc
    N0 := O
    N0_open := hO
    K_sub := hKO
    rate := hr
    Nb := {w | 0 < haD (haQb N) w (V w)}
    Nb_open := hB
    Kb_sub := ?_
    b_clock := fun _ h => h
    Nt := T ∩ {w | 0 < haD (haQt N) w (V w)}
    Nt_open := hTC
    Kt_sub := ?_
    t_inU := fun _ h => h.1
    t_clock := fun _ h => h.2 }⟩
  · rintro w ⟨hw,⟨p,rfl⟩⟩
    have hh : haD (haHeight U) (bottom (U : Set P) p) (V _) = 0 :=
      ht _ (Or.inl ⟨p,rfl⟩)
    have hb := (hlf_bottom_rate N p (V _) hh).symm.trans (hr _ (hKO hw))
    change 0 < haD (haQb N) _ (V _)
    rw [hb]; norm_num
  · rintro w ⟨hw,⟨p,rfl⟩⟩
    refine ⟨p.property,?_⟩
    have hh : haD (haHeight U) (top (U : Set P) p) (V _) = 0 :=
      ht _ (Or.inr ⟨p,rfl⟩)
    have hb := (hlf_top_rate N p (V _) hh).symm.trans (hr _ (hKO hw))
    change 0 < haD (haQt N) _ (V _)
    rw [hb]; norm_num
end Poincare4D.H1.Handle
