import ARCNeatCoordinates
import ARCNeatPatch
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- On every continuous curve germ, the supported stratum move is represented
by a smooth ambient germ. Inside the chart this is lift ∘ move ∘ coordinates.
Away from the compact support it is the identity. -/
theorem move_ambient_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : MoveStratumChart A E) (v : E ≃ₜ E) (hv : ContDiff ℝ ∞ (v : E → E))
    (ht : MapsTo v d.data.chart.target d.data.chart.target)
    (H : St A ≃ₜ St A) {K : Set (St A)} (hK : IsCompact K)
    (hKs : K ⊆ d.data.chart.source)
    (hconj : ∀ x ∈ d.data.chart.source, H x = d.data.chart.symm (v (d.data.chart x)))
    (hfix : ∀ x, x ∉ K → H x = x)
    (c : Disk 1 → St A) (t : Disk 1) (hc : ContinuousAt (ambient c) t) :
    ∃ F : W U → W U, ContMDiffAt nativeModel nativeModel ∞ F (ambient c t) ∧
      ambient (H ∘ c) =ᶠ[𝓝 t] F ∘ ambient c := by
  let e := d.data.chart
  have hs : ContinuousAt c t := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hc
  by_cases hct : c t ∈ e.source
  · let lift : E → W U := fun z => (e.symm z).val
    let F : W U → W U := lift ∘ (v : E → E) ∘ d.forward
    have ht' : v (d.forward (ambient c t)) ∈ e.target := by
      rw [d.forward_eq (c t) hct]
      exact ht (e.map_source hct)
    have hl : ContMDiffAt 𝓘(ℝ,E) nativeModel ∞ lift (v (d.forward (ambient c t))) :=
      d.data.inverse_smooth.contMDiffAt (e.open_target.mem_nhds ht')
    have hmid : ContMDiffAt nativeModel 𝓘(ℝ,E) ∞ ((v : E → E) ∘ d.forward) (ambient c t) :=
      hv.contMDiff.contMDiffAt.comp _ (d.forward_smooth (c t) hct)
    refine ⟨F,hl.comp (ambient c t) hmid,?_⟩
    filter_upwards [hs.preimage_mem_nhds (e.open_source.mem_nhds hct)] with s hcs
    change (H (c s)).val = (e.symm (v (d.forward (c s).val))).val
    rw [hconj (c s) hcs,d.forward_eq (c s) hcs]
  · have hctK : c t ∉ K := fun h => hct (hKs h)
    refine ⟨id,contMDiffAt_id,?_⟩
    filter_upwards [hs.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hctK)] with s hcs
    exact congrArg Subtype.val (hfix (c s) hcs)

/-- The same local ambient germ acts on smooth and merely differentiable curves. -/
abbrev HasSmoothCurveGerms (H : St A ≃ₜ St A) : Prop :=
  ∀ (c : Disk 1 → St A) (t : Disk 1), ContinuousAt (ambient c) t →
    ∃ F : W U → W U, ContMDiffAt nativeModel nativeModel ∞ F (ambient c t) ∧
      ambient (H ∘ c) =ᶠ[𝓝 t] F ∘ ambient c

theorem curve_smooth_of_germs (H : St A ≃ₜ St A) (hg : HasSmoothCurveGerms H)
    (c : Disk 1 → St A) (hc : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c)) :
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient (H ∘ c)) := by
  intro t
  obtain ⟨F,hF,he⟩ := hg c t (hc t).continuousAt
  exact (hF.comp t (hc t)).congr_of_eventuallyEq he

theorem curve_mdifferentiable_of_germs (H : St A ≃ₜ St A) (hg : HasSmoothCurveGerms H)
    (c : Disk 1 → St A) (t : Disk 1)
    (hc : MDifferentiableAt 𝓘(ℝ,Disk 1) nativeModel (ambient c) t) :
    MDifferentiableAt 𝓘(ℝ,Disk 1) nativeModel (ambient (H ∘ c)) t := by
  obtain ⟨F,hF,he⟩ := hg c t hc.continuousAt
  exact ((hF.mdifferentiableAt (by simp)).comp t hc).congr_of_eventuallyEq he

/-- Injective manifold differential on Disk 1 implies differentiability at the
point. Then the inverse ambient germ gives a factorization of the old
differential through the new one. No smooth-curve hypothesis is used. -/
theorem curve_immersion_of_inverse_germs (H : St A ≃ₜ St A)
    (hg : HasSmoothCurveGerms H) (hgi : HasSmoothCurveGerms H.symm)
    (c : Disk 1 → St A) (t : Disk 1)
    (hc : Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient c) t)) :
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient (H ∘ c)) t) := by
  have hcd : MDifferentiableAt 𝓘(ℝ,Disk 1) nativeModel (ambient c) t := by
    exact mdifferentiableAt_of_mfderiv_injective hc
  have hd := curve_mdifferentiable_of_germs H hg c t hcd
  obtain ⟨G,hG,hGcomp⟩ := hgi (H ∘ c) t hd.continuousAt
  have he : ambient c =ᶠ[𝓝 t] G ∘ ambient (H ∘ c) := by
    filter_upwards [hGcomp] with u hu
    change (H.symm (H (c u))).val = G ((H (c u)).val) at hu
    change (c u).val = G ((H (c u)).val)
    simpa only [H.symm_apply_apply] using hu
  have hderiv : mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient c) t =
      (mfderiv nativeModel nativeModel G (ambient (H ∘ c) t)).comp
        (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient (H ∘ c)) t) :=
    he.mfderiv_eq.trans (mfderiv_comp t (hG.mdifferentiableAt (by simp)) hd)
  intro a b hab
  apply hc
  rw [hderiv]
  exact congrArg (mfderiv nativeModel nativeModel G (ambient (H ∘ c) t)) hab

/-- Package the topological chart extension and its four frozen curve laws. -/
theorem chartMove_of_supported {n : ℕ}
    (d : MoveStratumChart A (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hv : ContDiff ℝ ∞ (v : _ → _)) (hvi : ContDiff ℝ ∞ (v.symm : _ → _))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKt : K ⊆ d.data.chart.target)
    (hKO : ∀ z ∈ K, d.data.chart.symm z ∈ exterior A)
    (hoff : ∀ z, z ∉ K → v z = z) :
    ∃ m : ChartMove A,
      ∀ x ∈ d.data.chart.source, m.homeo x = d.data.chart.symm (v (d.data.chart x)) := by
  let e := d.data.chart
  obtain ⟨H,hL,hLs,hc,hci,hf,hfi⟩ := ARC.extend_supported_conjugation e v hK hKt hoff
  have htarget := ARC.mapsTo_of_fixed_outside v hKt hoff
  have htargeti := ARC.mapsTo_of_fixed_outside v.symm hKt (ARC.symm_fixed_outside v hoff)
  have hg : HasSmoothCurveGerms H :=
    move_ambient_germ d v hv htarget H hL hLs hc hf
  have hgi : HasSmoothCurveGerms H.symm :=
    move_ambient_germ d v.symm hvi htargeti H.symm hL hLs hci hfi
  let m : ChartMove A := {
    dim := n
    chart := e
    euclidean := v
    smooth := hv
    smooth_symm := hvi
    local_support := ⟨K,hK,hKt,hoff⟩
    homeo := H
    conjugate := hc
    conjugate_symm := hci
    support_set := e.symm '' K
    compact_support := hL
    support_inside := by
      intro x hx
      refine ⟨hLs hx,?_⟩
      obtain ⟨z,hz,rfl⟩ := hx
      exact hKO z hz
    outside := hf
    curve_smooth := curve_smooth_of_germs H hg
    curve_immersion := curve_immersion_of_inverse_germs H hg hgi
    curve_smooth_symm := curve_smooth_of_germs H.symm hgi
    curve_immersion_symm := curve_immersion_of_inverse_germs H.symm hgi hg }
  exact ⟨m,hc⟩
end Poincare4D.H1.Handle.H1I2.ARCTransport
