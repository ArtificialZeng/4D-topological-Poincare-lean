import I3CParameterIFT
import I3CChartVectors

noncomputable section
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3MarkedAmbient

variable {F G B E H M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  [TopologicalSpace B] [ChartedSpace G B] {J : ModelWithCorners ℝ F G}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- A local matching field with a smooth coefficient read on a full open
set in the ambient model space, including when the center is on a face. -/
structure LocalAmbientLift (c : B → M) (S : B → TangentBundle I M) (x : M) where
  region : Set M
  region_open : IsOpen region
  center_mem : x ∈ region
  region_chart : region ⊆ (extChartAt I x).source
  fullDomain : Set E
  fullDomain_open : IsOpen fullDomain
  mapsTo_fullDomain : MapsTo (extChartAt I x) region fullDomain
  coefficients : E → E
  coeff_smooth : ContDiffOn ℝ ∞ coefficients fullDomain
  field : (y : M) → TangentSpace I y
  field_write : ∀ y ∈ region, field y =
    mfderivWithin 𝓘(ℝ,E) I (extChartAt I x).symm (range I)
      (extChartAt I x y) (coefficients (extChartAt I x y))
  smooth : ContMDiffOn I I.tangent ∞ (fun y => (⟨y,field y⟩ : TangentBundle I M)) region
  on_trace : ∀ z, c z ∈ region → field (c z) = (S z).2

/-- Recover a source parameter on the exact trace before extending the
ambient tangent coordinates. Embeddedness excludes every other segment
of the trace from this particular ambient chart patch. -/
theorem local_ambient_lift_of_parameter
    {c : B → M} (hc : ContMDiff J I ∞ c) (he : IsEmbedding c)
    {p : ℝ → B} (hp : ContMDiff 𝓘(ℝ) J ∞ p) (hpo : IsOpenMap p)
    (S : B → TangentBundle I M) (hs : ContMDiff J I.tangent ∞ S)
    (hbase : ∀ z, (S z).1 = c z)
    (t₀ : ℝ) (hi : Injective (mfderiv 𝓘(ℝ) I (c ∘ p) t₀)) :
    Nonempty (LocalAmbientLift c S (c (p t₀))) := by
  let x := c (p t₀)
  let e := extChartAt I x
  let g := c ∘ p
  let f := e ∘ g
  have hg : ContMDiff 𝓘(ℝ) I ∞ g := hc.comp hp
  let Q := g ⁻¹' e.source
  have hQ : IsOpen Q := (isOpen_extChartAt_source (I := I) x).preimage hg.continuous
  have ht : t₀ ∈ Q := mem_extChartAt_source x
  have hChart : ContMDiffOn I 𝓘(ℝ,E) ∞ e e.source := by
    simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x))
  have hf : ContDiffOn ℝ ∞ f Q :=
    contMDiffOn_iff_contDiffOn.mp (hChart.comp hg.contMDiffOn (fun _ h => h))
  have hfc : Injective (fderiv ℝ f t₀) := by
    have hd := mfderiv_comp t₀
      ((hChart.contMDiffAt ((isOpen_extChartAt_source (I := I) x).mem_nhds ht)).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
    have hId : mfderiv I 𝓘(ℝ,E) e (g t₀) = (ContinuousLinearMap.id ℝ E) :=
      mfderiv_extChartAt_self (I := I) (x := x)
    rw [hId] at hd
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ,E) f t₀ : ℝ →L[ℝ] E) =
      (ContinuousLinearMap.id ℝ E).comp (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ) I g t₀) at hd
    rw [ContinuousLinearMap.id_comp] at hd
    have hh : fderiv ℝ f t₀ = (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ) I g t₀) := by
      rw [mfderiv_eq_fderiv] at hd
      exact hd
    exact hh.symm ▸ hi
  obtain ⟨r,O,A,hO,hxO,hA,htA,hAQ,hr,hra,hfa,hl⟩ :=
    local_parameter_recovery hQ ht hf hfc
  obtain ⟨U,hU,hUE⟩ := he.isInducing.isOpen_iff.mp (hpo A hA)
  have hUx : x ∈ U := by
    change p t₀ ∈ c ⁻¹' U
    rw [hUE]
    exact ⟨t₀,htA,rfl⟩
  let W := (U ∩ e.source) ∩ e ⁻¹' O
  have hW : IsOpen W :=
    (hChart.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (hU.inter (isOpen_extChartAt_source (I := I) x)) hO
  have hWx : x ∈ W := ⟨⟨hUx,mem_extChartAt_source x⟩,hxO⟩
  let R (t : ℝ) : E := (tangentMap I 𝓘(ℝ,E) e (S (p t))).2
  have hsQ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)).tangent ∞
      (tangentMap I 𝓘(ℝ,E) e ∘ S ∘ p) Q :=
    (smooth_forward_chart_tangent x).comp (hs.comp hp).contMDiffOn
      (fun t ht => show (S (p t)).1 ∈ e.source from (hbase (p t)).symm ▸ ht)
  have hsR : ContDiffOn ℝ ∞ R Q :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ,E)).comp_contMDiffOn hsQ)
  let V : E → E := R ∘ r
  have hv : ContDiffOn ℝ ∞ V O := (hsR.mono hAQ).comp hr hra
  let v (y : M) : TangentSpace I y :=
    mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e y) (V (e y))
  have hWalk : ContMDiffOn I I.tangent ∞ (fun y => (⟨y,v y⟩ : TangentBundle I M)) W :=
    smooth_reverse_chart_vector x hv (fun _ h => h.1.2) (fun _ h => h.2)
  refine ⟨⟨W,hW,hWx,(fun _ h => h.1.2),O,hO,(fun _ h => h.2),V,hv,v,fun _ _ => rfl,hWalk,?_⟩⟩
  intro z hz
  have hzU : z ∈ p '' A := hUE ▸ (show z ∈ c ⁻¹' U from hz.1.1)
  obtain ⟨t,ht,heq⟩ := hzU
  subst z
  have hBack : r (e (c (p t))) = t := hl t ht
  have hForward : V (e (c (p t))) =
      mfderiv I 𝓘(ℝ,E) e (c (p t)) (S (p t)).2 := by
    change R (r (e (c (p t)))) = _
    rw [hBack]
    have heq : (S (p t)).1 = c (p t) := hbase _
    let k (y : M) : E := (mfderiv I 𝓘(ℝ,E) e y) (S (p t)).2
    exact congrArg k heq
  let k : E → E := mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e (c (p t)))
  exact (congrArg k hForward).trans
    (reverse_forward_chart_vector x (show c (p t) ∈ e.source from hz.1.2) (S (p t)).2)

end Poincare4D.H1.Handle.I3MarkedAmbient
