import ArcVelocityCoordinates
import ArcTransverseFrame

/-! Actual three-column tangent complement to a regular arc in a smooth
four-manifold. Parallel coordinates and all complementary columns are
constructed; no global tangent trivialization or frame is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open DifferentialGeometry
open CleanArcRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Linear combinations of actual smooth tangent columns are jointly smooth
along the same base curve. -/
theorem contMDiffOn_frame_combination {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) {ι : Type*} [Fintype ι]
    {J : Set ℝ} (hJ : IsOpen J)
    (F : ι → ∀ t, TangentSpace I (γ t))
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (F i t) : TangentBundle I M)) J)
    {a : ℝ → ι → ℝ} (ha : ContDiffOn ℝ ∞ a J) :
    ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (∑ i, a t i • F i t) : TangentBundle I M)) J := by
  classical
  intro t ht
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hγ t,?_⟩
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hFi (i : ι) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞
      (fun s => (e (TotalSpace.mk' E (γ s) (F i s))).2) t :=
    (Bundle.contMDiffAt_totalSpace.mp ((hF i t ht).contMDiffAt (hJ.mem_nhds ht))).2
  have hc := (ha.contDiffAt (hJ.mem_nhds ht)).contMDiffAt
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞
      (fun s => ∑ i, a s i • (e (TotalSpace.mk' E (γ s) (F i s))).2) t := by
    apply ContMDiffAt.sum
    intro i _
    exact (contMDiffAt_pi_module_iff.mp hc i).smul (hFi i)
  apply hs.congr_of_eventuallyEq
  have he : ∀ᶠ s in 𝓝 t, γ s ∈ e.baseSet :=
    hγ.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  filter_upwards [he] with s hs
  have heval (v : TangentSpace I (γ s)) :
      e.linearMapAt ℝ (γ s) v = (e (TotalSpace.mk' E (γ s) v)).2 :=
    congrFun (e.coe_linearMapAt_of_mem hs) v
  change (e (TotalSpace.mk' E (γ s) (∑ i, a s i • F i s))).2 =
    ∑ i, a s i • (e (TotalSpace.mk' E (γ s) (F i s))).2
  simp only [← heval,map_sum,map_smul]

/-- A complete smooth complement to the actual arc velocity. The displayed
four-column independence is derived on the whole compact interval. -/
theorem exists_manifold_arc_normal_frame
    (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Fin 3 → ∀ t, TangentSpace I (γ t),
      (∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
        (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M))
        (Ioo (-ε) (1+ε))) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        LinearIndependent ℝ (Fin.cons (arcVelocity (I := I) γ t) (fun i => V i t)) := by
  classical
  obtain ⟨ε,hε,F,hFs,hleft,hright,hsmooth⟩ := exists_smooth_arc_tangent_coordinates g γ hγ
  have hcc : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  let A := Fin (Module.finrank ℝ E) → ℝ
  let B : A ≃L[ℝ] FourSpace :=
    (LinearEquiv.ofFinrankEq A FourSpace (by simp [A,hdim,Module.finrank_prod])).toContinuousLinearEquiv
  let u₀ : ℝ → A := fun t => frameCoordinates g γ F t (arcVelocity (I := I) γ t)
  have hu₀ : ContDiffOn ℝ ∞ u₀ (Ioo (-ε) (1+ε)) :=
    hsmooth _ (contMDiff_arcVelocity hγ).contMDiffOn
  obtain ⟨u,hu,hue⟩ := hu₀.contMDiffOn.exists_extension_uIcc isOpen_Ioo
    (a := 0) (b := 1) (by simpa only [uIcc_of_le zero_le_one] using hcc)
  have heq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t = u₀ t :=
    (hue t (by simpa only [uIcc_of_le zero_le_one] using ht)).eq_of_nhds
  have hun (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : B (u t) ≠ 0 := by
    intro h
    have hz : u t = 0 := B.injective (h.trans B.map_zero.symm)
    have hv := hleft t (hcc ht) (arcVelocity (I := I) γ t)
    change (∑ i, u₀ t i • F i t) = arcVelocity (I := I) γ t at hv
    rw [← heq t ht,hz] at hv
    have hv0 : arcVelocity (I := I) γ t = 0 := by
      change (∑ i, (0:ℝ) • F i t) = arcVelocity (I := I) γ t at hv
      simpa only [zero_smul,Finset.sum_const_zero] using hv.symm
    have hone : (1:ℝ)=0 := hreg t ht (by simpa only [arcVelocity,map_zero] using hv0)
    exact one_ne_zero hone
  obtain ⟨v,w,N,hN,_,hLI⟩ := exists_arc_transverse_frame (B.contDiff.comp hu.contDiff) hun
  let a : Fin 3 → ℝ → A := ![fun _ => B.symm v,fun _ => B.symm w,fun t => B.symm (N t)]
  let V : Fin 3 → ∀ t, TangentSpace I (γ t) := fun j t => ∑ i, a j t i • F i t
  have ha (j : Fin 3) : ContDiff ℝ ∞ (a j) := by
    fin_cases j
    · exact contDiff_const
    · exact contDiff_const
    · exact B.symm.contDiff.comp hN
  refine ⟨ε,hε,V,(fun j => contMDiffOn_frame_combination hγ isOpen_Ioo F hFs (ha j).contDiffOn),?_⟩
  intro t ht
  let L : TangentSpace I (γ t) →ₗ[ℝ] FourSpace :=
    B.toLinearEquiv.toLinearMap.comp (frameCoordinates g γ F t)
  have he (i : Fin 4) : L ((Fin.cons (arcVelocity (I := I) γ t) (fun j => V j t) : Fin 4 → TangentSpace I (γ t)) i) =
      (![B (u t),v,w,N t] : Fin 4 → FourSpace) i := by
    fin_cases i
    · change B (u₀ t) = B (u t)
      rw [heq t ht]
    · change B (frameCoordinates g γ F t (∑ i, a 0 t i • F i t)) = v
      rw [hright t (hcc ht)]
      exact B.apply_symm_apply v
    · change B (frameCoordinates g γ F t (∑ i, a 1 t i • F i t)) = w
      rw [hright t (hcc ht)]
      exact B.apply_symm_apply w
    · change B (frameCoordinates g γ F t (∑ i, a 2 t i • F i t)) = N t
      rw [hright t (hcc ht)]
      exact B.apply_symm_apply (N t)
  apply LinearIndependent.of_comp L
  convert hLI t ht using 1
  funext i
  exact he i

end Poincare4D.ManifoldArcRealization
