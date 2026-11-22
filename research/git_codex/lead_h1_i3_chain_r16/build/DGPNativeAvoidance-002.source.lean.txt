import DGPChartAvoidance
import DGPChartFamily
import DGPNativeStability
import DGPFamilyUse

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3C (FiveSpace TripleParameter chartPerturb chartPerturb_of_zero)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev DiskRank (f : ℂ → W U) (x : ℂ) :=
  Injective (mfderivWithin 𝓘(ℝ,ℂ) nativeModel f (closedBall 0 1) x)

private theorem rank_of_full_read_in_chart
    (d : NativeChart U) (e : nativeCoords ≃L[ℝ] FiveSpace) {f : ℂ → W U}
    (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    {x : ℂ} (hx : x ∈ ball 0 1) (hChart : f x ∈ d.source) :
    Injective (fderiv ℝ (e ∘ d ∘ f) x) ↔ DiskRank f x := by
  have hN : (closedBall (0 : ℂ) 1) ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hc := (hf x (ball_subset_closedBall hx)).contMDiffAt hN
  have hd := (d.contMDiffOn _ hChart).contMDiffAt (d.open_source.mem_nhds hChart)
  have hcD : DifferentiableAt ℝ (d ∘ f) x := (contMDiffAt_iff_contDiffAt.mp (hd.comp x hc)).differentiableAt (by simp)
  have he : fderiv ℝ (e ∘ d ∘ f) x = e.toContinuousLinearMap.comp (fderiv ℝ (d ∘ f) x) :=
    (e.toContinuousLinearMap.hasFDerivAt.comp x hcD.hasFDerivAt).fderiv
  unfold DiskRank
  rw [he,mfderivWithin_of_mem_nhds hN]
  constructor
  · intro h
    apply (chart_read_rank_iff d (hc.mdifferentiableAt (by simp)) hChart).mp
    intro a b hab
    exact h (congrArg e hab)
  · intro h
    exact e.injective.comp ((chart_read_rank_iff d (hc.mdifferentiableAt (by simp)) hChart).mpr h)

private theorem chartPerturb_as_add (f : ℂ → FiveSpace) (χ : ℂ → ℝ)
    (p : TripleParameter) (x : ℂ) :
    chartPerturb f χ p x = f x + chartPerturb (fun _ => 0) χ p x := by
  unfold chartPerturb
  abel

/-- One native chart update secures rank and all pairs involving its compact
source patch, and preserves all previously good ranks and pairs. Other
disks are kept literally fixed in this step. -/
theorem embed_patch_without_new_collisions
    (d : NativeChart U) (f : ℂ → W U)
    (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hDisk : O ⊆ ball 0 1) (hChart : MapsTo f O d.source)
    (Q : Set (ℂ × W U)) (hQ : IsOpen Q) (hQf : ∀ z ∈ ball (0 : ℂ) 1, (z,f z) ∈ Q)
    {k : ℕ} (other : Fin k → ℂ → W U)
    (hOther : ∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (other i) (closedBall 0 1)) :
    ∃ g : ℂ → W U, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g (closedBall 0 1) ∧
      Nonempty (DiskMotion Q Oᶜ f g) ∧
      (∀ x ∈ closedBall 0 1, x ∈ K ∨ DiskRank f x → DiskRank g x) ∧
      (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, x ≠ y →
        f x ≠ f y ∨ x ∈ K ∨ y ∈ K → g x ≠ g y) ∧
      ∀ i, ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, f x ≠ other i y ∨ x ∈ K → g x ≠ other i y := by
  obtain ⟨χ,hχ,hχI,hχC,hχO,hχK⟩ := smooth_cutoff_for_compact hK hO hKO
  have hχ₁ (x : ℂ) (hx : x ∈ K) : χ x = 1 :=
    show x ∈ {z | χ z = 1} from interior_subset (hχK hx)
  let K' := tsupport χ
  let e : nativeCoords ≃L[ℝ] FiveSpace := ContinuousLinearEquiv.ofFinrankEq (by simp [nativeCoords,Module.finrank_prod])
  let c := e ∘ d ∘ f
  let cOther (i : Fin k) := e ∘ d ∘ other i
  let S := closedBall (0 : ℂ) 1 ∩ f ⁻¹' d.source
  let T (i : Fin k) := closedBall (0 : ℂ) 1 ∩ other i ⁻¹' d.source
  have he : ContMDiff 𝓘(ℝ,nativeCoords) 𝓘(ℝ,FiveSpace) ∞ (e : nativeCoords → FiveSpace) :=
    e.toContinuousLinearMap.contDiff.contMDiff
  have hCoord (a : ℂ → W U) (ha : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ a (closedBall 0 1)) :
      ContDiffOn ℝ ∞ (e ∘ d ∘ a) (closedBall 0 1 ∩ a ⁻¹' d.source) :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn
      (d.contMDiffOn.comp (ha.mono inter_subset_left) (fun _ h => h.2)))
  have hfO : ContDiffOn ℝ ∞ c O :=
    (hCoord f hf).mono (fun _ hz => ⟨ball_subset_closedBall (hDisk hz),hChart hz⟩)
  let u (q : TripleParameter × ℂ) : nativeCoords :=
    e.symm (chartPerturb (fun _ => 0) χ q.1 q.2)
  have hu : ContDiff ℝ ∞ u := by
    unfold u chartPerturb
    simp only [zero_add]
    apply e.symm.toContinuousLinearMap.contDiff.comp
      (show ContDiff ℝ ∞ (fun q : TripleParameter × ℂ =>
        χ q.2 • q.1.1 + (χ q.2 * q.2.re) • q.1.2.1 + (χ q.2 * q.2.im) • q.1.2.2) from ?_)
    exact (((hχ.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).add
      (((hχ.comp contDiff_snd).mul (Complex.reCLM.contDiff.comp contDiff_snd)).smul
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))).add
      (((hχ.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_snd)).smul
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have hu0 (z : ℂ) : u (0,z) = 0 := by simp [u,chartPerturb]
  have huf (p : TripleParameter) (z : ℂ) (hz : z ∉ K') : u (p,z) = 0 := by
    have hχ0 : χ z = 0 := notMem_support.mp (fun h => hz (subset_closure h))
    simp [u,chartPerturb_of_zero hχ0]
  let Q' := Q ∩ ((K'ᶜ ×ˢ (univ : Set (W U))) ∪ ((univ : Set ℂ) ×ˢ d.source))
  have hQ' : IsOpen Q' := hQ.inter ((hχC.isClosed.isOpen_compl.prod isOpen_univ).union
    (isOpen_univ.prod d.open_source))
  have hQ'f (z : ℂ) (hz : z ∈ ball 0 1) : (z,f z) ∈ Q' := by
    refine ⟨hQf z hz,?_⟩
    by_cases h : z ∈ K'
    · exact Or.inr ⟨mem_univ _,hChart (hχO h)⟩
    · exact Or.inl ⟨h,mem_univ _⟩
  obtain ⟨ε,F,hε,hFC,hFS,hF0,hFix,hRead,hFQ⟩ :=
    small_supported_chart_family d f hf hχC hO hχO hDisk hChart Q' hQ' hQ'f u hu hu0 huf
  obtain ⟨p,hp,hRank,hSelf,hCross⟩ := small_chart_perturbation_of_closed_reads hO hfO
    ((hCoord f hf).differentiableOn (by simp)) cOther T
    (fun i => (hCoord (other i) (hOther i)).differentiableOn (by simp)) hχ hε
  let g (z : ℂ) := F (p,z)
  have hp' : p ∈ ball (0 : TripleParameter) ε := mem_ball_zero_iff.mpr hp
  have hg := smooth_slice_on_disk hFS hf hχC.isClosed (hχO.trans hDisk) hp' (hFix p)
  have hStill (z : ℂ) (hz : χ z = 0) : g z = f z := by
    by_cases h : z ∈ O
    · have he : u (p,z) = 0 := by simp [u,chartPerturb_of_zero hz]
      exact ((hRead p hp' z h).1.trans (by rw [he,add_zero]; exact d.left_inv (hChart h)))
    · exact hFix p z (fun hK => h (hχO hK))
  have hActive (z : ℂ) (h : χ z ≠ 0) : z ∈ K' := subset_closure h
  have hNew (z : ℂ) (hz : z ∈ O) : g z ∈ d.source := by
    by_cases h : χ z = 0
    · rw [hStill z h]; exact hChart hz
    · rcases (hFQ p hp' z (hDisk hz)).2 with hK | hD
      · exact (hK.1 (hActive z h)).elim
      · exact hD.2
  have hCoordG (z : ℂ) : e (d (g z)) = chartPerturb c χ p z := by
    by_cases h : z ∈ O
    · rw [show d (g z) = d (f z) + u (p,z) from (hRead p hp' z h).2,map_add]
      rw [chartPerturb_as_add]
      dsimp [u,c]
      rw [e.apply_symm_apply]
    · have he : χ z = 0 := notMem_support.mp (fun hχz => h (hχO (subset_closure hχz)))
      exact (congrArg (fun w => e (d w)) (hStill z he)).trans (chartPerturb_of_zero (f := c) (p := p) he).symm
  let H := diskMotion_of_parameter_segment (K := K') hp hFC hF0 hFix hFQ
  refine ⟨g,hg,⟨⟨H.move,H.start,H.finish,fun t z hz => H.fixed t z (fun h => hz (hχO h)),
    fun t z hz => (H.graph t z hz).1⟩⟩,?_,?_,?_⟩
  · intro x hx h
    by_cases hxO : x ∈ O
    · have hD : Injective (fderiv ℝ (chartPerturb c χ p) x) := by
        by_cases hz : χ x = 0
        · have hh : DiskRank f x := h.resolve_left (fun hxK => zero_ne_one (hz.symm.trans (hχ₁ x hxK)))
          have hdt := ((hfO x hxO).contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)
          rw [chartPerturb_derivative_at_zero_cutoff hdt hχ (fun z => (hχI z).1) hz]
          exact (rank_of_full_read_in_chart d e hf (hDisk hxO) (hChart hxO)).mpr hh
        · exact hRank x hxO hz
      apply (rank_of_full_read_in_chart d e hg (hDisk hxO) (hNew x hxO)).mp
      rw [show (e ∘ d ∘ g) = chartPerturb c χ p from funext hCoordG]
      exact hD
    · have hh := h.resolve_left (fun xK => hxO (hKO xK))
      have hEq : g =ᶠ[𝓝 x] f := by
        filter_upwards [hχC.isClosed.isOpen_compl.mem_nhds (show x ∈ K'ᶜ from fun hz => hxO (hχO hz))]
          with z hz
        exact hFix p z hz
      change Injective (mfderivWithin 𝓘(ℝ,ℂ) nativeModel g (closedBall 0 1) x)
      rw [Filter.EventuallyEq.mfderivWithin_eq_of_mem (hEq.filter_mono nhdsWithin_le_nhds) hx]
      exact (tangentSpaceCast nativeModel (f x) (g x)).injective.comp hh
  · intro x hx y hy hxy hGood hEq
    by_cases hA : χ x ≠ 0 ∨ χ y ≠ 0
    · have hBoth (x y : ℂ) (hEq : g x = g y) (hX : χ x ≠ 0 ∨ χ y ≠ 0) :
          f x ∈ d.source ∧ f y ∈ d.source := by
        have hOth (x y : ℂ) (hEq : g x = g y) (ha : χ x ≠ 0) :
            f x ∈ d.source ∧ f y ∈ d.source := by
          have hxO := hχO (hActive x ha)
          refine ⟨hChart hxO,?_⟩
          by_cases hχy : χ y = 0
          · exact (hStill y hχy ▸ hEq) ▸ hNew x hxO
          · exact hChart (hχO (hActive y hχy))
        exact hX.elim (hOth x y hEq) (fun hh => (hOth y x hEq.symm hh).symm)
      have hD := hBoth x y hEq hA
      apply hSelf x ⟨hx,hD.1⟩ y ⟨hy,hD.2⟩ hxy hA
      exact (hCoordG x).symm.trans ((congrArg (fun z => e (d z)) hEq).trans (hCoordG y))
    · push Not at hA
      have h := (hStill x hA.1).symm.trans (hEq.trans (hStill y hA.2))
      rcases hGood with hBad | hKx | hKy
      · exact hBad h
      · exact zero_ne_one (hA.1.symm.trans (hχ₁ x hKx))
      · exact zero_ne_one (hA.2.symm.trans (hχ₁ y hKy))
  · intro i x hx y hy hGood hEq
    by_cases hA : χ x = 0
    · rcases hGood with hh | hh
      · exact hh ((hStill x hA).symm.trans hEq)
      · exact zero_ne_one (hA.symm.trans (hχ₁ x hh))
    · have hxO := hχO (hActive x hA)
      have hyD : other i y ∈ d.source := hEq ▸ hNew x hxO
      apply hCross i x ⟨hx,hChart hxO⟩ y ⟨hy,hyD⟩ hA
      exact (hCoordG x).symm.trans (congrArg (fun z => e (d z)) hEq)

end Poincare4D.H1.Handle.DGP
