import DGPNativeStability

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem family_preserves_rank_on_compact {V : Set A} (hV : IsOpen V) {p : A} (hp : p ∈ V)
    {F : A × ℂ → W U}
    (hF : ContMDiffOn 𝓘(ℝ,A × ℂ) nativeModel ∞ F (V ×ˢ ball 0 1))
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ ball 0 1)
    (hI : ∀ z ∈ K, F (p,z) ∈ interiorStratum U)
    (hRank : ∀ z ∈ K, Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (fun w => F (p,w)) z)) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ K, Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (fun w => F (q,w)) z) := by
  apply hK.eventually_forall_of_forall_eventually
    (P := fun q z => Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (fun w => F (q,w)) z))
  intro z hz
  obtain ⟨S,r,hS,hSp,hr,_,hGood⟩ :=
    native_family_local_stability (hV.prod isOpen_ball) hF ⟨hp,hKD hz⟩ (hI z hz) (hRank z hz)
  filter_upwards [(hS.prod isOpen_ball).mem_nhds (show (p,z) ∈ S ×ˢ ball z r from
    ⟨hSp,mem_ball_self hr⟩)] with q hq
  exact (hGood q.1 hq.1).2 q.2 hq.2

private theorem cont_slice_prod {V : Set A} {F : A × ℂ → W U}
    (hF : ContinuousOn F (V ×ˢ closedBall 0 1)) :
    ContinuousOn (fun q : A × DiskDomain ℂ => F (q.1,q.2.val)) (V ×ˢ univ) :=
  hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    (fun q hq => ⟨hq.1,q.2.property⟩)

/-- Compact-support jointly smooth updates retain a one-sided embedded disk.
The derivative comparison takes place in the physical interior. At cap
contacts the family is literally fixed on a source neighborhood. -/
theorem embedded_disk_stable_under_smooth_family {V : Set A} (hV : IsOpen V) {p : A} (hp : p ∈ V)
    {F : A × ℂ → W U}
    (hF : ContMDiffOn 𝓘(ℝ,A × ℂ) nativeModel ∞ F (V ×ˢ ball 0 1))
    (hC : ContinuousOn F (V ×ˢ closedBall 0 1))
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ ball 0 1)
    (hI : ∀ z ∈ K, F (p,z) ∈ interiorStratum U)
    (hFix : ∀ q ∈ V, ∀ z ∉ K, F (q,z) = F (p,z))
    (hInj : InjOn (fun z => F (p,z)) (closedBall 0 1))
    (hRank : ∀ z ∈ closedBall (0 : ℂ) 1, Injective
      (mfderivWithin 𝓘(ℝ,ℂ) nativeModel (fun w => F (p,w)) (closedBall 0 1) z)) :
    ∀ᶠ q in 𝓝 p, q ∈ V ∧ InjOn (fun z => F (q,z)) (closedBall 0 1) ∧
      ∀ z ∈ closedBall 0 1, Injective
        (mfderivWithin 𝓘(ℝ,ℂ) nativeModel (fun w => F (q,w)) (closedBall 0 1) z) := by
  let D := DiskDomain ℂ
  have hBallN (z : ℂ) (hz : z ∈ ball 0 1) : (closedBall (0 : ℂ) 1) ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hR (z : ℂ) (hz : z ∈ K) :
      Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (fun w => F (p,w)) z) := by
    have h := hRank z (ball_subset_closedBall (hKD hz))
    rwa [mfderivWithin_of_mem_nhds (hBallN z (hKD hz))] at h
  let Ψ₁ (q : A × (D × D)) := F (q.1,q.2.1.val)
  let Ψ₂ (q : A × (D × D)) := F (q.1,q.2.2.val)
  have hOpen : IsOpen (V ×ˢ (univ : Set (D × D))) := hV.prod isOpen_univ
  have hC₁ : ContinuousOn Ψ₁ (V ×ˢ (univ : Set (D × D))) :=
    (cont_slice_prod hC).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun _ h => ⟨h.1,mem_univ _⟩)
  have hC₂ : ContinuousOn Ψ₂ (V ×ˢ (univ : Set (D × D))) :=
    (cont_slice_prod hC).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun _ h => ⟨h.1,mem_univ _⟩)
  have hNear (z : D × D) :
      ∀ᶠ q : A × (D × D) in 𝓝 (p,z), Ψ₁ q = Ψ₂ q → q.2.1 = q.2.2 := by
    by_cases he : z.1 = z.2
    · have he' : z.1.val = z.2.val := congrArg Subtype.val he
      by_cases hKz : z.1.val ∈ K
      · obtain ⟨S,r,hS,hSp,hr,_,hLoc⟩ :=
          native_family_local_stability (hV.prod isOpen_ball) hF ⟨hp,hKD hKz⟩
            (hI _ hKz) (hR _ hKz)
        let O : Set D := Subtype.val ⁻¹' ball z.1.val r
        have hO : IsOpen O := isOpen_ball.preimage continuous_subtype_val
        have hOz₁ : z.1 ∈ O := mem_ball_self hr
        have hOz₂ : z.2 ∈ O := he ▸ hOz₁
        filter_upwards [(hS.prod (hO.prod hO)).mem_nhds (show (p,z) ∈ S ×ˢ (O ×ˢ O) from
          ⟨hSp,hOz₁,hOz₂⟩)] with q hq heq
        exact Subtype.ext ((hLoc q.1 hq.1).1 hq.2.1 hq.2.2 heq)
      · have hKz' : z.2.val ∉ K := by rwa [← he']
        let O : Set D := Subtype.val ⁻¹' Kᶜ
        have hO : IsOpen O := hK.isClosed.isOpen_compl.preimage continuous_subtype_val
        filter_upwards [(hV.prod (hO.prod hO)).mem_nhds (show (p,z) ∈ V ×ˢ (O ×ˢ O) from
          ⟨hp,hKz,hKz'⟩)] with q hq heq
        apply Subtype.ext
        exact hInj q.2.1.property q.2.2.property
          ((hFix q.1 hq.1 q.2.1.val hq.2.1).symm.trans
            (heq.trans (hFix q.1 hq.1 q.2.2.val hq.2.2)))
    · have hn : Ψ₁ (p,z) ≠ Ψ₂ (p,z) :=
        fun h => he (Subtype.ext (hInj z.1.property z.2.property h))
      let W := (V ×ˢ (univ : Set (D × D))) ∩ (fun q => (Ψ₁ q, Ψ₂ q)) ⁻¹' (diagonal (W U))ᶜ
      have hW : IsOpen W :=
        (hC₁.prodMk hC₂).isOpen_inter_preimage hOpen isClosed_diagonal.isOpen_compl
      filter_upwards [hW.mem_nhds (show (p,z) ∈ W from ⟨⟨hp,mem_univ _⟩,hn⟩)] with q hq hq'
      exact False.elim (hq.2 hq')
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hAll : ∀ᶠ q in 𝓝 p, ∀ z : D × D, F (q,z.1.val) = F (q,z.2.val) → z.1 = z.2 := by
    have h := (isCompact_univ : IsCompact (univ : Set (D × D))).eventually_forall_of_forall_eventually
      (P := fun q z => F (q,z.1.val) = F (q,z.2.val) → z.1 = z.2) (fun z _ => hNear z)
    exact h.mono (fun q h z => h z (mem_univ z))
  filter_upwards [hV.mem_nhds hp,hAll,family_preserves_rank_on_compact hV hp hF hK hKD hI hR]
    with q hq hQ hRankQ
  refine ⟨hq,fun a ha b hb he => congrArg Subtype.val (hQ (⟨a,ha⟩,⟨b,hb⟩) he),?_⟩
  intro z hz
  by_cases hk : z ∈ K
  · rw [mfderivWithin_of_mem_nhds (hBallN z (hKD hk))]
    exact hRankQ z hk
  · have he : (fun w => F (q,w)) =ᶠ[𝓝 z] (fun w => F (p,w)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hk] with w hw
      exact hFix q hq w hw
    have hEq := Filter.EventuallyEq.mfderivWithin_eq_of_mem (I := 𝓘(ℝ,ℂ)) (I' := nativeModel)
      (he.filter_mono nhdsWithin_le_nhds) hz
    rw [hEq]
    exact (tangentSpaceCast nativeModel (F (p,z)) (F (q,z))).injective.comp (hRank z hz)

end Poincare4D.H1.Handle.DGP
