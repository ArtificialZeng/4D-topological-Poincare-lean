import ConvexJetTarget

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ActualConvexJetControl
variable {Z V : Type} [TopologicalSpace Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V]

theorem uniform_convex_jet_room (F G : Z → (V →L[ℝ] V)) (K : Set Z)
    (hF : Continuous F) (hG : Continuous G) (hK : IsCompact K)
    (hFG : ∀ z ∈ K, F z = G z) (hI : ∀ z ∈ K, (F z).IsInvertible) :
    ∃ U : Set Z, IsOpen U ∧ K ⊆ U ∧
      ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (convexJet (F z) (G z) t).IsInvertible := by
  let f : Z × ℝ → (V →L[ℝ] V) := fun p => convexJet (F p.1) (G p.1) p.2
  have hf : Continuous f := by
    exact ((continuous_const.sub continuous_snd).smul (hF.comp continuous_fst)).add
      (continuous_snd.smul (hG.comp continuous_fst))
  have ho : IsOpen {p : Z × ℝ | (f p).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hf
  have hk : K ×ˢ Icc (0:ℝ) 1 ⊆ {p : Z × ℝ | (f p).IsInvertible} := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    change (convexJet (F z) (G z) t).IsInvertible
    have he : convexJet (F z) (G z) t = F z := by
      rw [convexJet,←hFG z hz,←add_smul]
      simp
    rw [he]
    exact hI z hz
  obtain ⟨U,W,hU,_,hKU,hTW,hUW⟩ := generalized_tube_lemma hK isCompact_Icc ho hk
  refine ⟨U,hU,hKU,?_⟩
  intro z hz t ht
  exact hUW (show (z,t) ∈ U ×ˢ W from ⟨hz,hTW ht⟩)

theorem uniformConvexJetTarget_holds : uniformConvexJetTarget := by
  intro Z V _ _ _ _ F G K hF hG hK hFG hI
  exact uniform_convex_jet_room F G K hF hG hK hFG hI

/-- Local derivative continuity suffices: no extension of the actual native
coordinate jet outside its original open chart room is required. -/
theorem uniform_convex_jet_on_open (F G : Z → (V →L[ℝ] V)) (O : Set Z)
    (hO : IsOpen O) (z₀ : Z) (hz₀ : z₀ ∈ O)
    (hF : ContinuousOn F O) (hG : ContinuousOn G O)
    (hFG : F z₀ = G z₀) (hI : (F z₀).IsInvertible) :
    ∃ U : Set Z, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ O ∧
      ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (convexJet (F z) (G z) t).IsInvertible := by
  let zc : O := ⟨z₀,hz₀⟩
  have hFc : Continuous (fun z : O => F z) := hF.domRestrict
  have hGc : Continuous (fun z : O => G z) := hG.domRestrict
  obtain ⟨U,hU,hKU,hjets⟩ := uniform_convex_jet_room
    (fun z : O => F z) (fun z : O => G z) ({zc} : Set O) hFc hGc isCompact_singleton
    (fun z hz => by simpa only [Set.mem_singleton_iff.mp hz] using hFG)
    (fun z hz => by simpa only [Set.mem_singleton_iff.mp hz] using hI)
  refine ⟨Subtype.val '' U,hO.isOpenMap_subtype_val U hU,?_,?_,?_⟩
  · exact ⟨zc,hKU (mem_singleton zc),rfl⟩
  · rintro z ⟨q,_,rfl⟩
    exact q.property
  · rintro z ⟨q,hq,rfl⟩ t ht
    exact hjets q hq t ht

/-- The actual source-disk form needed on a whole shrinking plumbing annulus.
Every interpolation parameter has rank in ONE positive source ball. -/
theorem uniform_convex_jet_ball {E : Type} [PseudoMetricSpace E]
    (F G : E → (V →L[ℝ] V)) (O : Set E) (hO : IsOpen O)
    (z₀ : E) (hz₀ : z₀ ∈ O) (hF : ContinuousOn F O) (hG : ContinuousOn G O)
    (hFG : F z₀ = G z₀) (hI : (F z₀).IsInvertible) :
    ∃ r : ℝ, 0<r ∧ Metric.ball z₀ r ⊆ O ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Icc (0:ℝ) 1,
        (convexJet (F z) (G z) t).IsInvertible := by
  obtain ⟨U,hU,hz,hUO,hj⟩ := uniform_convex_jet_on_open F G O hO z₀ hz₀ hF hG hFG hI
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU z₀ hz
  exact ⟨r,hr,hball.trans hUO,fun z hz t ht => hj z (hball hz) t ht⟩

end Poincare4D.ActualConvexJetControl
#print axioms Poincare4D.ActualConvexJetControl.uniformConvexJetTarget_holds
