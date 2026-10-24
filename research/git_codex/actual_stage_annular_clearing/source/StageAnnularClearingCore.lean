import StageAnnularClearingRaw

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageAnnularClearing
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient Plane)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)
open ActualRelativeNativeAnnularAvoidance (nativeEnds)
open ActualRelativeAnnularFullFeet (normalFeet normalBands)
open ActualNativeAnnularFullDiskNext (fullBand)

/-- An explicit intermediate lift interface. The final Main must supply the actual
Stage extension producer. The local G, compact support and positive radii are
constructed internally here using the previously proved native theorem. -/
theorem stageAnnularClearing_of_original_extension
    (hLift : ∀ (T : LevelTree) (N : ℕ) (v : Vertex T N)
      (G : ℝ → FiniteKinkPlumbing.Space (T.sign N v) ≃ₜ FiniteKinkPlumbing.Space (T.sign N v))
      (K : Set (FiniteKinkPlumbing.Space (T.sign N v))),
      Continuous (fun p : ℝ × FiniteKinkPlumbing.Space (T.sign N v) => G p.1 p.2) →
      Continuous (fun p : ℝ × FiniteKinkPlumbing.Space (T.sign N v) => (G p.1).symm p.2) →
      G 0 = Homeomorph.refl _ → (∀ t, 1 ≤ t → G t = G 1) →
      (∀ t x, x ∈ FiniteKinkBoundary.boundarySet (T.sign N v) → G t x = x) →
      IsCompact K → (∀ t x, x ∉ K → G t x = x ∧ (G t).symm x = x) →
      ∃ H : ℝ → Stage T N ≃ₜ Stage T N,
        Continuous (fun p : ℝ × Stage T N => H p.1 p.2) ∧
        Continuous (fun p : ℝ × Stage T N => (H p.1).symm p.2) ∧
        H 0 = Homeomorph.refl _ ∧ (∀ t, 1 ≤ t → H t = H 1) ∧
        (∀ t p, H t (stageBlock T N N le_rfl v p) = stageBlock T N N le_rfl v (G t p)) ∧
        (∀ (d : ℕ) (hd : d ≤ N) (w : Vertex T d),
          (⟨d,w⟩ : InfiniteCorrected.Index T) ≠ ⟨N,v⟩ →
          ∀ t (q : FiniteKinkPlumbing.Space (T.sign d w)),
          H t (stageBlock T N d hd w q) = stageBlock T N d hd w q ∧
          (H t).symm (stageBlock T N d hd w q) = stageBlock T N d hd w q) ∧
        (∀ t x, x ∉ stageBlock T N N le_rfl v '' K → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t, closure {x | H t x ≠ x} ⊆ stageBlock T N N le_rfl v '' K) ∧
        (∀ t x, x ∈ retainedStageBoundary T N → H t x = x ∧ (H t).symm x = x)) :
    stageAnnularClearingTarget := by
  intro T N v
  dsimp only
  intro κ _ k r s hrs ι _ c D f U hD hf hfs hU hAU hAE
  let sign := T.sign N v
  let e := stageBlock T N N (le_refl N) v
  have he := isClosedEmbedding_stageBlock T N N (le_refl N) v
  obtain ⟨G,K,δ,hδ,hc,hi,hzero,htail,hK,hKU,hKE,hfix,hclosure,hbd,hfeet,hfull,hdisj,hclear⟩ :=
    ActualRelativeAnnularFullFeet.relativeAnnularFullFeetTarget_holds
      (T.kinkCount N v) sign κ k r s hrs ι c D f U hD hf hfs hU hAU hAE
  obtain ⟨H,hHc,hHi,hHz,hHt,hmark,hother,hHfix,hHclosure,hHbd⟩ :=
    hLift T N v G K hc hi hzero htail (fun t x hx => (hbd t x hx).1) hK hfix
  have himage : Disjoint (e '' K) (e '' normalFeet sign k r s δ) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,rfl⟩ ⟨b,hb,heq⟩
    have hab := he.injective heq
    exact Set.disjoint_left.mp hKE ha (hab ▸ hb)
  refine ⟨H,e '' K,δ,hδ,hHc,hHi,hHz,hHt,hK.image e.continuous,
    image_mono hKU,himage,hHfix,hHclosure,hHbd,hother,?_,?_,?_,?_⟩
  · intro t x hx
    exact hHfix t x (fun hKx => Set.disjoint_left.mp himage hKx hx)
  · intro t l
    have hp : (fun p => H t (e (fullBand sign (k l) (r l) (s l) p))) =
        (fun p => e (G t (fullBand sign (k l) (r l) (s l) p))) := by
      funext p
      exact hmark t _
    rw [hp]
    exact he.comp (hfull t l)
  · intro t l l' hll
    apply Set.disjoint_left.mpr
    rintro x ⟨p,hp⟩ ⟨q,hq⟩
    have hpq : e (G t (fullBand sign (k l) (r l) (s l) p)) =
        e (G t (fullBand sign (k l') (r l') (s l') q)) := by
      rw [← hmark, ← hmark]
      exact hp.trans hq.symm
    exact Set.disjoint_left.mp (hdisj t l l' hll) ⟨p,rfl⟩ ⟨q,(he.injective hpq).symm⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨y,⟨a,ha,rfl⟩,rfl⟩ ⟨b,hb,heq⟩
    have hb' : e b = e (G 1 a) := heq.trans (hmark 1 a)
    have hba := he.injective hb'
    exact Set.disjoint_left.mp hclear ⟨a,ha,rfl⟩ (hba ▸ hb)

end Poincare4D.ActualStageAnnularClearing
