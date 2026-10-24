import StageAnnularNormalMarks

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

/-- Same isotopy and ALL controls, now stated for literal windows in the
previously supplied ORIGINAL open normal products. This consumes Stage clearing;
it does not assume a successful coordinate change or new tube. -/
theorem originalProductWindowClearing_of_stage (h : stageAnnularClearingTarget) :
  ∀ (T : LevelTree) (N : ℕ) (v : Vertex T N),
    let n := T.kinkCount N v
    let sign := T.sign N v
    let e := stageBlock T N N (le_refl N) v
    ∀ (κ : Type) [Finite κ] (k : κ → Fin n) (r s : κ → I),
    (∀ l, 0 < (r l : ℝ) ∧ r l < s l ∧ (s l : ℝ) < 1) →
    ∀ (ι : Type) [Finite ι] (c : ι → ChartIndex n)
      (D : ι → Set ℝ) (f : ι → ℝ → Ambient)
      (U : Set (FiniteKinkPlumbing.Space sign)),
      (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, f j '' D j ⊆ sourceSet (c j)) → IsOpen U →
      ((⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∩
        (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ⊆ U) →
      Disjoint (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))
        (nativeEnds sign k r s) →
      ∃ (H : ℝ → Stage T N ≃ₜ Stage T N) (K : Set (Stage T N)) (δ : κ → ℝ),
        (∀ l, 0 < δ l ∧ δ l < ExplicitFiniteGeneratorTubes.radius sign (k l)) ∧
        Continuous (fun p : ℝ × Stage T N => H p.1 p.2) ∧
        Continuous (fun p : ℝ × Stage T N => (H p.1).symm p.2) ∧
        H 0 = Homeomorph.refl (Stage T N) ∧
        (∀ t, 1 ≤ t → H t = H 1) ∧ IsCompact K ∧ K ⊆ e '' U ∧
        Disjoint K (e '' normalFeet sign k r s δ) ∧
        (∀ t x, x ∉ K → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t, closure {x | H t x ≠ x} ⊆ K) ∧
        (∀ t x, x ∈ retainedStageBoundary T N → H t x = x ∧ (H t).symm x = x) ∧
        (∀ (d : ℕ) (hd : d ≤ N) (w : Vertex T d),
          (⟨d,w⟩ : InfiniteCorrected.Index T) ≠ ⟨N,v⟩ →
          ∀ t (q : FiniteKinkPlumbing.Space (T.sign d w)),
            H t (stageBlock T N d hd w q) = stageBlock T N d hd w q ∧
            (H t).symm (stageBlock T N d hd w q) = stageBlock T N d hd w q) ∧
        (∀ t x, x ∈ e '' normalFeet sign k r s δ → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t l, IsClosedEmbedding (fun p => H t (e (fullBand sign (k l) (r l) (s l) p)))) ∧
        (∀ t l l', k l ≠ k l' → Disjoint
          (range fun p => H t (e (fullBand sign (k l) (r l) (s l) p)))
          (range fun p => H t (e (fullBand sign (k l') (r l') (s l') p)))) ∧
        Disjoint (H 1 '' originalProductWindows T N v k r s δ)
          (e '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))))
 := by
  intro T N v
  dsimp only
  intro κ _ k r s hrs ι _ c D f U hD hf hfs hU hAU hAE
  obtain ⟨H,K,δ,hδ,hc,hi,hzero,htail,hK,hKU,hKE,hfix,hclosure,hbd,hother,hfeet,hfull,hdisj,hclear⟩ :=
    h T N v κ k r s hrs ι c D f U hD hf hfs hU hAU hAE
  refine ⟨H,K,δ,hδ,hc,hi,hzero,htail,hK,hKU,hKE,hfix,hclosure,hbd,hother,hfeet,hfull,hdisj,?_⟩
  rw [normalBands_eq_originalProductWindows T N v k r s δ
    (fun l => ⟨(hrs l).1,(hrs l).2.1⟩) (fun l => (hδ l).2)] at hclear
  exact hclear

end Poincare4D.ActualStageAnnularClearing
