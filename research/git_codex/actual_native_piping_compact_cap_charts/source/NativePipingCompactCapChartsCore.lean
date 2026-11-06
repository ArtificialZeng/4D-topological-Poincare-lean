import NativePipingCompactCapChartsTarget
import NativePipingCompactCapChartsLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingCompactCapCharts
open ManifoldRelativeImmersion (JFour)
open CleanArcRealization
open CoreReembedding
open CoreReembedding.ActualArcCassonTransport
open CoreReembedding.ActualArcWholeMove
open ManifoldArcRealization

/-- Compactness of the original closed cap supplies closedness only on that cap;
no global properness of the ambiently defined map is required. -/
theorem nativePipingCompactCapChartsTarget_holds : nativePipingCompactCapChartsTarget := by
  intro X _ _ _ _ R g hg a₀ b₀ ha₀ hb₀ haBall hbBall hab₀ D haxis
    g₀ g₁ hca hcb hstart hexit hcenter₀ hcenter₁ hinterior
  obtain ⟨ρ,hρ,r,hr,h4r,hr₁,hρa,hDs,hDe,htrace⟩ :=
    exists_manifold_matched_radius_in_open D haxis g₀ g₁ hstart hexit
      (a₀.target ∩ b₀.target) (a₀.open_target.inter b₀.open_target) ⟨ha₀,hb₀⟩
  let A := sourcePatch a₀ ρ
  let B := sourcePatch b₀ ρ
  have hna (x : ℂ) (hx : x ∈ A.source) : ‖A x‖ ≤ ρ := by
    have hn : ‖a₀ x‖ < ρ := by simpa [Metric.mem_ball] using hx.2
    exact hn.le
  have hnb (x : ℂ) (hx : x ∈ B.source) : ‖B x‖ ≤ ρ := by
    have hn : ‖b₀ x‖ < ρ := by simpa [Metric.mem_ball] using hx.2
    exact hn.le
  have hA0 : a₀.symm 0 ∈ A.source := by
    refine ⟨a₀.map_target ha₀, ?_⟩
    change a₀ (a₀.symm 0) ∈ ball 0 ρ
    exact (a₀.right_inv ha₀).symm ▸ (by simpa using hρ : (0 : ℂ) ∈ ball 0 ρ)
  have hB0 : b₀.symm 0 ∈ B.source := by
    refine ⟨b₀.map_target hb₀, ?_⟩
    change b₀ (b₀.symm 0) ∈ ball 0 ρ
    exact (b₀.right_inv hb₀).symm ▸ (by simpa using hρ : (0 : ℂ) ∈ ball 0 ρ)
  let K := closedBall (0 : ℂ) R
  let gK : K → X := fun x => g x.val
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  have hgK : Continuous gK := hg.continuous.comp continuous_subtype_val
  let C : Set X := (fun t : ℝ => D (axis t)) '' Icc (0 : ℝ) 1
  have hpre : gK ⁻¹' C ⊆ Subtype.val ⁻¹' (A.source ∪ B.source) := by
    rintro x ⟨t, ht, he⟩
    by_cases ht₀ : t = 0
    · subst t
      exact Or.inl (hcenter₀ x.val x.property he.symm ▸ hA0)
    · by_cases ht₁ : t = 1
      · subst t
        exact Or.inr (hcenter₁ x.val x.property he.symm ▸ hB0)
      · exact False.elim ((hinterior t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀), lt_of_le_of_ne ht.2 ht₁⟩)
          ⟨x.val, x.property, he.symm⟩)
  obtain ⟨W, hW, hCW, hfW⟩ := StraightArcWholeMove.exists_clean_neighborhood
    gK hgK.isClosedMap ((A.open_source.union B.open_source).preimage continuous_subtype_val) hpre
  let E := manifoldAmbientWindow D W hW
  have haxisE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : axis t ∈ E.source :=
    ⟨haxis t ht, hCW ⟨t, ht, rfl⟩⟩
  let a := sourceWindow A (startAxis ⁻¹' E.source) (E.open_source.preimage continuous_startAxis)
  let b := sourceWindow B (exitAxis ⁻¹' E.source) (E.open_source.preimage continuous_exitAxis)
  have hame (x : ℂ) (hx : x ∈ A.source) : g x = D (startAxis (A x)) :=
    (hca x hx.1).trans (hDs (A x) (hna x hx)).2.symm
  have hbme (x : ℂ) (hx : x ∈ B.source) : g x = D (exitAxis (B x)) :=
    (hcb x hx.1).trans (hDe (B x) (hnb x hx)).2.symm
  have hclean : closedBall (0 : ℂ) R ∩ g ⁻¹' E.target ⊆ a.source ∪ b.source := by
    intro x hx
    have hxW : gK ⟨x,hx.1⟩ ∈ W := hx.2.2
    rcases hfW hxW with hxa | hxb
    · left
      refine ⟨hxa, (hDs (A x) (hna x hxa)).1, ?_⟩
      change D (startAxis (A x)) ∈ W
      exact (hame x hxa) ▸ hx.2.2
    · right
      refine ⟨hxb, (hDe (B x) (hnb x hxb)).1, ?_⟩
      change D (exitAxis (B x)) ∈ W
      exact (hbme x hxb) ▸ hx.2.2
  refine ⟨a, b, E, (fun q hq => hq.1), (fun q hq => hq.1),
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haxisE, hclean, ?_, ?_⟩
  · refine ⟨⟨ha₀, by simpa using hρ⟩, ?_⟩
    simpa [Set.mem_preimage, startAxis, axis] using haxisE 0 (by norm_num)
  · refine ⟨⟨hb₀, by simpa using hρ⟩, ?_⟩
    simpa [Set.mem_preimage, exitAxis, axis] using haxisE 1 (by norm_num)
  · exact fun x hx => hx.1.1
  · exact fun x hx => hx.1.1
  · exact fun x hx => haBall hx.1.1
  · exact fun x hx => hbBall hx.1.1
  · exact hab₀.mono (fun x hx => hx.1.1) (fun x hx => hx.1.1)
  · intro x hx
    exact ⟨hx.2, hame x hx.1⟩
  · intro x hx
    exact ⟨hx.2, hbme x hx.1⟩

end Poincare4D.ActualNativePipingCompactCapCharts
#print axioms Poincare4D.ActualNativePipingCompactCapCharts.nativePipingCompactCapChartsTarget_holds
