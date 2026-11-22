import H2KMarkModels
import H2KMarkSubmersion
import H2KMarkSlitRegular

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev HasMarkChart {S : Set (W U)} (x : S) : Prop :=
  ∃ C, Nonempty (ShellLocalChart C x)

theorem mark_free_off_physical (O : AnchoredOutput seed) (i : ℕ) {x : W U}
    (hx : x ∈ freeBand O i) : x ∉ cylinderBoundary U := by
  intro hb
  change level U x ∈ Ioo (3*squeezeScale O i/8) (1-3*squeezeScale O i/8) at hx
  have h₁ : 0 < level U x := by linarith [hx.1,squeezeScale_pos O i]
  have h₂ : 0 < 1-level U x := by linarith [hx.2,squeezeScale_pos O i]
  exact (mul_pos h₁ h₂).ne' ((physicalDepth_zero_iff x).2 hb)

private theorem planar_chart_of_submersion {S : Set (W U)} (x : S)
    (hb : x.val ∉ cylinderBoundary U) (d : W U → MarkPlane)
    (hd : ContMDiff nativeModel 𝓘(ℝ,MarkPlane) ∞ d)
    (hr : Surjective (mfderiv nativeModel 𝓘(ℝ,MarkPlane) d x.val))
    {T : Set MarkPlane} (hs : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ d y ∈ T)
    (hT : Nonempty (MarkPlanarFace T (d x.val)) ∨ Nonempty (MarkPlanarPair T (d x.val))) :
    HasMarkChart x := by
  rcases hT with h | h
  · obtain ⟨D⟩ := h
    refine ⟨∅,mark_indoor_scalar_chart x hb (D.depth ∘ d) ?_ ?_ ?_⟩
    · exact (hd.continuous.continuousAt.eventually D.smooth).mono
        (fun y h => h.contMDiffAt.comp y (hd y))
    · change Surjective (mvfderiv nativeModel (D.depth ∘ d) x.val)
      have hD := (D.smooth.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt
      rw [mvfderiv_comp x.val hD ((hd x.val).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
      exact D.rank.comp hr
    · exact (hs.and (hd.continuous.continuousAt.eventually D.read)).mono (fun _ h => h.1.trans h.2)
  · obtain ⟨D⟩ := h
    refine ⟨{y | (D.depth (d y)).1 = 0 ∧ (D.depth (d y)).2 = 0},
      mark_indoor_pair_chart x hb (D.depth ∘ d) ?_ ?_ ?_ Iff.rfl⟩
    · exact (hd.continuous.continuousAt.eventually D.smooth).mono
        (fun y h => h.contMDiffAt.comp y (hd y))
    · change Surjective (mvfderiv nativeModel (D.depth ∘ d) x.val)
      have hD := (D.smooth.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt
      rw [mvfderiv_comp x.val hD ((hd x.val).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
      exact D.rank.comp hr
    · exact (hs.and (hd.continuous.continuousAt.eventually D.read)).mono (fun _ h => h.1.trans h.2)

private theorem y_model_regular {r : ℝ} (hr : 0 < r) (s : Bool) (j : CutRole)
    {p : MarkPlane} (hp : p ∈ markYModel hr s j) :
    Nonempty (MarkPlanarFace (markYModel hr s j) p) ∨
      Nonempty (MarkPlanarPair (markYModel hr s j) p) := by
  cases j <;> cases s
  · exact Or.inr (markBevel_regular hr true hp)
  · exact Or.inl ⟨markChamfer_regular hr true p⟩
  · exact Or.inr (markBevel_regular hr false hp)
  · exact Or.inl (markSlit_regular hr false hp)
  · exact hp.elim
  · exact hp.elim

private theorem q_model_regular {r : ℝ} (hr : 0 < r) (s : Bool) (j : CutRole)
    {p : MarkPlane} (hp : p ∈ markQModel hr s j) :
    Nonempty (MarkPlanarFace (markQModel hr s j) p) ∨
      Nonempty (MarkPlanarPair (markQModel hr s j) p) := by
  cases j <;> cases s
  · exact hp.elim
  · exact hp.elim
  · exact Or.inr (markBevel_regular hr true hp)
  · exact Or.inl (markSlit_regular hr true hp)
  · exact Or.inr (markBevel_regular hr false hp)
  · exact Or.inl ⟨markChamfer_regular hr false p⟩

theorem joint_ridge_charts (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (i : ℕ) (j : Bool × CutRole) (hn : 0 < cutIndex O i j.2) :
    let J := chosenBox O i j hn
    (∀ x : ((jointLayout O B X).Yplus i).carrier, x.val ∈ J.localBox.region → HasMarkChart x) ∧
    (∀ x : ((jointLayout O B X).Qplus i).carrier, x.val ∈ J.localBox.region → HasMarkChart x) := by
  dsimp only
  let J := chosenBox O i j hn
  let d := fun x : W U => (J.depths.cut x,ridgeDepth O i j.1 x)
  have hd : ContMDiff nativeModel 𝓘(ℝ,MarkPlane) ∞ d := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact J.depths.smooth.prodMk (ridgeDepth_smooth O i j.1)
  have hB {x : W U} (hx : x ∈ J.localBox.region) : x ∉ cylinderBoundary U :=
    mark_free_off_physical O i
      (germRegion_clear O i j ((chosenClearance_spec O i j).2.2 (J.source_within hx))).1
  have hR {x : W U} (hx : x ∈ J.localBox.region) :
      Surjective (mfderiv nativeModel 𝓘(ℝ,MarkPlane) d x) := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact joint_ridge_rank O i j hn x hx
  constructor
  · intro x hx
    have h := (joint_ridge_models O B X i j hn x.val hx).1.1 x.property
    apply planar_chart_of_submersion x (hB hx) d hd (hR hx) _ (y_model_regular _ _ _ h)
    filter_upwards [J.localBox.region_open.mem_nhds hx] with y hy
    exact (joint_ridge_models O B X i j hn y hy).1
  · intro x hx
    have h := (joint_ridge_models O B X i j hn x.val hx).2.1 x.property
    apply planar_chart_of_submersion x (hB hx) d hd (hR hx) _ (q_model_regular _ _ _ h)
    filter_upwards [J.localBox.region_open.mem_nhds hx] with y hy
    exact (joint_ridge_models O B X i j hn y hy).2

/-- Both actual index-zero bevel vertices have smooth quadrant charts. -/
theorem joint_zero_q_bevel_charts (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    let j : Bool × CutRole := (false,.middle)
    let J := chosenBox O 0 j (joint_zero_middle_positive O)
    ∀ p ∈ ({(0,J.radius),(J.radius,0)} : Set MarkPlane),
      ∃ x : ((jointLayout O B X).Qplus 0).carrier,
        (J.depths.cut x.val,ridgeDepth O 0 j.1 x.val) = p ∧ HasMarkChart x := by
  dsimp only
  intro p hp
  obtain ⟨x,hx,hQ,hp'⟩ := joint_zero_q_bevel_vertices O B X p hp
  exact ⟨⟨x,hQ⟩,hp',(joint_ridge_charts O B X 0 (false,.middle) (joint_zero_middle_positive O)).2
    ⟨x,hQ⟩ hx⟩

end Poincare4D.H2K
