import H2PPunchNeat
import DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
import DifferentialGeometry.Topology.Homology.Relative.DeltaIso

/-! Excision and radial deformation step for `Inv4`: given `B.outerOpen ⊆ interior A` and
`E` disjoint from `B.ball`, `H_k(A \ B.openBall, E ∪ B.sphere) ≅ H_k(A, E ∪ B.ball)`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace ShellChartBall

variable (B : ShellChartBall U)

def halfBall : Set (W U) := B.toW '' Metric.closedBall B.y0 (B.radius / 2)

theorem isCompact_halfBall : IsCompact B.halfBall :=
  (isCompact_closedBall B.y0 (B.radius / 2)).image_of_continuousOn
    (B.toW_continuousOn.mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))

theorem halfBall_subset_openBall : B.halfBall ⊆ B.openBall :=
  image_mono (Metric.closedBall_subset_ball (by linarith [B.r_pos]))

/-- Radial push on the closed annulus `B.ball \ B.halfBall` onto `B.sphere`,
fixing everything outside `B.openBall`. Gives `isHomotopyEquivInclusion` for any
subset `S` between `S \ B.openBall` and `S \ B.halfBall` that contains `B.ball`. -/
theorem isHomotopyEquivInclusion_annulus {S : Set (W U)} (hB : B.ball ⊆ S) :
    isHomotopyEquivInclusion (S \ B.openBall) (S \ B.halfBall) := by
  classical
  have hsub : S \ B.openBall ⊆ S \ B.halfBall := fun x hx =>
    ⟨hx.1, fun hh => hx.2 (B.halfBall_subset_openBall hh)⟩
  let pushE5 : unitInterval × E5 → E5 := fun p =>
    let y := p.2
    let t : ℝ := p.1
    let d := ‖y - B.y0‖
    B.y0 + ((1 - t) + t * (B.radius / d)) • (y - B.y0)
  have hpush_norm : ∀ (t : unitInterval) (y : E5), B.radius / 2 < ‖y - B.y0‖ → ‖y - B.y0‖ ≤ B.radius →
      ‖pushE5 (t, y) - B.y0‖ = (1 - (t : ℝ)) * ‖y - B.y0‖ + (t : ℝ) * B.radius := fun t y hgt hle => by
    have hd : 0 < ‖y - B.y0‖ := lt_trans (half_pos B.r_pos) hgt
    have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * (B.radius / ‖y - B.y0‖) :=
      add_nonneg (sub_nonneg.2 t.property.2) (mul_nonneg t.property.1 (div_nonneg B.r_pos.le hd.le))
    dsimp only [pushE5]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc,
      div_mul_cancel₀ _ hd.ne']
  have hpush_mem : ∀ (t : unitInterval) (y : E5), B.radius / 2 < ‖y - B.y0‖ → ‖y - B.y0‖ ≤ B.radius →
      pushE5 (t, y) ∈ Metric.closedBall B.y0 B.radius ∧ pushE5 (t, y) ∉ Metric.closedBall B.y0 (B.radius / 2) := fun t y hgt hle => by
    have hn := hpush_norm t y hgt hle
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, hn]
    have ht0 : (0 : ℝ) ≤ t := t.property.1; have ht1 : (t : ℝ) ≤ 1 := t.property.2
    exact ⟨by nlinarith, by nlinarith [B.r_pos]⟩
  have hpush_one : ∀ y : E5, B.radius / 2 < ‖y - B.y0‖ → ‖y - B.y0‖ ≤ B.radius →
      pushE5 (1, y) ∈ Metric.sphere B.y0 B.radius := fun y hgt hle => by
    rw [Metric.mem_sphere, dist_eq_norm, hpush_norm 1 y hgt hle]; simp
  have hpush_zero : ∀ y : E5, pushE5 (0, y) = y := fun y => by
    dsimp only [pushE5]; simp
  have hpush_sp : ∀ (t : unitInterval) (y : E5), ‖y - B.y0‖ = B.radius → pushE5 (t, y) = y := fun t y heq => by
    dsimp only [pushE5]; rw [heq, div_self B.r_pos.ne']; simp
  have hpush_cont : ContinuousOn pushE5 (univ ×ˢ (Metric.closedBall B.y0 B.radius \ Metric.closedBall B.y0 (B.radius / 2))) := by
    have hcoeff : ContinuousOn (fun p : unitInterval × E5 => (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (B.radius / ‖p.2 - B.y0‖))
        (univ ×ˢ (Metric.closedBall B.y0 B.radius \ Metric.closedBall B.y0 (B.radius / 2))) := by
      refine (continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn).add
        ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
          (continuousOn_const.div (continuousOn_snd.sub continuousOn_const).norm fun p hp => ?_))
      have hgt : B.radius / 2 < dist p.2 B.y0 := not_le.1 hp.2.2
      rw [dist_eq_norm] at hgt; exact (lt_trans (half_pos B.r_pos) hgt).ne'
    exact continuousOn_const.add (hcoeff.smul (continuousOn_snd.sub continuousOn_const))
  let Hval : unitInterval × (S \ B.halfBall : Set (W U)) → W U := fun p =>
    if p.2.val ∈ B.openBall then B.toW (pushE5 (p.1, B.toE5 p.2.val)) else p.2.val
  have hann : ∀ x : (S \ B.halfBall : Set (W U)), x.val ∈ B.ball →
      B.radius / 2 < ‖B.toE5 x.val - B.y0‖ ∧ ‖B.toE5 x.val - B.y0‖ ≤ B.radius ∧ x.val ∈ B.chart.source := fun x hx => by
    obtain ⟨hsrc, hle⟩ := (B.mem_image_iff (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))).1 hx
    have hgt : B.radius / 2 < dist (B.toE5 x.val) B.y0 := by
      by_contra hle2; push Not at hle2
      exact x.property.2 ((B.mem_image_iff (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))).2 ⟨hsrc, hle2⟩)
    rw [Metric.mem_closedBall, dist_eq_norm] at hle; rw [dist_eq_norm] at hgt
    exact ⟨hgt, hle, hsrc⟩
  have hH_mem : ∀ p, Hval p ∈ S \ B.halfBall := fun p => by
    dsimp only [Hval]; split_ifs with ho
    · obtain ⟨hgt, hle, _⟩ := hann p.2 (B.openBall_subset_ball ho)
      obtain ⟨h1, h2⟩ := hpush_mem p.1 (B.toE5 p.2.val) hgt hle
      refine ⟨hB ⟨_, h1, rfl⟩, fun hh => h2 ?_⟩
      obtain ⟨z, hz, heq⟩ := hh
      have hzeq := B.toW_injOn (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]) hz)
        (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]) h1) heq
      rwa [← hzeq]
    · exact p.2.property
  have hH_cont : Continuous Hval := by
    let C₁ : Set (unitInterval × (S \ B.halfBall : Set (W U))) :=
      (fun p => p.2.val) ⁻¹' B.ball
    let C₂ : Set (unitInterval × (S \ B.halfBall : Set (W U))) :=
      ((fun p => p.2.val) ⁻¹' B.openBall)ᶜ
    have hC₁ : IsClosed C₁ := B.isCompact_ball.isClosed.preimage (continuous_subtype_val.comp continuous_snd)
    have hC₂ : IsClosed C₂ := (B.isOpen_openBall.preimage (continuous_subtype_val.comp continuous_snd)).isClosed_compl
    have hcov : C₁ ∪ C₂ = univ := eq_univ_of_forall fun p => by
      by_cases h : p.2.val ∈ B.openBall
      · exact Or.inl (B.openBall_subset_ball h)
      · exact Or.inr h
    have hc1 : ContinuousOn Hval C₁ := by
      have htoE5 : ContinuousOn (fun p : unitInterval × (S \ B.halfBall : Set (W U)) => (p.1, B.toE5 p.2.val)) C₁ :=
        continuousOn_fst.prodMk ((shellToE5.continuous.comp_continuousOn (continuousOn_extChartAt B.center)).comp
          (continuous_subtype_val.comp continuous_snd).continuousOn fun p hp => (hann p.2 hp).2.2)
      have hmaps : MapsTo (fun p : unitInterval × (S \ B.halfBall : Set (W U)) => (p.1, B.toE5 p.2.val))
          C₁ (univ ×ˢ (Metric.closedBall B.y0 B.radius \ Metric.closedBall B.y0 (B.radius / 2))) := fun p hp => by
        obtain ⟨hgt, hle, _⟩ := hann p.2 hp
        exact ⟨trivial, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hle,
          by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
      have hcomp : ContinuousOn (fun p : unitInterval × (S \ B.halfBall : Set (W U)) =>
          B.toW (pushE5 (p.1, B.toE5 p.2.val))) C₁ :=
        B.toW_continuousOn.comp (hpush_cont.comp htoE5 hmaps) fun p hp => by
          obtain ⟨hgt, hle, _⟩ := hann p.2 hp
          exact Metric.closedBall_subset_closedBall (by linarith [B.r_pos]) (hpush_mem p.1 _ hgt hle).1
      refine hcomp.congr fun p hp => ?_
      dsimp only [Hval]; split_ifs with ho
      · rfl
      · obtain ⟨hgt, hle, hsrc⟩ := hann p.2 hp
        have hsp : p.2.val ∈ B.sphere := B.ball_sdiff_openBall ▸ ⟨hp, ho⟩
        have hnorm : ‖B.toE5 p.2.val - B.y0‖ = B.radius := by
          have := ((B.mem_image_iff (Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 hsp).2
          simpa only [Metric.mem_sphere, dist_eq_norm] using this
        rw [hpush_sp p.1 _ hnorm, B.toW_toE5 hsrc]
    have hc2 : ContinuousOn Hval C₂ :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => by
        dsimp only [Hval]; split_ifs with h; · exact absurd h hp; · rfl
    have hu := hc1.union_of_isClosed hc2 hC₁ hC₂
    rw [hcov] at hu; exact continuousOn_univ.1 hu
  have hret_mem : ∀ x : (S \ B.halfBall : Set (W U)), Hval (1, x) ∈ S \ B.openBall := fun x => by
    dsimp only [Hval]; split_ifs with ho
    · obtain ⟨hgt, hle, _⟩ := hann x (B.openBall_subset_ball ho)
      have hsp : B.toW (pushE5 (1, B.toE5 x.val)) ∈ B.sphere := ⟨_, hpush_one _ hgt hle, rfl⟩
      have h1 := B.ball_sdiff_openBall.symm ▸ hsp
      exact ⟨hB h1.1, h1.2⟩
    · exact ⟨x.property.1, ho⟩
  let toFun : C((S \ B.openBall : Set (W U)), (S \ B.halfBall : Set (W U))) :=
    ⟨fun x => ⟨x.val, hsub x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let invFun : C((S \ B.halfBall : Set (W U)), (S \ B.openBall : Set (W U))) :=
    ⟨fun x => ⟨Hval (1, x), hret_mem x⟩, (hH_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun _ => rfl⟩
  · have hleft : invFun.comp toFun = ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro x; apply Subtype.ext
      change Hval (1, ⟨x.val, hsub x.property⟩) = x.val
      dsimp only [Hval]; split_ifs with h; · exact absurd h x.property.2; · rfl
    rw [hleft]
  · refine ⟨{
      toFun := fun p => ⟨Hval (unitInterval.symm p.1, p.2), hH_mem (unitInterval.symm p.1, p.2)⟩
      continuous_toFun := (hH_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simp [invFun, toFun])
      map_one_left := fun x => Subtype.ext (by
        change Hval (unitInterval.symm 1, x) = x.val
        rw [unitInterval.symm_one]; dsimp only [Hval]; split_ifs with ho
        · obtain ⟨_, _, hsrc⟩ := hann x (B.openBall_subset_ball ho)
          rw [hpush_zero, B.toW_toE5 hsrc]
        · rfl) }⟩

/-- Relative homology isomorphism `H_k(A \ B.openBall, E ∪ B.sphere) ≅ H_k(A, E ∪ B.ball)`
via radial deformation equivalence + closed excision of `B.halfBall`. -/
def relHomologyPunchIso {A E : Set (W U)} (hsub : B.outerOpen ⊆ interior A)
    (hEA : E ⊆ A) (hdis : Disjoint E B.ball) (k : ℕ) :
    SingularPair.relativeHomology SingularPair.integerCoefficients
      (TopCat.of (A \ B.openBall : Set (W U))) (Subtype.val ⁻¹' (E ∪ B.sphere)) k ≅
    SingularPair.relativeHomology SingularPair.integerCoefficients
      (TopCat.of A) (Subtype.val ⁻¹' (E ∪ B.ball)) k := by
  have hBsub : B.ball ⊆ interior A :=
    (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen).trans hsub
  have hB_A : B.ball ⊆ A := hBsub.trans interior_subset
  have hEB_sdiff_o : (E ∪ B.ball) \ B.openBall = E ∪ B.sphere := by
    ext x; constructor
    · rintro ⟨hxE | hxB, hno⟩
      · exact Or.inl hxE
      · exact Or.inr (B.ball_sdiff_openBall ▸ ⟨hxB, hno⟩)
    · rintro (hxE | hxS)
      · exact ⟨Or.inl hxE, fun ho => disjoint_left.1 hdis hxE (B.openBall_subset_ball ho)⟩
      · have h1 := B.ball_sdiff_openBall.symm ▸ hxS
        exact ⟨Or.inr h1.1, h1.2⟩
  have hEB_sdiff_h : (E ∪ B.ball) \ B.halfBall = E ∪ (B.ball \ B.halfBall) := by
    ext x; constructor
    · rintro ⟨hxE | hxB, hnh⟩
      · exact Or.inl hxE
      · exact Or.inr ⟨hxB, hnh⟩
    · rintro (hxE | ⟨hxB, hnh⟩)
      · exact ⟨Or.inl hxE, fun hh => disjoint_left.1 hdis hxE (B.openBall_subset_ball (B.halfBall_subset_openBall hh))⟩
      · exact ⟨Or.inr hxB, hnh⟩
  have hA1_sub : E ∪ B.sphere ⊆ A \ B.openBall := by
    rw [← hEB_sdiff_o]; exact sdiff_subset_sdiff_left (union_subset hEA hB_A)
  have hA2_sub : E ∪ (B.ball \ B.halfBall) ⊆ A \ B.halfBall := by
    rw [← hEB_sdiff_h]; exact sdiff_subset_sdiff_left (union_subset hEA hB_A)
  have hB12 : A \ B.openBall ⊆ A \ B.halfBall := fun x hx => ⟨hx.1, fun hh => hx.2 (B.halfBall_subset_openBall hh)⟩
  have hA12 : E ∪ B.sphere ⊆ E ∪ (B.ball \ B.halfBall) := by
    rw [← hEB_sdiff_o, ← hEB_sdiff_h]
    exact fun x hx => ⟨hx.1, fun hh => hx.2 (B.halfBall_subset_openBall hh)⟩
  have hheB : isHomotopyEquivInclusion (A \ B.openBall) (A \ B.halfBall) :=
    B.isHomotopyEquivInclusion_annulus hB_A
  have hheA : isHomotopyEquivInclusion (E ∪ B.sphere) (E ∪ (B.ball \ B.halfBall)) := by
    rw [← hEB_sdiff_o, ← hEB_sdiff_h]
    exact B.isHomotopyEquivInclusion_annulus subset_union_right
  let iso1 := SingularPair.relativeHomologyIsoOfHomotopyEquivInclusion
    SingularPair.integerCoefficients hA1_sub hA2_sub hB12 hA12 hheB hheA k
  let Z : Set A := Subtype.val ⁻¹' B.halfBall
  let Uset : Set A := Subtype.val ⁻¹' (E ∪ B.ball)
  have hZ_cl : closure Z ⊆ interior Uset := by
    have hZ_isCl : IsClosed Z := B.isCompact_halfBall.isClosed.preimage continuous_subtype_val
    rw [hZ_isCl.closure_eq]
    refine Subset.trans (preimage_mono B.halfBall_subset_openBall) ?_
    exact interior_maximal (preimage_mono (B.openBall_subset_ball.trans subset_union_right))
      (B.isOpen_openBall.preimage continuous_subtype_val)
  let iso2 := SingularPair.excisionClosedIso SingularPair.integerCoefficients (X := TopCat.of A) Z Uset hZ_cl k
  let eHomeo : (A \ B.halfBall : Set (W U)) ≃ₜ (Zᶜ : Set A) :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have heMem : ∀ x : (A \ B.halfBall : Set (W U)),
      x ∈ (Subtype.val ⁻¹' (E ∪ (B.ball \ B.halfBall)) : Set (A \ B.halfBall : Set (W U))) ↔
      eHomeo x ∈ (Subtype.val ⁻¹' Uset : Set (Zᶜ : Set A)) := fun x => by
    simp only [mem_preimage, eHomeo, Uset, mem_union, Set.mem_sdiff]
    exact ⟨fun h => h.elim Or.inl (fun hb => Or.inr hb.1),
           fun h => h.elim Or.inl (fun hb => Or.inr ⟨hb, x.property.2⟩)⟩
  let iso12 := SingularPair.relativeHomologyIsoOfHomeomorphMemIff
    SingularPair.integerCoefficients eHomeo heMem k
  exact iso1 ≪≫ iso12 ≪≫ iso2

end ShellChartBall

end Poincare4D.H2N
