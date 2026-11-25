import H2PPunchNeat
import H2PSphereSC

/-! Simple connectedness of `B.sphere`, connectedness of `B.sphere` and `B.ball`,
and preservation of H1 invariant `Inv5` when punching out `B.openBall`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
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

def sphereUnitHomeo : (B.sphere : Set (W U)) ≃ₜ Metric.sphere (0 : E5) 1 :=
  let h1 : (B.sphere : Set (W U)) ≃ₜ Metric.sphere B.y0 B.radius :=
    (B.homeoOfSubset (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).symm
  let h2 : Metric.sphere B.y0 B.radius ≃ₜ Metric.sphere (0 : E5) 1 :=
    { toFun := fun y => ⟨(B.radius)⁻¹ • (y.val - B.y0), by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 B.r_pos.le),
          ← dist_eq_norm, Metric.mem_sphere.1 y.property, inv_mul_cancel₀ B.r_pos.ne']⟩
      invFun := fun z => ⟨B.y0 + B.radius • z.val, by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg B.r_pos.le,
          show ‖z.val‖ = 1 by simpa [Metric.mem_sphere] using z.property, mul_one]⟩
      left_inv := fun y => Subtype.ext (by rw [smul_smul, mul_inv_cancel₀ B.r_pos.ne', one_smul, add_sub_cancel])
      right_inv := fun z => Subtype.ext (by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ B.r_pos.ne', one_smul])
      continuous_toFun := (continuous_const.smul (continuous_subtype_val.sub continuous_const)).subtype_mk _
      continuous_invFun := (continuous_const.add (continuous_const.smul continuous_subtype_val)).subtype_mk _ }
  h1.trans h2

theorem sphere_simplyConnected : SimplyConnectedSpace (B.sphere : Set (W U)) := by
  obtain ⟨hPC, hHom⟩ := simplyConnected_iff_paths_homotopic.1 unitSphereE5_simplyConnected
  let e := B.sphereUnitHomeo
  rw [simplyConnected_iff_paths_homotopic]
  refine ⟨?_, fun {x y} p q => ?_⟩
  · haveI : PathConnectedSpace (Metric.sphere (0 : E5) 1) := hPC
    refine ⟨⟨e.symm (PathConnectedSpace.nonempty.some)⟩, fun x y => ?_⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined (e x) (e y)
    exact ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x) (e.symm_apply_apply y)⟩
  · obtain ⟨H⟩ := hHom (p.map e.continuous) (q.map e.continuous)
    refine ⟨{
      toFun := fun st => e.symm (H st)
      continuous_toFun := e.symm.continuous.comp H.continuous
      map_zero_left := fun t => by
        change e.symm (H (0, t)) = p t
        rw [H.map_zero_left t]; exact e.symm_apply_apply (p t)
      map_one_left := fun t => by
        change e.symm (H (1, t)) = q t
        rw [H.map_one_left t]; exact e.symm_apply_apply (q t)
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · change e.symm (H (t, 0)) = p 0
          rw [H.prop' t 0 (Or.inl rfl)]; exact e.symm_apply_apply (p 0)
        · change e.symm (H (t, 1)) = p 1
          rw [H.prop' t 1 (Or.inr rfl)]; exact e.symm_apply_apply (p 1) }⟩

theorem sphere_isConnected : IsConnected B.sphere := by
  haveI : PathConnectedSpace (B.sphere : Set (W U)) :=
    (simplyConnected_iff_paths_homotopic.1 B.sphere_simplyConnected).1
  exact isConnected_iff_connectedSpace.2 PathConnectedSpace.connectedSpace

theorem ball_isConnected : IsConnected B.ball :=
  ((convex_closedBall B.y0 B.radius).isConnected ⟨B.y0, Metric.mem_closedBall_self B.r_pos.le⟩).image _
    (B.toW_continuousOn.mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))

theorem inv5_sdiff_openBall {A : Set (W U)} (hA : IsClosed A) (hsub : B.outerOpen ⊆ interior A)
    (h5 : H1.Inv5 A) : H1.Inv5 (A \ B.openBall) := by
  have hfr := B.frontier_sdiff_openBall hA hsub
  have hBsub : B.ball ⊆ interior A :=
    (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen).trans hsub
  have hdis : Disjoint (frontier A) B.sphere := disjoint_left.2 fun w hwf hws =>
    hwf.2 (hBsub (B.ball_sdiff_openBall.symm ▸ hws).1)
  have hS_pi1 : ∀ z : B.sphere, Subsingleton (FundamentalGroup B.sphere z) := fun z => ⟨fun a b => by
    apply CategoryTheory.End.homEquiv.injective
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toArrow
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective b.toArrow
    rw [← hp, ← hq]
    exact Quotient.sound ((simplyConnected_iff_paths_homotopic.1 B.sphere_simplyConnected).2 p q)⟩
  intro z
  have hside_pi1 {S₁ S₂ : Set (W U)} (hEq : frontier (A \ B.openBall) = S₁ ∪ S₂)
      (hC₁ : IsClosed S₁) (hC₂ : IsClosed S₂) (hd : Disjoint S₁ S₂)
      (hπ₁ : ∀ w : S₁, Subsingleton (FundamentalGroup S₁ w)) (hz : z.val ∈ S₁) :
      Subsingleton (FundamentalGroup (frontier (A \ B.openBall)) z) := by
    have liftPath (p : Path z z) :
        ∃ q : Path (⟨z.val, hz⟩ : S₁) ⟨z.val, hz⟩, ∀ t, (q t).val = (p t).val := by
      have hpath : Continuous (fun t => (p t).val) := continuous_subtype_val.comp p.continuous
      have hsub1 : range (fun t => (p t).val) ⊆ S₁ := by
        have hcl1 : IsClosed ((fun t => (p t).val) ⁻¹' S₁) := hC₁.preimage hpath
        have hcl2 : IsClosed ((fun t => (p t).val) ⁻¹' S₂) := hC₂.preimage hpath
        have hdis_t : Disjoint ((fun t => (p t).val) ⁻¹' S₁) ((fun t => (p t).val) ⁻¹' S₂) := hd.preimage _
        have hcov_t : ((fun t => (p t).val) ⁻¹' S₁) ∪ ((fun t => (p t).val) ⁻¹' S₂) = univ :=
          eq_univ_of_forall fun t => hEq ▸ (p t).property
        have hop1 : IsOpen ((fun t => (p t).val) ⁻¹' S₁) := by
          have heq : (fun t => (p t).val) ⁻¹' S₁ = ((fun t => (p t).val) ⁻¹' S₂)ᶜ := by
            ext t; exact ⟨fun h1 h2 => disjoint_left.1 hd h1 h2, fun h2 => (hEq ▸ (p t).property).resolve_right h2⟩
          rw [heq]; exact hcl2.isOpen_compl
        have hop2 : IsOpen ((fun t => (p t).val) ⁻¹' S₂) := by
          have heq : (fun t => (p t).val) ⁻¹' S₂ = ((fun t => (p t).val) ⁻¹' S₁)ᶜ := by
            ext t; exact ⟨fun h2 h1 => disjoint_left.1 hd h1 h2, fun h1 => (hEq ▸ (p t).property).resolve_left h1⟩
          rw [heq]; exact hcl1.isOpen_compl
        rcases isPreconnected_univ.subset_or_subset hop1 hop2 hdis_t (by rw [hcov_t]) with h1 | h2
        · rintro _ ⟨t, rfl⟩; exact h1 (mem_univ t)
        · exfalso; have h0 := h2 (mem_univ (0 : unitInterval))
          have hp0 : (p 0).val = z.val := congrArg (fun w : frontier (A \ B.openBall) => w.val) p.source
          rw [mem_preimage, hp0] at h0; exact disjoint_left.1 hd hz h0
      exact ⟨{
        toFun := fun t => ⟨(p t).val, hsub1 (mem_range_self t)⟩
        continuous_toFun := hpath.subtype_mk _
        source' := Subtype.ext (congrArg (fun w : frontier (A \ B.openBall) => w.val) p.source)
        target' := Subtype.ext (congrArg (fun w : frontier (A \ B.openBall) => w.val) p.target) }, fun _ => rfl⟩
    constructor; intro a b
    apply CategoryTheory.End.homEquiv.injective
    obtain ⟨p1, hp1⟩ := Path.Homotopic.Quotient.mk_surjective a.toArrow
    obtain ⟨p2, hp2⟩ := Path.Homotopic.Quotient.mk_surjective b.toArrow
    obtain ⟨q1, hq1⟩ := liftPath p1
    obtain ⟨q2, hq2⟩ := liftPath p2
    have hq_eq : Path.Homotopic.Quotient.mk q1 = Path.Homotopic.Quotient.mk q2 :=
      congrArg (fun c : FundamentalGroup S₁ ⟨z.val, hz⟩ => c.toArrow)
        ((hπ₁ ⟨z.val, hz⟩).elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q1))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q2)))
    obtain ⟨H⟩ := Quotient.exact hq_eq
    have hp_hom : p1.Homotopic p2 := ⟨{
      toFun := fun st => ⟨(H st).val, hEq.symm ▸ Or.inl (H st).property⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := fun t => Subtype.ext ((congrArg (fun w : S₁ => w.val) (H.map_zero_left t)).trans (hq1 t))
      map_one_left := fun t => Subtype.ext ((congrArg (fun w : S₁ => w.val) (H.map_one_left t)).trans (hq2 t))
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · exact Subtype.ext ((congrArg (fun w : S₁ => w.val) (H.prop' t 0 (Or.inl rfl))).trans (hq1 0))
        · exact Subtype.ext ((congrArg (fun w : S₁ => w.val) (H.prop' t 1 (Or.inr rfl))).trans (hq2 1)) }⟩
    rw [← hp1, ← hp2]
    exact Quotient.sound hp_hom
  rcases hfr ▸ z.property with hz1 | hz2
  · exact hside_pi1 hfr isClosed_frontier B.isCompact_sphere.isClosed hdis h5 hz1
  · exact hside_pi1 (hfr.trans (union_comm _ _)) B.isCompact_sphere.isClosed isClosed_frontier hdis.symm hS_pi1 hz2

end ShellChartBall

end Poincare4D.H2N
