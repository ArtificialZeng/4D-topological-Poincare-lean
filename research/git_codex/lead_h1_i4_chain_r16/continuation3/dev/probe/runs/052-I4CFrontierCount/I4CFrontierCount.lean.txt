import I4CFrontierPi0
import H1ArcI2Unconditional

/-!
# Isolated frontier component decrease and `HandleSiteR2.fromComplement` (`I4CFrontierCount`)

Proves UNCONDITIONALLY:
1. `frontierComponentsMeetSide_of_single_interior_subtract`: `FrontierComponentsMeetSide` is
   preserved by EVERY single interior subtracted handle (`k = 1` or `k = 2`).
2. `isoCount_lt_of_single_interior_connect`: subtracting a single interior 1-handle joining an
   isolated component of `frontier X` to a distinct component strictly decreases `isoCount`.
3. `HandleSiteR2.fromComplement` & `singleInteriorOneSite_of_arcRequest`: converts an interior
   `ArcRequest (compactCompl X)` directly into a smooth interior `k = 1` `HandleSiteR2 X N .subtract`
   via the ALREADY PROVED `H1I2.arcSiteLeaf_holds`!
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private lemma coreUnion_surj_from_frontier {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior) :
    let A : Set (W U) := frontier X ∪ (S 0).disk
    let incA : C(frontier X, A) := ⟨fun w => ⟨w.val, Or.inl w.property⟩, continuous_subtype_val.subtype_mk _⟩
    Surjective (ccMap incA) := by
  intro A incA cA
  obtain ⟨a, rfl⟩ := cc_exists_mk cA
  rcases a.property with hx | ⟨v, hv, hfv⟩
  · exact ⟨ConnectedComponents.mk ⟨a.val, hx⟩, rfl⟩
  · have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
    let e0 : Disk (S 0).k := PiLp.single 2 ⟨0, (S 0).one_le⟩ (1 : ℝ)
    have he0S : e0 ∈ sphere (0 : Disk (S 0).k) 1 := by simp [e0, PiLp.norm_single]
    have hatt : (S 0).core e0 ∈ frontier X := by have h := (S 0).attaching; rw [hp] at h; exact h ⟨e0, he0S, rfl⟩
    let seg (t : unitInterval) : Disk (S 0).k := (1 - (t : ℝ)) • e0 + (t : ℝ) • v
    have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 :=
      convex_closedBall 0 1 (sphere_subset_closedBall he0S) (hdom ▸ hv)
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    have hj : Joined (incA ⟨(S 0).core e0, hatt⟩) a :=
      ⟨⟨⟨fun t => ⟨(S 0).core (seg t), Or.inr ⟨seg t, hdom.symm ▸ hseg t, rfl⟩⟩,
        ((S 0).smooth.continuous.comp (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
        Subtype.ext (by simp [seg, incA]), Subtype.ext (by simp [seg, hfv])⟩⟩
    exact ⟨ConnectedComponents.mk ⟨(S 0).core e0, hatt⟩,
      ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component _ hj))⟩

/-- `FrontierComponentsMeetSide` is preserved by EVERY single interior subtracted handle (`k = 1` or `k = 2`). -/
theorem frontierComponentsMeetSide_of_single_interior_subtract {s : Side} {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hF : FrontierComponentsMeetSide U s X) :
    FrontierComponentsMeetSide U s Res.tail := by
  rw [← isolatedFrontierComps_eq_empty_iff Res.closed]
  ext c; simp only [mem_empty_iff_false, iff_false]
  intro hc
  obtain ⟨e, he⟩ := frontier_pi0_equiv_coreUnion s N hp Res
  obtain ⟨cX, hcX⟩ := coreUnion_surj_from_frontier N hp (e c)
  obtain ⟨x, rfl⟩ := cc_exists_mk cX
  obtain ⟨y, hyc, -, hys⟩ := hF x.val x.property
  rw [connectedComponentIn_eq_image x.property] at hyc
  obtain ⟨z, hz, rfl⟩ := hyc
  let incA : C(frontier X, (frontier X ∪ (S 0).disk : Set (W U))) :=
    ⟨fun w => ⟨w.val, Or.inl w.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hze : ConnectedComponents.mk (incA z) = e c := by
    have hcc : ConnectedComponents.mk z = ConnectedComponents.mk x :=
      ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hz).symm
    exact (congrArg (ccMap incA) hcc).trans hcX
  obtain ⟨y', hy', hy's⟩ := (he c).mpr ⟨incA z, hze, hys⟩
  exact hc y' hy' hy's

/-- If a single interior handle connects two distinct components of `frontier X` with at least one
isolated, then `isoCount s Res.tail < isoCount s X` STRICTLY! -/
theorem isoCount_lt_of_single_interior_connect {s : Side} {X : Set (W U)} (N : NeatFrontier U X)
    (hKX : IsCompact (frontier X))
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O) (hKY : IsCompact (frontier Res.tail))
    {x₀ x₁ : frontier X} (hdiff : ConnectedComponents.mk x₀ ≠ ConnectedComponents.mk x₁)
    (hiso : ConnectedComponents.mk x₀ ∈ isolatedFrontierComps s X)
    (hjoin : Joined (⟨x₀.val, Or.inl x₀.property⟩ : (frontier X ∪ (S 0).disk : Set (W U)))
      ⟨x₁.val, Or.inl x₁.property⟩) :
    isoCount s Res.tail < isoCount s X := by
  classical
  have : Finite (ConnectedComponents (frontier X)) := frontier_finite_components N hKX
  have : Finite (ConnectedComponents (frontier Res.tail)) := frontier_finite_components Res.neat hKY
  obtain ⟨e, he⟩ := frontier_pi0_equiv_coreUnion s N hp Res
  let A : Set (W U) := frontier X ∪ (S 0).disk
  let incA : C(frontier X, A) := ⟨fun w => ⟨w.val, Or.inl w.property⟩, continuous_subtype_val.subtype_mk _⟩
  let q : ConnectedComponents (frontier X) → ConnectedComponents A := ccMap incA
  have hq_surj : Surjective q := coreUnion_surj_from_frontier N hp
  let IsoA : Set (ConnectedComponents A) := {cA | ∀ a : A, ConnectedComponents.mk a = cA → a.val ∉ sideSet U s}
  have hcard_eq : isoCount s Res.tail = Nat.card IsoA := Nat.card_congr
    { toFun := fun ⟨c, hc⟩ => ⟨e c, fun a ha has => by
        obtain ⟨y, hy, hys⟩ := (he c).mpr ⟨a, ha, has⟩; exact hc y hy hys⟩
      invFun := fun ⟨cA, hcA⟩ => ⟨e.symm cA, fun y hy hys => by
        obtain ⟨a, ha, has⟩ := (he (e.symm cA)).mp ⟨y, hy, hys⟩
        exact hcA a (by rwa [Equiv.apply_symm_apply] at ha) has⟩
      left_inv := fun ⟨c, _⟩ => Subtype.ext (e.symm_apply_apply c)
      right_inv := fun ⟨cA, _⟩ => Subtype.ext (e.apply_symm_apply cA) }
  rw [hcard_eq, isoCount]
  have hpre : ∀ cX : ConnectedComponents (frontier X), q cX ∈ IsoA → cX ∈ isolatedFrontierComps s X :=
    fun cX hqA x hx hxs => hqA (incA x) (by change q (ConnectedComponents.mk x) = q cX; rw [hx]) hxs
  have hmem_inj : ∃ f : IsoA → isolatedFrontierComps s X, Injective f ∧ ¬ Surjective f := by
    have hq_eq : q (ConnectedComponents.mk x₀) = q (ConnectedComponents.mk x₁) :=
      ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component _ hjoin))
    let σ : IsoA → isolatedFrontierComps s X := fun cA =>
      if h : cA.val = q (ConnectedComponents.mk x₀) then ⟨ConnectedComponents.mk x₀, hiso⟩
      else ⟨(hq_surj cA.val).choose, hpre _ ((hq_surj cA.val).choose_spec.symm ▸ cA.property)⟩
    have hqσ (cA : IsoA) : q (σ cA).val = cA.val := by
      dsimp only [σ]; split_ifs with h
      · exact h.symm
      · exact (hq_surj cA.val).choose_spec
    have hσ_inj : Injective σ := fun a b hab =>
      Subtype.ext ((hqσ a).symm.trans ((congrArg (fun z => q z.val) hab).trans (hqσ b)))
    by_cases h1 : ConnectedComponents.mk x₁ ∈ isolatedFrontierComps s X
    · refine ⟨σ, hσ_inj, fun hsurj => ?_⟩
      obtain ⟨cA, hcA⟩ := hsurj ⟨ConnectedComponents.mk x₁, h1⟩
      have hval : cA.val = q (ConnectedComponents.mk x₀) := by rw [← hqσ cA, hcA, hq_eq]
      have hσ1 : (σ cA).val = ConnectedComponents.mk x₀ := by simp [σ, hval]
      exact hdiff (hσ1.symm.trans (congrArg Subtype.val hcA))
    · refine ⟨fun cA => ⟨(hq_surj cA.val).choose, hpre _ ((hq_surj cA.val).choose_spec.symm ▸ cA.property)⟩,
        fun a b hab => Subtype.ext (((hq_surj a.val).choose_spec).symm.trans
          ((congrArg q (congrArg Subtype.val hab)).trans (hq_surj b.val).choose_spec)),
        fun hsurj => ?_⟩
      obtain ⟨cA, hcA⟩ := hsurj ⟨ConnectedComponents.mk x₀, hiso⟩
      have hq0 : cA.val = q (ConnectedComponents.mk x₀) :=
        (hq_surj cA.val).choose_spec.symm.trans (congrArg q (congrArg Subtype.val hcA))
      exact h1 (hpre _ (hq_eq.symm ▸ hq0 ▸ cA.property))
  obtain ⟨f, hfinj, hfnot⟩ := hmem_inj
  have : Fintype (isolatedFrontierComps s X) := Fintype.ofFinite _
  have : Finite IsoA := Finite.of_injective f hfinj
  have : Fintype IsoA := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine lt_of_le_of_ne (Fintype.card_le_of_injective f hfinj) fun heq =>
    hfnot ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, heq⟩).2

/-- Exact dual of `HandleSiteR2.toComplement`: an attaching site on `{ρ ≤ c}` is a subtracting site on `X`. -/
def handleSiteFromComplement {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 {x | N.ρ x ≤ N.c} (negNeat N) .attach) : HandleSiteR2 X N .subtract where
  k := S.k
  one_le := S.one_le
  le_two := S.le_two
  placement := S.placement
  core := S.core
  smooth := S.smooth
  injOn := S.injOn
  immersion := S.immersion
  in_stratum := S.in_stratum
  attaching := by rw [← neat_frontier_le_eq N]; exact S.attaching
  side := fun y hy => by
    have h := S.side hy
    change y ∈ {x | N.ρ x ≤ N.c}ᶜ at h
    change y ∈ interior X
    rw [neat_interior_eq N]; exact lt_of_not_ge (show ¬ N.ρ y ≤ N.c from h)
  transverse := fun x hx => by
    have h := S.transverse x hx
    change 0 < fderiv ℝ ((fun y => -N.ρ y) ∘ S.core) x x at h
    have he : ((fun y => -N.ρ y) ∘ S.core) = -(N.ρ ∘ S.core) := rfl
    rw [he, fderiv_neg, ContinuousLinearMap.neg_apply] at h
    change fderiv ℝ (N.ρ ∘ S.core) x x < 0; linarith
  face_transverse := S.face_transverse

/-- Realize ANY interior `ArcRequest (compactCompl X)` as a smooth interior `k = 1` subtracted
`HandleSiteR2 X N .subtract` using the ALREADY PROVED `H1I2.arcSiteLeaf_holds`! -/
theorem singleInteriorOneSite_of_arcRequest {X : Set (W U)} (N : NeatFrontier U X)
    (A : H1I2.ArcRequest {x | N.ρ x ≤ N.c}) (hpA : A.placement = .interior) :
    ∃ S : HandleSiteR2 X N .subtract, S.k = 1 ∧ S.placement = .interior ∧ S.disk ⊆ A.support ∧
      Joined (⟨A.source, Or.inl ((neat_frontier_le_eq N).symm ▸ A.source_frontier)⟩ : (frontier X ∪ S.disk : Set (W U)))
        ⟨A.target, Or.inl ((neat_frontier_le_eq N).symm ▸ A.target_frontier)⟩ := by
  obtain ⟨S0, hk1, hpl, hdisk, hends⟩ := H1I2.arcSiteLeaf_holds {x | N.ρ x ≤ N.c} (negNeat N) A
  let S := handleSiteFromComplement S0
  have hS_pl : S.placement = .interior := hpl.trans hpA
  have hS_k : S.k = 1 := hk1
  have hS_disk : S.disk ⊆ A.support := hdisk
  have hsrc : A.source ∈ S.core '' attachArc S.placement S.k := by rw [show S.core '' attachArc S.placement S.k = {A.source, A.target} from hends]; simp
  have htgt : A.target ∈ S.core '' attachArc S.placement S.k := by rw [show S.core '' attachArc S.placement S.k = {A.source, A.target} from hends]; simp
  obtain ⟨u, hu, hfu⟩ := hsrc
  obtain ⟨v, hv, hfv⟩ := htgt
  have hdom : coreDom S.placement S.k = closedBall (0 : Disk S.k) 1 := by rw [hS_pl]; rfl
  have hatt_eq : attachArc S.placement S.k = sphere (0 : Disk S.k) 1 := by rw [hS_pl]; rfl
  have hu' : u ∈ closedBall (0 : Disk S.k) 1 := sphere_subset_closedBall (hatt_eq ▸ hu)
  have hv' : v ∈ closedBall (0 : Disk S.k) 1 := sphere_subset_closedBall (hatt_eq ▸ hv)
  let seg (t : unitInterval) : Disk S.k := (1 - (t : ℝ)) • u + (t : ℝ) • v
  have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 :=
    convex_closedBall 0 1 hu' hv' (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  refine ⟨S, hS_k, hS_pl, hS_disk, ⟨⟨⟨fun t => ⟨S.core (seg t), Or.inr ⟨seg t, hdom.symm ▸ hseg t, rfl⟩⟩,
    (S.smooth.continuous.comp (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
    Subtype.ext (by simp [seg, hfu]), Subtype.ext (by simp [seg, hfv])⟩⟩⟩

end Poincare4D.H1.Handle.I4C
