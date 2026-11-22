import I4CDiskH1
import I4CCompactSideH0
import I4CAttachArc
import I4CTriple
import I4CSubExcision
import I4CStatements

/-!
# Unconditional `H₁(trace ∪ ∂⁻, ∂⁻) = 0` and surjective `H₂` quotient for single interior 2-handles (`I4CTraceH1Single`)

Proves UNCONDITIONALLY (zero open hypotheses):
- `traceH1_subsingleton_of_single_interior_two`: for ANY single (`j = 1`) interior `k = 2`
  subtracted handle with `closure O ⊆ interiorStratum U` and ANY `Res : HandleResultR2 X N .subtract S O`,
  `Subsingleton (integralRelativeHomology 1 (traceMinusSub n X Res.tail))`.
- `h2_quotient_surjective_of_single_interior_two`: `H₂(X, ∂⁻_n X) → H₂(X, trace ∪ ∂⁻_n X)` is
  SURJECTIVE, so combining with `i4SubtractionExcision_holds` gives a canonical surjection
  `H₂(X, ∂⁻_n X) ↠ H₂(Res.tail, ∂⁻_n Res.tail)` killing every class supported in the handle trace!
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

private lemma disk2_of_site (n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S0 : HandleSiteR2 X N .subtract) (hp : S0.placement = .interior) (hk : S0.k = 2) :
    ∃ f2 : Disk 2 → W U, Continuous f2 ∧ InjOn f2 (closedBall 0 1) ∧
      f2 '' sphere 0 1 ⊆ frontier X ∪ (X ∩ sideSet U (minusSide n)) ∧
      f2 '' ball 0 1 ⊆ (frontier X ∪ (X ∩ sideSet U (minusSide n)))ᶜ ∧
      S0.disk = f2 '' closedBall 0 1 := by
  revert hp hk
  cases S0 with
  | mk k h1 h2 p core hsm hinj himm hst hatt hside htr hft =>
    intro hp hk; dsimp only at hp hk; subst hp; subst hk
    refine ⟨core, hsm.continuous, hinj, hatt.trans subset_union_left, ?_, rfl⟩
    rintro w ⟨v, hv, rfl⟩ (hfr | ⟨-, hws⟩)
    · have hvb : v ∈ closedBall (0 : Disk 2) 1 \ sphere 0 1 := by rwa [closedBall_sdiff_sphere]
      exact hfr.2 (hside ⟨v, hvb, rfl⟩)
    · exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot
        ⟨hws, hst ⟨v, ball_subset_closedBall hv, rfl⟩⟩

/-- UNCONDITIONAL `H₁(trace ∪ ∂⁻_n X, ∂⁻_n X) = 0` for any single interior 2-handle subtraction
with `closure O ⊆ interiorStratum U`. -/
theorem traceH1_subsingleton_of_single_interior_two (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior) (hk : (S 0).k = 2)
    {O : Set (W U)} (hO_cl : closure O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) :
    Subsingleton (integralRelativeHomology 1 (traceMinusSub n X Res.tail)) := by
  let T : Set (W U) := trace .subtract X Res.tail
  let P_side : Set (W U) := X ∩ sideSet U (minusSide n)
  let M : Set (W U) := frontier X ∪ P_side
  have hT_closed : IsClosed T := (neat_isClosed N).inter isOpen_interior.isClosed_compl
  have hP_closed : IsClosed P_side := (neat_isClosed N).inter (isClosed_sideSet_uncond (minusSide n))
  have hTP_sub : T ∩ P_side ⊆ frontier X := fun x ⟨hxT, hxX, hxs⟩ => by
    rw [(neat_isClosed N).frontier_eq]; refine ⟨hxX, fun hxInt => hxT.2 ?_⟩
    have hxO : x ∈ (closure O)ᶜ := fun hcl =>
      (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hxs, hO_cl hcl⟩
    have hV_sub : interior X ∩ (closure O)ᶜ ⊆ Res.tail := fun y ⟨hyi, hyc⟩ => by
      have hy : y ∈ X \ O := ⟨interior_subset hyi, fun ho => hyc (subset_closure ho)⟩
      rw [← Res.outside] at hy; exact hy.1
    exact mem_interior.mpr ⟨interior X ∩ (closure O)ᶜ, hV_sub,
      isOpen_interior.inter isClosed_closure.isOpen_compl, ⟨hxInt, hxO⟩⟩
  have hRet_T : SetRetract T (frontier X ∪ (S 0).disk) := by
    obtain ⟨hsub, H, h0, hT, h1, hfix, -, -⟩ := Res.retract_core
    have hu : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
      ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
    rw [hu] at hsub h1 hfix
    exact ⟨hsub, ⟨fun p => ⟨H p, hT p.1 p.2⟩, H.continuous.subtype_mk _⟩,
      fun x => Subtype.ext (h0 x), fun x => h1 x, fun t x hx => Subtype.ext (hfix t x hx)⟩
  have hRet_union := setRetract_union_closed hT_closed hP_closed (hTP_sub.trans subset_union_left) hRet_T
  obtain ⟨f2, hf2_cont, hf2_inj, hf2_att, hf2_disj, hdisk_eq⟩ := disk2_of_site n (S 0) hp hk
  have hK_eq : (frontier X ∪ (S 0).disk) ∪ P_side = M ∪ f2 '' closedBall (0 : Disk 2) 1 := by
    rw [hdisk_eq]; ext w; simp only [M, mem_union]; tauto
  rw [hK_eq] at hRet_union
  have hM_closed : IsClosed M := isClosed_frontier.union hP_closed
  have hRel_K := diskAttachment_relativeH1 hM_closed f2 hf2_cont hf2_inj hf2_att hf2_disj
  have hRel_TU := relativeSubsingleton_of_setRetract hRet_union subset_union_left 1 hRel_K
  let eTU : (traceMinus n X Res.tail : Set X) ≃ₜ (T ∪ P_side : Set (W U)) :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun w => ⟨⟨w.val, w.property.elim (fun ht => ht.1) (fun hp' => hp'.1)⟩, w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eSub : traceMinusSub n X Res.tail ≃ₜ ({z : (T ∪ P_side : Set (W U)) | z.val ∈ M} : Set (T ∪ P_side : Set (W U))) :=
    { toFun := fun z => ⟨eTU z.val, z.property⟩
      invFun := fun z => ⟨eTU.symm z.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (eTU.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eTU.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let fTU : C((traceMinus n X Res.tail : Set X), (T ∪ P_side : Set (W U))) := ⟨eTU, eTU.continuous⟩
  have : Subsingleton (integralRelativeHomology 1 ({z : (T ∪ P_side : Set (W U)) | z.val ∈ M} : Set (T ∪ P_side : Set (W U)))) := hRel_TU
  exact (integralRelativeHomologyMap_bijective_of_homotopyEquiv fTU (A := traceMinusSub n X Res.tail)
    (B := {z : (T ∪ P_side : Set (W U)) | z.val ∈ M}) (fun _ hz => hz)
    ⟨eTU.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩
    ⟨eSub.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩ 1).1.subsingleton

/-- Surjectivity of `H₂(X, ∂⁻_n X) ↠ H₂(X, trace ∪ ∂⁻_n X)` for any single interior 2-handle subtraction. -/
theorem h2_quotient_surjective_of_single_interior_two (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior) (hk : (S 0).k = 2)
    {O : Set (W U)} (hO_cl : closure O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) :
    Surjective (integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested)) := by
  have hsub := traceH1_subsingleton_of_single_interior_two n N hp hk hO_cl Res
  intro y
  exact (integralTriple_exact_right (minusBoundary n X) (traceMinus n X Res.tail)
    (subset_minusBoundary_traceMinus n Res.nested) 1 y).mp (hsub.allEq _ 0)

end Poincare4D.H1.Handle.I4C
