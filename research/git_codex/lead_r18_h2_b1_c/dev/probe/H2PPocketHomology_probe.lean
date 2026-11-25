import H2PPocketEnds
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty

/-! Preservation of `Inv4` (vanishing of alternating relative `H_2`) under carving a
boundary half-5-ball pocket on the opposite physical end. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology

section PocketHomology
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem bottomFace_eq_level : range (bottom (U : Set P)) = {x : W U | level U x = 0} :=
  Set.ext fun x => ⟨by rintro ⟨p, rfl⟩; rfl,
    fun hx => ⟨x.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext hx.symm))⟩⟩

private theorem topFace_eq_level : range (top (U : Set P)) = {x : W U | level U x = 1} :=
  Set.ext fun x => ⟨by rintro ⟨u, rfl⟩; rfl, fun hx =>
    ⟨⟨x.val.1, x.property.resolve_left fun h => not_lt_of_ge hx.ge h⟩,
     Subtype.ext (Prod.ext rfl (Subtype.ext hx.symm))⟩⟩

private theorem minusEnd_closed (b : Bool) :
    IsClosed (if b then range (top (U : Set P)) else range (bottom (U : Set P))) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bottomFace_eq_level]
    exact isClosed_eq level_smooth.continuous continuous_const
  · simp only [↓reduceIte, topFace_eq_level]
    exact isClosed_eq level_smooth.continuous continuous_const

theorem pocket_inv4 {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A)
    {n lo hi : ℕ} {s : H1.Handle.Side}
    (hs : s = if n % 2 = 1 then .bottom else .top)
    (K : PocketInTail R A s lo hi) (h4 : H1.Inv4 n A) : H1.Inv4 n (A \ K.openPocket) := by
  classical
  let A' := A \ K.openPocket
  let V : Set (W U) := if n % 2 = 1 then range (top (U : Set P)) else range (bottom (U : Set P))
  have hV_closed : IsClosed V := by
    by_cases hp : n % 2 = 1
    · simpa [V, hp] using minusEnd_closed true
    · simpa [V, hp] using minusEnd_closed false
  have hV_side : V = sideSet U (otherSide s) := by
    by_cases hp : n % 2 = 1 <;> simp [hs, V, otherSide, hp] <;> rfl
  have hCP_off_V : Disjoint K.closedPocket V := hV_side ▸ K.off_otherSide
  let FA : Set (W U) := frontier A ∪ (A ∩ V)
  have hFA_closed : IsClosed FA := isClosed_frontier.union (hA.inter hV_closed)
  have hFA_disj_CP : Disjoint FA K.closedPocket := disjoint_union_left.2
    ⟨disjoint_left.2 fun x hxF hxC => hxF.2 (K.in_interior hxC),
     disjoint_left.2 fun x hxAV hxC => disjoint_left.1 hCP_off_V hxC hxAV.2⟩
  have hFA'_eq : frontier A' ∪ (A' ∩ V) = FA ∪ K.hemiPocket := by
    have hAV_eq : A' ∩ V = A ∩ V := Set.ext fun x =>
      ⟨fun ⟨⟨ha, _⟩, hv⟩ => ⟨ha, hv⟩,
       fun ⟨ha, hv⟩ => ⟨⟨ha, fun hop => disjoint_left.1 hCP_off_V (K.open_sub_closed hop) hv⟩, hv⟩⟩
    rw [K.frontier_eq, hAV_eq, union_right_comm]
  let FA_sub : Set A := {x : A | x.val ∈ FA}
  let FB_sub : Set A := {x : A | x.val ∈ FA ∪ K.closedPocket}
  let FA'_sub : Set A' := {x : A' | x.val ∈ frontier A' ∪ (A' ∩ V)}
  let j : C(A', A) := inc A' A sdiff_subset
  have hj : MapsTo j FA'_sub FB_sub := fun x hx => by
    change x.val ∈ FA ∪ K.closedPocket
    exact (show x.val ∈ FA ∪ K.hemiPocket by rw [← hFA'_eq]; exact hx).elim Or.inl fun hh => Or.inr (K.hemi_sub_closed hh)
  -- Step 1: Homotopy equivalence `FA'_sub ≃ₕ FB_sub` (disjoint union of `FA` and `K.hemiPocket` / `K.closedPocket`)
  let S_FA : Set FB_sub := {y | y.val.val ∈ FA}
  let S_CP : Set FB_sub := {y | y.val.val ∈ K.closedPocket}
  have hS_FA : IsClosed S_FA := hFA_closed.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hS_CP : IsClosed S_CP := K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hS_cov : ∀ y : FB_sub, y ∈ S_FA ∪ S_CP := fun y => y.property
  let cpToFA' (z : K.closedPocket) : W U :=
    (K.embHomeo ⟨(half5Ret (K.embHomeo.symm z)).val, hemi4_sub_half5 (half5Ret (K.embHomeo.symm z)).property⟩).val
  have hcpToFA'_mem (z : K.closedPocket) :
      ∃ ha' : cpToFA' z ∈ A', cpToFA' z ∈ frontier A' ∪ (A' ∩ V) := by
    let rq := half5Ret (K.embHomeo.symm z)
    let w := K.embHomeo ⟨rq.val, hemi4_sub_half5 rq.property⟩
    have hwH : w.val ∈ K.hemiPocket := (K.emb_hemi_iff _).2 rq.property
    have hwD : w.val ∈ K.closedPocket \ K.openPocket := K.hemi_eq_diff.symm ▸ hwH
    exact ⟨⟨interior_subset (K.in_interior w.property), hwD.2⟩, by rw [hFA'_eq]; exact Or.inr hwH⟩
  let rfun : FB_sub → FA'_sub := fun y =>
    if hy : y.val.val ∈ K.closedPocket then
      ⟨⟨cpToFA' ⟨y.val.val, hy⟩, (hcpToFA'_mem ⟨y.val.val, hy⟩).1⟩, (hcpToFA'_mem ⟨y.val.val, hy⟩).2⟩
    else
      have hyFA : y.val.val ∈ FA := y.property.resolve_right hy
      ⟨⟨y.val.val, y.val.property, fun hop => hy (K.open_sub_closed hop)⟩,
        by change y.val.val ∈ frontier A' ∪ (A' ∩ V); rw [hFA'_eq]; exact Or.inl hyFA⟩
  have hr_FA : Continuous (S_FA.domRestrict rfun) := by
    have hc : Continuous (fun z : S_FA =>
        (⟨⟨z.val.val.val, z.val.val.property, fun hop => disjoint_left.1 hFA_disj_CP z.property (K.open_sub_closed hop)⟩,
          by change z.val.val.val ∈ frontier A' ∪ (A' ∩ V); rw [hFA'_eq]; exact Or.inl z.property⟩ : FA'_sub)) :=
      (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _)
    exact hc.congr fun z => Subtype.ext (Subtype.ext (by
      have hnc : z.val.val.val ∉ K.closedPocket := disjoint_left.1 hFA_disj_CP z.property
      change z.val.val.val = (rfun z.val).val.val; dsimp only [rfun]; rw [dite_eq_right hnc]))
  have hr_CP : Continuous (S_CP.domRestrict rfun) := by
    have hc : Continuous (fun z : S_CP => cpToFA' ⟨z.val.val.val, z.property⟩) :=
      continuous_subtype_val.comp (K.embHomeo.continuous.comp
        ((continuous_subtype_val.comp (half5Ret.continuous.comp
          (K.embHomeo.symm.continuous.comp ((continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun z => z.property)))).subtype_mk
          fun z => hemi4_sub_half5 _))
    have hc' : Continuous (fun z : S_CP =>
        (⟨⟨cpToFA' ⟨z.val.val.val, z.property⟩, (hcpToFA'_mem _).1⟩, (hcpToFA'_mem _).2⟩ : FA'_sub)) :=
      (hc.subtype_mk _).subtype_mk _
    exact hc'.congr fun z => Subtype.ext (Subtype.ext (by
      have hcp : z.val.val.val ∈ K.closedPocket := z.property
      change cpToFA' ⟨z.val.val.val, hcp⟩ = (rfun z.val).val.val; dsimp only [rfun]; rw [dite_eq_left hcp]))
  let r_sub : C(FB_sub, FA'_sub) := ⟨rfun, continuous_of_closed_cover hS_FA hS_CP hS_cov hr_FA hr_CP⟩
  have hr_left (x : FA'_sub) : r_sub (singularPairRestriction j hj x) = x := by
    apply Subtype.ext; apply Subtype.ext
    change (rfun (singularPairRestriction j hj x)).val.val = x.val.val; dsimp only [rfun]
    by_cases hx : x.val.val ∈ K.closedPocket
    · rw [dite_eq_left hx]
      have hxH : x.val.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨hx, x.val.property.2⟩
      let q := K.embHomeo.symm ⟨x.val.val, hx⟩
      have hqx : (K.embHomeo q).val = x.val.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply _)
      have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqx.symm ▸ hxH)
      change (K.embHomeo ⟨(half5Ret q).val, _⟩).val = x.val.val
      have heq : (⟨(half5Ret q).val, hemi4_sub_half5 (half5Ret q).property⟩ : Half5) = q :=
        Subtype.ext (half5Ret_fixes hqH)
      rw [heq]; exact hqx
    · rw [dite_eq_right hx]
  let T_FA : Set (unitInterval × FB_sub) := {p | p.2.val.val ∈ FA}
  let T_CP : Set (unitInterval × FB_sub) := {p | p.2.val.val ∈ K.closedPocket}
  have hT_FA : IsClosed T_FA := hFA_closed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hT_CP : IsClosed T_CP := K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  let cpDefVal (t : unitInterval) (z : K.closedPocket) : W U :=
    (K.embHomeo (half5Deform (t, K.embHomeo.symm z))).val
  have hcpDef_mem (t : unitInterval) (z : K.closedPocket) :
      ∃ ha : cpDefVal t z ∈ A, cpDefVal t z ∈ FA ∪ K.closedPocket := by
    let w := K.embHomeo (half5Deform (t, K.embHomeo.symm z))
    exact ⟨interior_subset (K.in_interior w.property), Or.inr w.property⟩
  let dfun : unitInterval × FB_sub → FB_sub := fun p =>
    if hy : p.2.val.val ∈ K.closedPocket then
      ⟨⟨cpDefVal p.1 ⟨p.2.val.val, hy⟩, (hcpDef_mem p.1 ⟨p.2.val.val, hy⟩).1⟩,
       (hcpDef_mem p.1 ⟨p.2.val.val, hy⟩).2⟩
    else p.2
  have hd_FA : Continuous (T_FA.domRestrict dfun) :=
    (continuous_snd.comp continuous_subtype_val).congr fun p => Subtype.ext (Subtype.ext (by
      have hnc : p.val.2.val.val ∉ K.closedPocket := disjoint_left.1 hFA_disj_CP p.property
      change p.val.2.val.val = (dfun p.val).val.val; dsimp only [dfun]; rw [dite_eq_right hnc]))
  have hd_CP : Continuous (T_CP.domRestrict dfun) := by
    have hc : Continuous (fun p : T_CP => cpDefVal p.val.1 ⟨p.val.2.val.val, p.property⟩) :=
      continuous_subtype_val.comp (K.embHomeo.continuous.comp
        (half5Deform.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (K.embHomeo.symm.continuous.comp ((continuous_subtype_val.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk fun p => p.property)))))
    have hc' : Continuous (fun p : T_CP =>
        (⟨⟨cpDefVal p.val.1 ⟨p.val.2.val.val, p.property⟩, (hcpDef_mem _ _).1⟩, (hcpDef_mem _ _).2⟩ : FB_sub)) :=
      (hc.subtype_mk _).subtype_mk _
    exact hc'.congr fun p => Subtype.ext (Subtype.ext (by
      have hcp : p.val.2.val.val ∈ K.closedPocket := p.property
      change cpDefVal p.val.1 ⟨p.val.2.val.val, hcp⟩ = (dfun p.val).val.val; dsimp only [dfun]; rw [dite_eq_left hcp]))
  let d_sub : C(unitInterval × FB_sub, FB_sub) :=
    ⟨dfun, continuous_of_closed_cover hT_FA hT_CP (fun p => p.2.property) hd_FA hd_CP⟩
  let e_sub : FA'_sub ≃ₕ FB_sub :=
    { toFun := singularPairRestriction j hj
      invFun := r_sub
      left_inv := (show r_sub.comp (singularPairRestriction j hj) = .id _ from
        ContinuousMap.ext hr_left) ▸ ContinuousMap.Homotopic.refl _
      right_inv := ⟨{
        toFun := d_sub
        map_zero_left := fun y => Subtype.ext (Subtype.ext (by
          change (dfun (0, y)).val.val = (rfun y).val.val; dsimp only [dfun, rfun]
          by_cases hy : y.val.val ∈ K.closedPocket
          · rw [dite_eq_left hy, dite_eq_left hy]
            let q := K.embHomeo.symm ⟨y.val.val, hy⟩
            exact congrArg (fun u : Half5 => (K.embHomeo u).val)
              (show (half5Deform (0, q) : Half5) = ⟨(half5Ret q).val, hemi4_sub_half5 (half5Ret q).property⟩ from
                Subtype.ext (half5Deform_zero q))
          · rw [dite_eq_right hy, dite_eq_right hy]))
        map_one_left := fun y => Subtype.ext (Subtype.ext (by
          change (dfun (1, y)).val.val = y.val.val; dsimp only [dfun]
          by_cases hy : y.val.val ∈ K.closedPocket
          · rw [dite_eq_left hy]
            change (K.embHomeo (half5Deform (1, K.embHomeo.symm ⟨y.val.val, hy⟩))).val = y.val.val
            rw [half5Deform_one]; exact congrArg Subtype.val (K.embHomeo.apply_symm_apply _)
          · rw [dite_eq_right hy])) }⟩ }
  have hrel_bij : Bijective (integralRelativeHomologyMap 2 j hj) :=
    integralRelativeHomologyMap_bijective_of_absolute_and_subspace j hj
      (fun k => (integralSingularHomologyHomotopyEquiv k (pocketHomotopyEquiv hA K)).bijective)
      (fun k => (integralSingularHomologyHomotopyEquiv k e_sub).bijective) 2
  -- Step 2: Open excision on `FB_sub = S_FA ⊔ S_CP` proves `Surjective (H_1(FA_sub) → H_1(FB_sub))`
  have hS_FA_open : IsOpen S_FA := by
    rw [show S_FA = S_CPᶜ from Set.ext fun y =>
      ⟨fun a b => disjoint_left.1 hFA_disj_CP a b, fun hn => y.property.resolve_right hn⟩]
    exact hS_CP.isOpen_compl
  have hS_CP_open : IsOpen S_CP := by
    rw [show S_CP = S_FAᶜ from Set.ext fun y =>
      ⟨fun b a => disjoint_left.1 hFA_disj_CP a b, fun hn => y.property.resolve_left hn⟩]
    exact hS_FA.isOpen_compl
  have hexc := integralRelativeOpenExcisionIso 1 S_FA S_CP hS_FA_open hS_CP_open (eq_univ_of_forall hS_cov)
  let eCP : K.closedPocket ≃ₜ S_CP :=
    { toFun := fun z => ⟨⟨⟨z.val, interior_subset (K.in_interior z.property)⟩, Or.inr z.property⟩, z.property⟩
      invFun := fun y => ⟨y.val.val.val, y.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  let : ContractibleSpace Half5 := half5_contractible
  let : ContractibleSpace K.closedPocket := K.embHomeo.symm.contractibleSpace
  let : ContractibleSpace S_CP := eCP.symm.contractibleSpace
  let : Subsingleton (integralSingularHomology 1 S_CP) :=
    integralSingularHomology_subsingleton_of_contractible 1 (by decide) S_CP
  have hinter_emp : subspaceIntersection S_FA S_CP = (∅ : Set S_CP) :=
    Set.ext fun y => ⟨fun ha => disjoint_left.1 hFA_disj_CP ha y.property, False.elim⟩
  let : Subsingleton (integralRelativeHomology 1 (subspaceIntersection S_FA S_CP)) := by
    rw [hinter_emp]
    exact (integralAbsoluteToRelativeEmptyEquiv 1 S_CP).symm.injective.subsingleton
  have hrel_SFA : Subsingleton (integralRelativeHomology 1 S_FA) :=
    hexc.toLinearEquiv.symm.injective.subsingleton
  have hinc_SFA_surj : Surjective (integralSingularHomologyMap 1 (singularSubspaceInclusion S_FA)) := fun z => by
    have hex := LinearMap.exact_iff.mp (integralRelative_exact_absolute 1 S_FA)
    have hmem : z ∈ LinearMap.range (integralSingularHomologyMap 1 (singularSubspaceInclusion S_FA)) := by
      rw [← hex]; exact LinearMap.mem_ker.mpr (hrel_SFA.elim _ 0)
    exact LinearMap.mem_range.mp hmem
  let eFA : FA_sub ≃ₜ S_FA :=
    { toFun := fun x => ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
      invFun := fun y => ⟨y.val.val, y.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hid : MapsTo (ContinuousMap.id A) FA_sub FB_sub := fun _ hx => Or.inl hx
  have hpair_eq : singularPairRestriction (ContinuousMap.id A) hid =
      (singularSubspaceInclusion S_FA).comp ⟨eFA, eFA.continuous⟩ := rfl
  have hH1_surj : Surjective (integralSingularHomologyMap 1 (singularPairRestriction (ContinuousMap.id A) hid)) := by
    rw [hpair_eq, integralSingularHomologyMap_comp]
    exact hinc_SFA_surj.comp (integralSingularHomologyHomotopyEquiv 1 eFA.toHomotopyEquiv).surjective
  -- Step 3: Exact sequence chase on `(A, FA_sub) → (A, FB_sub)` kills `H_2(A, FB_sub)`
  let : Subsingleton (integralRelativeHomology 2 FB_sub) := by
    have hall0 (x : integralRelativeHomology 2 FB_sub) : x = 0 := by
      let y := integralRelativeConnecting 1 FB_sub x
      have hex_sub_FB := LinearMap.exact_iff.mp (integralRelative_exact_subspace 1 FB_sub)
      have hy_im : integralSingularHomologyMap 1 (singularSubspaceInclusion FB_sub) y = 0 :=
        LinearMap.mem_ker.mp (hex_sub_FB.symm ▸ LinearMap.mem_range.mpr ⟨x, rfl⟩)
      obtain ⟨y₀, hy₀⟩ := hH1_surj y
      have hcomp_inc : (singularSubspaceInclusion FB_sub).comp (singularPairRestriction (ContinuousMap.id A) hid) =
          singularSubspaceInclusion FA_sub := rfl
      have hy₀_ker : integralSingularHomologyMap 1 (singularSubspaceInclusion FA_sub) y₀ = 0 := by
        rw [← hcomp_inc, integralSingularHomologyMap_comp, LinearMap.comp_apply, hy₀, hy_im]
      have hex_sub_FA := LinearMap.exact_iff.mp (integralRelative_exact_subspace 1 FA_sub)
      obtain ⟨z₀, hz₀⟩ := LinearMap.mem_range.mp (hex_sub_FA ▸ LinearMap.mem_ker.mpr hy₀_ker)
      have hz₀0 : z₀ = 0 := h4.elim z₀ 0
      have hy0 : y = 0 := by rw [← hy₀, ← hz₀, hz₀0, map_zero, map_zero]
      have hex_rel_FB := LinearMap.exact_iff.mp (integralRelative_exact_relative 1 FB_sub)
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hex_rel_FB ▸ LinearMap.mem_ker.mpr hy0)
      have hnat := LinearMap.congr_fun (integralAbsoluteToRelative_natural 2 (ContinuousMap.id A) hid) w
      simp only [LinearMap.comp_apply, integralSingularHomologyMap_id, LinearMap.id_apply] at hnat
      have hwFA0 : integralAbsoluteToRelative 2 FA_sub w = 0 := h4.elim _ 0
      rw [← hw, hnat, hwFA0, map_zero]
    exact ⟨fun a b => (hall0 a).trans (hall0 b).symm⟩
  exact hrel_bij.1.subsingleton

end PocketHomology
end Poincare4D.H2N
