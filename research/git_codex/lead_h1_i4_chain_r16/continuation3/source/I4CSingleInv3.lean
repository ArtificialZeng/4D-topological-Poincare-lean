import I4CDiskReflect
import I4CSingleCocore

/-!
# Unconditional `InvUpTo 3` preservation for any single interior subtraction (`I4CSingleInv3`)

Combines `invUpTo_three_cocoreSkeleton_single` (`I4CSingleCocore`) with `diskAttachment_reflects`
(`I4CDiskReflect`) and `simplyConnectedSpace_cdSphere` (`I4CSphereCD`) to prove UNCONDITIONALLY
(zero open hypotheses) that ANY single interior subtracted handle of index `k ∈ {1, 2}` preserves
`InvUpTo 3 n`.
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

/-- UNCONDITIONAL `InvUpTo 3` preservation for ANY single interior subtracted handle (`k = 1` or `k = 2`). -/
theorem invUpTo_three_of_single_interior_subtract (R : OriginalRealization U) {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (hX : IsClosed X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (hOB : O ⊆ band R m b)
    (Res : HandleResultR2 X N .subtract S O) (hInv : InvUpTo 3 n X) :
    InvUpTo 3 n Res.tail := by
  let C := singleCocoreSkeleton Res
  let Y := Res.tail
  have hC_inv : InvUpTo 3 n C := invUpTo_three_cocoreSkeleton_single R hX hOB Res hInv
  let c := Res.cocore 0
  have hdom : cocoreDom (S 0).placement (S 0).k = closedBall (0 : CD (S 0).k) 1 := by
    rw [hp]; rfl
  have hC_eq : C = Y ∪ c.map '' closedBall 0 1 := by
    change Y ∪ c.map '' cocoreDom (S 0).placement (S 0).k = _; rw [hdom]
  have hb : c.map '' sphere 0 1 ⊆ Y := fun w ⟨v, hv, hvw⟩ =>
    Res.closed.frontier_subset (c.boundary ⟨v, ⟨hv, hdom.symm ▸ sphere_subset_closedBall hv⟩, hvw⟩)
  have hd : c.map '' ball 0 1 ⊆ Yᶜ := fun w ⟨v, hv, hvw⟩ hwY => by
    have hin := c.inside ⟨v, ⟨hv, hdom.symm ▸ ball_subset_closedBall hv⟩, hvw⟩
    exact hin.2 (Res.closed.frontier_eq.symm ▸ ⟨hwY, hin.1.2⟩)
  let : LocallyPathConnectedSpace Y := H1I2.neat_locallyPathConnected Res.neat
  have : SimplyConnectedSpace (sphere (0 : CD (S 0).k) 1) :=
    simplyConnectedSpace_cdSphere (S 0).k (S 0).one_le (S 0).le_two
  obtain ⟨_, hrefj, hrefh⟩ := diskAttachment_reflects Res.closed c.map c.continuous
    (hdom ▸ c.injOn) hb hd
  have hC_side (s : Side) : Y ∩ sideSet U s = C ∩ sideSet U s := by
    apply Subset.antisymm (inter_subset_inter_left _ subset_union_left)
    rintro w ⟨hwY | hwD, hws⟩
    · exact ⟨hwY, hws⟩
    · have hci : c.set ⊆ interiorStratum U :=
        (show ∀ (p : Placement) (f : CD (S 0).k → W U), p = .interior → CocoreStratum p f →
          f '' cocoreDom p (S 0).k ⊆ interiorStratum U by rintro _ f rfl h; exact h) _ _ hp c.in_stratum
      exact False.elim ((sideSet_disjoint_interiorStratum s).le_bot ⟨hws, hci hwD⟩)
  let jYC : C(Y, C) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
  let eK : C ≃ₜ (Y ∪ c.map '' closedBall 0 1 : Set (W U)) := Homeomorph.setCongr hC_eq
  have hrefj' (x y : Y) (hxy : Joined (jYC x) (jYC y)) : Joined x y :=
    hrefj x y (hxy.map eK.continuous)
  have hrefh' (x y : Y) (p q : Path x y)
      (hpq : Path.Homotopic (p.map jYC.continuous) (q.map jYC.continuous)) : Path.Homotopic p q :=
    hrefh x y p q (hpq.map ⟨eK, eK.continuous⟩)
  have hInv1 : Inv1 Y := by
    intro y hy
    have hcompD : IsCompact (c.map '' closedBall 0 1) := (isCompact_closedBall 0 1).image c.continuous
    have hcompY : IsCompact (Subtype.val '' (connectedComponent y : Set Y)) :=
      hy.image continuous_subtype_val
    have hC_closed : IsClosed C := hC_eq ▸ Res.closed.union hcompD.isClosed
    have hsub : connectedComponentIn C y.val ⊆
        (c.map '' closedBall 0 1) ∪ Subtype.val '' (connectedComponent y : Set Y) := by
      let Sy : Set C := {z : C | z.val ∈ Subtype.val '' (connectedComponent y : Set Y)}
      let Sc : Set C := {z : C | z.val ∈ Subtype.val '' (connectedComponent y : Set Y)ᶜ}
      have hSc_closed : IsClosed Sc :=
        (Res.closed.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl).preimage continuous_subtype_val
      have hS_closed : IsClosed Sy :=
        (Res.closed.isClosedMap_subtype_val _ isClosed_connectedComponent).preimage continuous_subtype_val
      by_cases hmeet : ((Subtype.val '' (connectedComponent y : Set Y)) ∩ (c.map '' sphere 0 1)).Nonempty
      · obtain ⟨w, ⟨u, hu, rfl⟩, ⟨v, hv, hvw⟩⟩ := hmeet
        let K' : Set C := {z : C | z.val ∈ (c.map '' closedBall 0 1) ∪ Subtype.val '' (connectedComponent y : Set Y)}
        have hK'_compl : K'ᶜ = Sc := by
          ext z; constructor
          · intro hz
            rcases hC_eq.subset z.property with hzY | hzD
            · exact ⟨⟨z.val, hzY⟩, fun hc => hz (Or.inr ⟨_, hc, rfl⟩), rfl⟩
            · exact False.elim (hz (Or.inl hzD))
          · rintro ⟨a, ha, haz⟩ (⟨q, hq, hqz⟩ | ⟨a', ha', ha'z⟩)
            · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq) with h1 | hlt
              · let gS : C(sphere (0 : CD (S 0).k) 1, Y) :=
                  ⟨fun t => ⟨c.map t.val, hb ⟨t.val, t.property, rfl⟩⟩, (c.continuous.comp continuous_subtype_val).subtype_mk _⟩
                have hjoin := (PathConnectedSpace.joined (⟨v, hv⟩ : sphere _ 1) ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩).map gS.continuous
                have hv_eq : gS ⟨v, hv⟩ = u := Subtype.ext hvw
                have hq_eq : gS ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩ = a := Subtype.ext (hqz.trans haz.symm)
                rw [hv_eq, hq_eq] at hjoin
                exact ha ((connectedComponent_eq hu).symm ▸ pathComponent_subset_component u hjoin)
              · exact hd ⟨q, mem_ball_zero_iff.mpr hlt, hqz.trans haz.symm⟩ a.property
            · exact ha (Subtype.ext (ha'z.trans haz.symm) ▸ ha')
        have hK'_clopen : IsClopen K' :=
          ⟨(hcompD.isClosed.union (Res.closed.isClosedMap_subtype_val _ isClosed_connectedComponent)).preimage continuous_subtype_val,
            isClosed_compl_iff.mp (by rw [hK'_compl]; exact hSc_closed)⟩
        have hcomp_sub : connectedComponent (jYC y) ⊆ K' :=
          isConnected_connectedComponent.isPreconnected.subset_isClopen hK'_clopen ⟨jYC y, mem_connectedComponent, Or.inr ⟨y, mem_connectedComponent, rfl⟩⟩
        rw [connectedComponentIn_eq_image (show y.val ∈ C from Or.inl y.property)]
        rintro _ ⟨z, hz, rfl⟩; exact hcomp_sub hz
      · have hS_compl : Syᶜ = {z : C | z.val ∈ (c.map '' closedBall 0 1) ∪ Subtype.val '' (connectedComponent y : Set Y)ᶜ} := by
          ext z; constructor
          · intro hz
            rcases hC_eq.subset z.property with hzY | hzD
            · exact Or.inr ⟨⟨z.val, hzY⟩, fun hc => hz ⟨_, hc, rfl⟩, rfl⟩
            · exact Or.inl hzD
          · rintro (⟨q, hq, hqz⟩ | ⟨a, ha, haz⟩) ⟨a', ha', ha'z⟩
            · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq) with h1 | hlt
              · exact hmeet ⟨z.val, ⟨a', ha', ha'z⟩, ⟨q, mem_sphere_zero_iff_norm.mpr h1, hqz⟩⟩
              · exact hd ⟨q, mem_ball_zero_iff.mpr hlt, hqz.trans ha'z.symm⟩ a'.property
            · exact ha (Subtype.ext (ha'z.trans haz.symm) ▸ ha')
        have hS_clopen : IsClopen Sy :=
          ⟨hS_closed, isClosed_compl_iff.mp (by
            rw [hS_compl]
            exact (hcompD.isClosed.union (Res.closed.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl)).preimage continuous_subtype_val)⟩
        have hcomp_sub : connectedComponent (jYC y) ⊆ Sy :=
          isConnected_connectedComponent.isPreconnected.subset_isClopen hS_clopen ⟨jYC y, mem_connectedComponent, ⟨y, mem_connectedComponent, rfl⟩⟩
        rw [connectedComponentIn_eq_image (show y.val ∈ C from Or.inl y.property)]
        rintro _ ⟨z, hz, rfl⟩; exact Or.inr (hcomp_sub hz)
    have hclosed : IsClosed (connectedComponentIn C y.val) := by
      rw [connectedComponentIn_eq_image (show y.val ∈ C from Or.inl y.property)]
      exact hC_closed.isClosedMap_subtype_val _ isClosed_connectedComponent
    have hyC := (hcompD.union hcompY).of_isClosed_subset hclosed hsub
    rw [connectedComponentIn_eq_image (show y.val ∈ C from Or.inl y.property)] at hyC
    exact hC_inv.1 (by decide) (jYC y) (Subtype.isCompact_iff.mpr hyC)
  have hInv2 (s : Side) (hs : EndComponents (sideSet U s) C) : EndComponents (sideSet U s) Y := by
    let V := sideSet U s
    let eV : {w : C | w.val ∈ V} → {w : Y | w.val ∈ V} :=
      fun x => ⟨⟨x.val.val, ((hC_side s).symm.subset ⟨x.val.property, x.property⟩).1⟩, x.property⟩
    have heV : Continuous eV :=
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    constructor
    · intro y
      obtain ⟨x, hx⟩ := hs.1 (jYC y)
      exact ⟨eV x, hrefj' (eV x).val y hx⟩
    · intro x y hxy
      exact (hs.2 ⟨jYC x.val, x.property⟩ ⟨jYC y.val, y.property⟩ (hxy.map jYC.continuous)).map heV
  have hInv3 (s : Side) (hs : RelativePi1Zero (C ∩ sideSet U s) C inter_subset_left) :
      RelativePi1Zero (Y ∩ sideSet U s) Y inter_subset_left := by
    let V := sideSet U s
    let eV : C((C ∩ V : Set (W U)), (Y ∩ V : Set (W U))) :=
      ⟨fun x => ⟨x.val, (hC_side s).symm.subset x.property⟩, continuous_subtype_val.subtype_mk _⟩
    intro x y γ
    let xC : (C ∩ V : Set (W U)) := ⟨x.val, Or.inl x.property.1, x.property.2⟩
    let yC : (C ∩ V : Set (W U)) := ⟨y.val, Or.inl y.property.1, y.property.2⟩
    obtain ⟨δ, hδ⟩ := hs xC yC (γ.map jYC.continuous)
    let δY : Path x y := (δ.map eV.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl)
    refine ⟨δY, hrefh' _ _ _ _ ?_⟩
    have hmap : (δY.map (inc (Y ∩ V) Y inter_subset_left).continuous).map jYC.continuous =
        δ.map (inc (C ∩ V) C inter_subset_left).continuous :=
      Path.ext (funext fun _ => Subtype.ext rfl)
    rw [hmap]; exact hδ
  exact ⟨fun _ => hInv1,
    fun _ => ⟨hInv2 .bottom (hC_inv.2.1 (by decide)).1, hInv2 .top (hC_inv.2.1 (by decide)).2⟩,
    fun _ => ⟨hInv3 .bottom (hC_inv.2.2.1 (by decide)).1, hInv3 .top (hC_inv.2.2.1 (by decide)).2⟩,
    fun h => by omega, fun h => by omega⟩

end Poincare4D.H1.Handle.I4C
