import I4CDiskReflect
import I4CRepairR22
import H1NeatPiece

/-!
# Frontier component bijection under single interior subtraction (`I4CFrontierPi0`)

Proves UNCONDITIONALLY:
- `frontier_locallyPathConnected`, `frontier_finite_components`
- `isolatedFrontierComps`, `isolatedFrontierComps_eq_empty_iff`, `isoCount`, `isoCount_eq_zero_iff`
- `frontier_pi0_equiv_coreUnion`: `π₀(frontier Res.tail) ≃ π₀(frontier X ∪ (S 0).disk)`
  preserving the side-meeting predicate on `sideSet U s` for ANY `j = 1`, `.interior`, `k ∈ {1, 2}`.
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

/-- Continuous map induced on `ConnectedComponents`. -/
def ccMap {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : C(α, β)) :
    ConnectedComponents α → ConnectedComponents β :=
  Quotient.lift (fun a => ConnectedComponents.mk (f a)) fun a _ hab =>
    ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq (f.continuous.mapsTo_connectedComponent a (hab.symm ▸ mem_connectedComponent)))

lemma cc_exists_mk {α : Type*} [TopologicalSpace α] (c : ConnectedComponents α) :
    ∃ a : α, ConnectedComponents.mk a = c := Quot.exists_rep c

@[simp] lemma ccMap_mk {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : C(α, β)) (a : α) :
    ccMap f (ConnectedComponents.mk a) = ConnectedComponents.mk (f a) := rfl

/-- Every neat frontier is locally path-connected (it is a smooth 4-manifold with boundary). -/
theorem frontier_locallyPathConnected {X : Set (W U)} (N : NeatFrontier U X) :
    LocallyPathConnectedSpace (frontier X) := by
  obtain ⟨Q⟩ := neatPieceTarget_of_level (fun _ N => neat_frontier_eq N) X N
  let : ChartedSpace (EuclideanHalfSpace 4) (frontier X) := Q.charts
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) (frontier X)

/-- A compact neat frontier has finitely many connected components. -/
theorem frontier_finite_components {X : Set (W U)} (N : NeatFrontier U X)
    (hK : IsCompact (frontier X)) : Finite (ConnectedComponents (frontier X)) := by
  let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
  let : CompactSpace (frontier X) := isCompact_iff_compactSpace.mp hK
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : frontier X => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  refine Finite.of_surjective (fun x : s => ConnectedComponents.mk x.val) fun c => ?_
  obtain ⟨y, rfl⟩ := cc_exists_mk c
  have hy := hs (mem_univ y); simp only [mem_iUnion] at hy
  obtain ⟨x, hx, hyx⟩ := hy
  exact ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hyx)⟩

/-- Connected components of `frontier X` that do NOT meet `sideSet U s`. -/
def isolatedFrontierComps (s : Side) (X : Set (W U)) : Set (ConnectedComponents (frontier X)) :=
  {c | ∀ x : frontier X, ConnectedComponents.mk x = c → x.val ∉ sideSet U s}

/-- `isolatedFrontierComps s X` is empty iff `FrontierComponentsMeetSide U s X`. -/
theorem isolatedFrontierComps_eq_empty_iff {s : Side} {X : Set (W U)} (hX : IsClosed X) :
    isolatedFrontierComps s X = ∅ ↔ FrontierComponentsMeetSide U s X := by
  constructor
  · intro he x hx
    by_contra hne
    have hmem : ConnectedComponents.mk (⟨x, hx⟩ : frontier X) ∈ isolatedFrontierComps s X := by
      intro y hy hys
      have hcc : y ∈ connectedComponent (⟨x, hx⟩ : frontier X) := by
        have := ConnectedComponents.coe_eq_coe.mp hy
        rw [← this]; exact mem_connectedComponent
      have hyin : y.val ∈ connectedComponentIn (frontier X) x := by
        rw [connectedComponentIn_eq_image hx]; exact ⟨y, hcc, rfl⟩
      exact hne ⟨y.val, hyin, hX.frontier_subset y.property, hys⟩
    rw [he] at hmem; exact hmem
  · intro hF; ext c; simp only [mem_empty_iff_false, iff_false]
    intro hc
    obtain ⟨x, rfl⟩ := cc_exists_mk c
    obtain ⟨y, hyc, -, hys⟩ := hF x.val x.property
    rw [connectedComponentIn_eq_image x.property] at hyc
    obtain ⟨z, hz, rfl⟩ := hyc
    exact hc z (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hz).symm) hys

/-- Finite count of isolated frontier components (disjoint from `sideSet U s`). -/
def isoCount (s : Side) (X : Set (W U)) : ℕ := Nat.card (isolatedFrontierComps s X)

theorem isoCount_eq_zero_iff {s : Side} {X : Set (W U)} (N : NeatFrontier U X)
    (hK : IsCompact (frontier X)) :
    isoCount s X = 0 ↔ FrontierComponentsMeetSide U s X := by
  have : Finite (ConnectedComponents (frontier X)) := frontier_finite_components N hK
  have : Finite (isolatedFrontierComps s X) := Subtype.finite
  rw [isoCount, Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.mpr inferInstance),
    isEmpty_coe_sort, isolatedFrontierComps_eq_empty_iff (neat_isClosed N)]

private lemma connectedComponents_equiv_of_stratRetract {T A : Set (W U)}
    (hRet : StratRetract U T A) (s : Side) :
    ∃ e : ConnectedComponents A ≃ ConnectedComponents T,
      ∀ c : ConnectedComponents A,
        (∃ a : A, ConnectedComponents.mk a = c ∧ a.val ∈ sideSet U s) ↔
        (∃ t : T, ConnectedComponents.mk t = e c ∧ t.val ∈ sideSet U s) := by
  obtain ⟨hAT, H, h0, hT, h1, hfix, hbot, htop⟩ := hRet
  let i : C(A, T) := ⟨fun a => ⟨a.val, hAT a.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(T, A) := ⟨fun t => ⟨H (1, t), h1 t⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hri (a : A) : r (i a) = a := Subtype.ext (hfix 1 (i a) a.property)
  have hir_join (t : T) : Joined t (i (r t)) :=
    ⟨⟨⟨fun u => ⟨H (u, t), hT u t⟩, (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext (h0 t), rfl⟩⟩
  let f : ConnectedComponents A → ConnectedComponents T := ccMap i
  let g : ConnectedComponents T → ConnectedComponents A := ccMap r
  have hgf : LeftInverse g f := fun c => by
    obtain ⟨a, rfl⟩ := cc_exists_mk c
    change ConnectedComponents.mk (r (i a)) = ConnectedComponents.mk a; rw [hri]
  have hfg : RightInverse g f := fun c => by
    obtain ⟨t, rfl⟩ := cc_exists_mk c
    change ConnectedComponents.mk (i (r t)) = ConnectedComponents.mk t
    exact ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq (pathComponent_subset_component t (hir_join t))).symm
  refine ⟨⟨f, g, hgf, hfg⟩, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl, has⟩; exact ⟨i a, (ccMap_mk i a).symm, has⟩
  · rintro ⟨t, ht, hts⟩
    refine ⟨r t, ?_, ?_⟩
    · have h1 := congrArg g ht
      dsimp only [Equiv.coe_fn_mk] at h1
      rw [hgf] at h1
      exact h1
    · cases s with | bottom => exact hbot 1 t hts | top => exact htop 1 t hts

/-- For ANY single (`j = 1`) interior subtracted handle (`k ∈ {1, 2}`), `π₀(frontier Res.tail)` is
bijective with `π₀(frontier X ∪ (S 0).disk)` preserving the side-meeting predicate on `sideSet U s`. -/
theorem frontier_pi0_equiv_coreUnion (s : Side) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O) :
    ∃ e : ConnectedComponents (frontier Res.tail) ≃ ConnectedComponents (frontier X ∪ (S 0).disk : Set (W U)),
      ∀ c : ConnectedComponents (frontier Res.tail),
        (∃ y : frontier Res.tail, ConnectedComponents.mk y = c ∧ y.val ∈ sideSet U s) ↔
        (∃ a : (frontier X ∪ (S 0).disk : Set (W U)), ConnectedComponents.mk a = e c ∧ a.val ∈ sideSet U s) := by
  let T := trace .subtract X Res.tail
  let A : Set (W U) := frontier X ∪ (S 0).disk
  let B : Set (W U) := frontier Res.tail ∪ (Res.cocore 0).set
  have huS : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have hRetA : StratRetract U T A := by dsimp only [T, A]; rw [← huS]; exact Res.retract_core
  have hRetB : StratRetract U T B := by dsimp only [T, B]; rw [← huC]; exact Res.retract_cocore
  obtain ⟨eA, heA⟩ := connectedComponents_equiv_of_stratRetract hRetA s
  obtain ⟨eB, heB⟩ := connectedComponents_equiv_of_stratRetract hRetB s
  let c := Res.cocore 0
  have hdom : cocoreDom (S 0).placement (S 0).k = closedBall (0 : CD (S 0).k) 1 := by rw [hp]; rfl
  have hB_eq : B = frontier Res.tail ∪ c.map '' closedBall 0 1 := by
    change frontier Res.tail ∪ c.map '' cocoreDom (S 0).placement (S 0).k = _; rw [hdom]
  have hb : c.map '' sphere 0 1 ⊆ frontier Res.tail := fun w ⟨v, hv, hvw⟩ =>
    c.boundary ⟨v, ⟨hv, hdom.symm ▸ sphere_subset_closedBall hv⟩, hvw⟩
  have hd : c.map '' ball 0 1 ⊆ (frontier Res.tail)ᶜ := fun w ⟨v, hv, hvw⟩ hw =>
    (c.inside ⟨v, ⟨hv, hdom.symm ▸ ball_subset_closedBall hv⟩, hvw⟩).2 hw
  let : LocallyPathConnectedSpace (frontier Res.tail) := frontier_locallyPathConnected Res.neat
  have : SimplyConnectedSpace (sphere (0 : CD (S 0).k) 1) :=
    simplyConnectedSpace_cdSphere (S 0).k (S 0).one_le (S 0).le_two
  obtain ⟨hsurj, _, _⟩ := diskAttachment_reflects isClosed_frontier c.map c.continuous
    (hdom ▸ c.injOn) hb hd
  let eK : (frontier Res.tail ∪ c.map '' closedBall 0 1 : Set (W U)) ≃ₜ B := Homeomorph.setCongr hB_eq.symm
  let incF : C(frontier Res.tail, B) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hmap_bij : Bijective (ccMap incF) := by
    constructor
    · intro c1 c2 h12
      obtain ⟨x, rfl⟩ := cc_exists_mk c1
      obtain ⟨y, rfl⟩ := cc_exists_mk c2
      have hcc := ConnectedComponents.coe_eq_coe.mp (by simpa using h12 : ConnectedComponents.mk (incF x) = ConnectedComponents.mk (incF y))
      apply ConnectedComponents.coe_eq_coe.mpr
      by_contra hne
      let U1 : Set (frontier Res.tail) := connectedComponent x
      have hB_split : ∃ S1 : Set B, IsClopen S1 ∧ incF x ∈ S1 ∧ incF y ∉ S1 := by
        have hcompD := (isCompact_closedBall (0 : CD (S 0).k) 1).image c.continuous
        by_cases hmeet : ((Subtype.val '' U1) ∩ (c.map '' sphere 0 1)).Nonempty
        · obtain ⟨w, ⟨a, ha, rfl⟩, ⟨q, hq, hqw⟩⟩ := hmeet
          let S1 : Set B := {z : B | z.val ∈ (Subtype.val '' U1) ∪ c.map '' closedBall 0 1}
          have hS1c : S1ᶜ = {z : B | z.val ∈ Subtype.val '' U1ᶜ} := by
            ext z; constructor
            · intro hz; rcases hB_eq.subset z.property with hzF | hzD
              · exact ⟨⟨z.val, hzF⟩, fun hc => hz (Or.inl ⟨_, hc, rfl⟩), rfl⟩
              · exact False.elim (hz (Or.inr hzD))
            · rintro ⟨b, hb', hbz⟩ (⟨a', ha', ha'z⟩ | ⟨q', hq', hq'z⟩)
              · exact hb' (Subtype.ext (ha'z.trans hbz.symm) ▸ ha')
              · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq') with h1 | hlt
                · let gS : C(sphere (0 : CD (S 0).k) 1, frontier Res.tail) :=
                    ⟨fun t => ⟨c.map t.val, hb ⟨t.val, t.property, rfl⟩⟩, (c.continuous.comp continuous_subtype_val).subtype_mk _⟩
                  have hj := (PathConnectedSpace.joined (⟨q, hq⟩ : sphere _ 1) ⟨q', mem_sphere_zero_iff_norm.mpr h1⟩).map gS.continuous
                  have hq_eq : gS ⟨q, hq⟩ = a := Subtype.ext hqw
                  have hq'_eq : gS ⟨q', mem_sphere_zero_iff_norm.mpr h1⟩ = b := Subtype.ext (hq'z.trans hbz.symm)
                  rw [hq_eq, hq'_eq] at hj
                  exact hb' (show b ∈ connectedComponent x by rw [connectedComponent_eq ha]; exact pathComponent_subset_component a hj)
                · exact hd ⟨q', mem_ball_zero_iff.mpr hlt, hq'z.trans hbz.symm⟩ b.property
          refine ⟨S1, ⟨((isClosed_frontier.isClosedMap_subtype_val _ isClosed_connectedComponent).union hcompD.isClosed).preimage continuous_subtype_val,
            isClosed_compl_iff.mp (by rw [hS1c]; exact (isClosed_frontier.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl).preimage continuous_subtype_val)⟩,
            Or.inl ⟨x, mem_connectedComponent, rfl⟩, fun hv => (hS1c.symm.subset ⟨y, fun hvu => hne (connectedComponent_eq hvu), rfl⟩) hv⟩
        · let S1 : Set B := {z : B | z.val ∈ Subtype.val '' U1}
          have hS1c : S1ᶜ = {z : B | z.val ∈ (c.map '' closedBall 0 1) ∪ Subtype.val '' U1ᶜ} := by
            ext z; constructor
            · intro hz; rcases hB_eq.subset z.property with hzF | hzD
              · exact Or.inr ⟨⟨z.val, hzF⟩, fun hc => hz ⟨_, hc, rfl⟩, rfl⟩
              · exact Or.inl hzD
            · rintro (⟨q', hq', hq'z⟩ | ⟨b, hb', hbz⟩) ⟨a', ha', ha'z⟩
              · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq') with h1 | hlt
                · exact hmeet ⟨z.val, ⟨a', ha', ha'z⟩, ⟨q', mem_sphere_zero_iff_norm.mpr h1, hq'z⟩⟩
                · exact hd ⟨q', mem_ball_zero_iff.mpr hlt, hq'z.trans ha'z.symm⟩ a'.property
              · exact hb' (Subtype.ext (ha'z.trans hbz.symm) ▸ ha')
          refine ⟨S1, ⟨(isClosed_frontier.isClosedMap_subtype_val _ isClosed_connectedComponent).preimage continuous_subtype_val,
            isClosed_compl_iff.mp (by rw [hS1c]; exact (hcompD.isClosed.union (isClosed_frontier.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl)).preimage continuous_subtype_val)⟩,
            ⟨x, mem_connectedComponent, rfl⟩, fun ⟨a', ha', ha'v⟩ => hne (connectedComponent_eq (Subtype.ext ha'v ▸ ha'))⟩
      obtain ⟨S1, hS1, hu1, hv1⟩ := hB_split
      have hsub := isConnected_connectedComponent.isPreconnected.subset_isClopen hS1 ⟨incF x, mem_connectedComponent, hu1⟩
      exact hv1 (hsub (hcc ▸ mem_connectedComponent))
    · intro cB
      obtain ⟨z, rfl⟩ := cc_exists_mk cB
      obtain ⟨y, hy⟩ := hsurj (eK.symm z)
      refine ⟨ConnectedComponents.mk y, ?_⟩
      rw [ccMap_mk]
      have hj : Joined (incF y) z := by
        obtain ⟨p⟩ := hy
        exact ⟨⟨⟨fun t => eK (p t), eK.continuous.comp p.continuous⟩,
          by change eK (p 0) = incF y; rw [p.source]; rfl,
          by change eK (p 1) = z; rw [p.target]; exact eK.apply_symm_apply z⟩⟩
      exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component (incF y) hj))
  let eF : ConnectedComponents (frontier Res.tail) ≃ ConnectedComponents B := Equiv.ofBijective _ hmap_bij
  refine ⟨eF.trans (eB.trans eA.symm), fun c0 => ?_⟩
  have hFB : (∃ y : frontier Res.tail, ConnectedComponents.mk y = c0 ∧ y.val ∈ sideSet U s) ↔
      (∃ b : B, ConnectedComponents.mk b = eF c0 ∧ b.val ∈ sideSet U s) := by
    constructor
    · rintro ⟨y, rfl, hys⟩; exact ⟨incF y, (ccMap_mk incF y).symm, hys⟩
    · rintro ⟨b, hb0, hbs⟩
      have hbF : b.val ∈ frontier Res.tail := by
        rcases b.property with hf | hc
        · exact hf
        · have hci : c.set ⊆ interiorStratum U :=
            (show ∀ (p : Placement) (f : CD (S 0).k → W U), p = .interior → CocoreStratum p f →
              f '' cocoreDom p (S 0).k ⊆ interiorStratum U by rintro _ f rfl h; exact h) _ _ hp c.in_stratum
          exact False.elim ((sideSet_disjoint_interiorStratum s).le_bot ⟨hbs, hci hc⟩)
      refine ⟨⟨b.val, hbF⟩, eF.injective ?_, hbs⟩
      change ccMap incF (ConnectedComponents.mk ⟨b.val, hbF⟩) = eF c0
      rw [ccMap_mk]; exact hb0
  rw [hFB, heB (eF c0)]
  have hA := heA (eA.symm (eB (eF c0)))
  rw [Equiv.apply_symm_apply] at hA
  exact hA.symm

end Poincare4D.H1.Handle.I4C
