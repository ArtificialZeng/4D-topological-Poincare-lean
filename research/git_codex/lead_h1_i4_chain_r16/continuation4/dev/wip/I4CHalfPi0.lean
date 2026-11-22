import I4CHalfArc
import I4CTunnelBand

/-! `frontierSide` component decrease & `FrontierComponentsMeetSide` under single `.half` 1-handles (`I4CHalfPi0`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private lemma cc_equiv_of_retract {T A : Set (W U)} (hAT : A ⊆ T) (H : C(unitInterval × T, T))
    (h0 : ∀ z : T, H (0, z) = z) (h1 : ∀ z : T, (H (1, z)).val ∈ A)
    (hfix : ∀ t : unitInterval, ∀ z : T, z.val ∈ A → H (t, z) = z) :
    ConnectedComponents A ≃ ConnectedComponents T := by
  let i : C(A, T) := ⟨fun a => ⟨a.val, hAT a.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(T, A) := ⟨fun z => ⟨(H (1, z)).val, h1 z⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hri (a : A) : r (i a) = a := Subtype.ext (congrArg Subtype.val (hfix 1 (i a) a.property))
  have hir (z : T) : Joined z (i (r z)) :=
    ⟨⟨⟨fun u => H (u, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h0 z, Subtype.ext rfl⟩⟩
  exact ⟨ccMap i, ccMap r,
    fun c => by obtain ⟨a, rfl⟩ := cc_exists_mk c; change ConnectedComponents.mk (r (i a)) = _; rw [hri],
    fun c => by obtain ⟨z, rfl⟩ := cc_exists_mk c; exact ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq (pathComponent_subset_component z (hir z))).symm⟩

private lemma cc_equiv_of_diskAttachment {Z E : Type} [TopologicalSpace Z] [T2Space Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [SimplyConnectedSpace (sphere (0 : E) 1)]
    {Y : Set Z} [LocallyPathConnectedSpace Y] (hY : IsClosed Y) (f : E → Z) (hf : Continuous f)
    (hinj : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ Y) (hd : f '' ball 0 1 ⊆ Yᶜ) :
    ConnectedComponents Y ≃ ConnectedComponents (Y ∪ f '' closedBall 0 1 : Set Z) := by
  obtain ⟨hsurj, hrefj, _⟩ := diskAttachment_reflects hY f hf hinj hb hd
  let incY : C(Y, (Y ∪ f '' closedBall 0 1 : Set Z)) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
  refine Equiv.ofBijective (ccMap incY) ⟨fun c1 c2 h => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := cc_exists_mk c1; obtain ⟨y, rfl⟩ := cc_exists_mk c2
    have hcc := ConnectedComponents.coe_eq_coe.mp (by simpa using h : ConnectedComponents.mk (incY x) = ConnectedComponents.mk (incY y))
    -- Use `hsurj` + `hrefj` directly via clopen separation of `connectedComponent x`? Wait: `pathComponent_eq_connectedComponent`!
    by_contra hne
    have hcompD := (isCompact_closedBall (0 : E) 1).image hf
    let U1 : Set Y := connectedComponent x
    have hsplit : ∃ S1 : Set (Y ∪ f '' closedBall 0 1 : Set Z), IsClopen S1 ∧ incY x ∈ S1 ∧ incY y ∉ S1 := by
      by_cases hmeet : ((Subtype.val '' U1) ∩ (f '' sphere 0 1)).Nonempty
      · obtain ⟨_, ⟨a, ha, rfl⟩, ⟨q, hq, hqw⟩⟩ := hmeet
        let S1 : Set (Y ∪ f '' closedBall 0 1 : Set Z) := {z | z.val ∈ (Subtype.val '' U1) ∪ f '' closedBall 0 1}
        have hS1c : S1ᶜ = {z | z.val ∈ Subtype.val '' U1ᶜ} := by
          ext z; constructor
          · intro hz; rcases z.property with hzY | hzD
            · exact ⟨⟨z.val, hzY⟩, fun hc => hz (Or.inl ⟨_, hc, rfl⟩), rfl⟩
            · exact False.elim (hz (Or.inr hzD))
          · rintro ⟨b, hb', hbz⟩ (⟨a', ha', ha'z⟩ | ⟨q', hq', hq'z⟩)
            · exact hb' (Subtype.ext (ha'z.trans hbz.symm) ▸ ha')
            · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq') with h1 | hlt
              · let gS : C(sphere (0 : E) 1, Y) := ⟨fun t => ⟨f t.val, hb ⟨t.val, t.property, rfl⟩⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩
                have hj := (PathConnectedSpace.joined (⟨q, hq⟩ : sphere (0 : E) 1) ⟨q', mem_sphere_zero_iff_norm.mpr h1⟩).map gS.continuous
                have hq1 : gS ⟨q, hq⟩ = a := Subtype.ext hqw
                have hq2 : gS ⟨q', mem_sphere_zero_iff_norm.mpr h1⟩ = b := Subtype.ext (hq'z.trans hbz.symm)
                rw [hq1, hq2] at hj
                exact hb' (show b ∈ connectedComponent x by rw [connectedComponent_eq ha]; exact pathComponent_subset_component a hj)
              · exact hd ⟨q', mem_ball_zero_iff.mpr hlt, hq'z.trans hbz.symm⟩ b.property
        refine ⟨S1, ⟨((hY.isClosedMap_subtype_val _ isClosed_connectedComponent).union hcompD.isClosed).preimage continuous_subtype_val,
          isClosed_compl_iff.mp (by rw [hS1c]; exact (hY.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl).preimage continuous_subtype_val)⟩,
          Or.inl ⟨x, mem_connectedComponent, rfl⟩, fun hv => (hS1c.symm.subset ⟨y, fun hvu => hne (connectedComponent_eq hvu), rfl⟩) hv⟩
      · let S1 : Set (Y ∪ f '' closedBall 0 1 : Set Z) := {z | z.val ∈ Subtype.val '' U1}
        have hS1c : S1ᶜ = {z | z.val ∈ (f '' closedBall 0 1) ∪ Subtype.val '' U1ᶜ} := by
          ext z; constructor
          · intro hz; rcases z.property with hzY | hzD
            · exact Or.inr ⟨⟨z.val, hzY⟩, fun hc => hz ⟨_, hc, rfl⟩, rfl⟩
            · exact Or.inl hzD
          · rintro (⟨q', hq', hq'z⟩ | ⟨b, hb', hbz⟩) ⟨a', ha', ha'z⟩
            · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq') with h1 | hlt
              · exact hmeet ⟨z.val, ⟨a', ha', ha'z⟩, ⟨q', mem_sphere_zero_iff_norm.mpr h1, hq'z⟩⟩
              · exact hd ⟨q', mem_ball_zero_iff.mpr hlt, hq'z.trans ha'z.symm⟩ a'.property
            · exact hb' (Subtype.ext (ha'z.trans hbz.symm) ▸ ha')
        refine ⟨S1, ⟨(hY.isClosedMap_subtype_val _ isClosed_connectedComponent).preimage continuous_subtype_val,
          isClosed_compl_iff.mp (by rw [hS1c]; exact (hcompD.isClosed.union (hY.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl)).preimage continuous_subtype_val)⟩,
          ⟨x, mem_connectedComponent, rfl⟩, fun ⟨a', ha', ha'v⟩ => hne (connectedComponent_eq (Subtype.ext ha'v ▸ ha'))⟩
    obtain ⟨S1, hS1, hx1, hy1⟩ := hsplit
    exact hy1 ((isConnected_connectedComponent.isPreconnected.subset_isClopen hS1 ⟨incY x, mem_connectedComponent, hx1⟩) (hcc ▸ mem_connectedComponent))
  · obtain ⟨z, rfl⟩ := cc_exists_mk c; obtain ⟨y, hy⟩ := hsurj z
    exact ⟨ConnectedComponents.mk y, ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component _ hy))⟩

/-- For any single `.half s` `k = 1` subtraction, `π₀(frontierSide s Res.tail) ≃ π₀(frontierSide s X ∪ (S 0).disk)`. -/
theorem frontierSide_pi0_equiv_half_coreUnion {s : Side} {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O) :
    Nonempty (ConnectedComponents (frontierSide s Res.tail) ≃
      ConnectedComponents (frontierSide s X ∪ (S 0).disk : Set (W U))) := by
  let T := trace .subtract X Res.tail
  let Ts : Set (W U) := T ∩ sideSet U s
  let As : Set (W U) := frontierSide s X ∪ (S 0).disk
  let Bs : Set (W U) := frontierSide s Res.tail ∪ ((Res.cocore 0).set ∩ sideSet U s)
  have hstr : (S 0).disk ⊆ sideSet U s := by
    have h := (S 0).in_stratum; revert h; cases hp_eq : (S 0).placement <;> simp [hp_eq] at hp ⊢
    · subst hp; intro h; exact h
  have huS : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have hRetA := Res.retract_core; rw [huS] at hRetA
  have hRetB := Res.retract_cocore; rw [huC] at hRetB
  have hSideRet (A : Set (W U)) (hR : StratRetract U T A) :
      ConnectedComponents (A ∩ sideSet U s : Set (W U)) ≃ ConnectedComponents Ts := by
    obtain ⟨hAT, H, h0, hT, h1, hfix, hbot, htop⟩ := hR
    have hHs (t : unitInterval) (z : Ts) : H (t, ⟨z.val, z.property.1⟩) ∈ sideSet U s := by
      cases s with | bottom => exact hbot t ⟨z.val, z.property.1⟩ z.property.2 | top => exact htop t ⟨z.val, z.property.1⟩ z.property.2
    exact cc_equiv_of_retract (inter_subset_inter_left _ hAT)
      ⟨fun p => ⟨H (p.1, ⟨p.2.val, p.2.property.1⟩), hT p.1 _, hHs p.1 p.2⟩,
        (H.continuous.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _⟩
      (fun z => Subtype.ext (h0 ⟨z.val, z.property.1⟩))
      (fun z => ⟨h1 ⟨z.val, z.property.1⟩, hHs 1 z⟩)
      (fun t z hz => Subtype.ext (hfix t ⟨z.val, z.property.1⟩ hz.1))
  have hAs_eq : (frontier X ∪ (S 0).disk) ∩ sideSet U s = As := by
    ext w; simp only [As, frontierSide, mem_inter_iff, mem_union]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hf => Or.inl ⟨hf, h2⟩) Or.inr,
      fun h => h.elim (fun ⟨hf, hs⟩ => ⟨Or.inl hf, hs⟩) (fun hd => ⟨Or.inr hd, hstr hd⟩)⟩
  have hBs_eq : (frontier Res.tail ∪ (Res.cocore 0).set) ∩ sideSet U s = Bs := by
    ext w; simp only [Bs, frontierSide, mem_inter_iff, mem_union]; tauto
  let eA : ConnectedComponents As ≃ ConnectedComponents Ts :=
    (ConnectedComponents.congr (Homeomorph.setCongr hAs_eq.symm)).trans (hSideRet _ hRetA)
  let eB : ConnectedComponents Bs ≃ ConnectedComponents Ts :=
    (ConnectedComponents.congr (Homeomorph.setCongr hBs_eq.symm)).trans (hSideRet _ hRetB)
  obtain ⟨f, hf, hinj, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  let fFlat : Disk 3 → W U := fun v => f (v, 0)
  have hBs_flat : Bs = frontierSide s Res.tail ∪ fFlat '' closedBall (0 : Disk 3) 1 := by
    ext w; constructor
    · rintro (hfs | ⟨hd, hs⟩)
      · exact Or.inl hfs
      · obtain ⟨q, hq, rfl⟩ := hset ▸ hd
        obtain ⟨-, hq2⟩ := hsideRead q hq s hs
        exact Or.inr ⟨q.1, mem_closedBall_zero_iff.mpr (le_trans (le_max_left _ _) (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hq.1)),
          congrArg f (Prod.ext rfl hq2.symm)⟩
    · rintro (hfs | ⟨v, hv, rfl⟩)
      · exact Or.inl hfs
      · refine Or.inr ⟨hset.symm ▸ ⟨(v, 0), ⟨mem_closedBall_zero_iff.mpr ?_, le_rfl⟩, rfl⟩, hflatSide v hv⟩
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv
  let : LocallyPathConnectedSpace (frontierSide s Res.tail) := frontierSide_locallyPathConnected Res.neat s
  have : SimplyConnectedSpace (sphere (0 : Disk 3) 1) := simplyConnectedSpace_sphere_disk3
  have eF : ConnectedComponents (frontierSide s Res.tail) ≃ ConnectedComponents Bs :=
    (cc_equiv_of_diskAttachment (isClosed_frontier.inter (isClosed_sideSet_uncond s)) fFlat
      (hf.comp (continuous_id.prodMk continuous_const))
      (fun u hu v hv huv => congrArg Prod.fst (hinj
        ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]; exact mem_closedBall_zero_iff.mp hu), le_rfl⟩
        ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv), le_rfl⟩ huv))
      (by rintro _ ⟨v, hv, rfl⟩
          have hs : (v, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
            mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_sphere_zero_iff_norm.mp hv)
          exact ⟨hbF ⟨(v, 0), ⟨hs, sphere_subset_closedBall hs, le_rfl⟩, rfl⟩, hflatSide v (sphere_subset_closedBall hv)⟩)
      (by rintro _ ⟨v, hv, rfl⟩ hfs
          have hb' : (v, (0 : ℝ)) ∈ ball (0 : Disk 3 × ℝ) 1 :=
            mem_ball_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_ball_zero_iff.mp hv)
          exact hdY ⟨(v, 0), ⟨hb', ball_subset_closedBall hb', le_rfl⟩, rfl⟩ (Res.closed.frontier_subset hfs.1))).trans
      (ConnectedComponents.congr (Homeomorph.setCongr hBs_flat.symm))
  exact ⟨eF.trans (eB.trans eA.symm)⟩

/-- Merging two distinct components of `frontierSide s X` via a single `.half s` `k = 1` subtraction
STRICTLY decreases `Nat.card (ConnectedComponents (frontierSide s Y))`! -/
theorem frontierSide_card_lt_of_single_half_one_connect {s : Side} {X : Set (W U)} (N : NeatFrontier U X)
    (hKX : IsCompact (frontier X)) {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O) (hKY : IsCompact (frontier Res.tail))
    {a b : frontierSide s X} (hdiff : ConnectedComponents.mk a ≠ ConnectedComponents.mk b)
    (hjoin : Joined (⟨a.val, Or.inl a.property⟩ : (frontierSide s X ∪ (S 0).disk : Set (W U))) ⟨b.val, Or.inl b.property⟩) :
    Nat.card (ConnectedComponents (frontierSide s Res.tail)) < Nat.card (ConnectedComponents (frontierSide s X)) := by
  have : Finite (ConnectedComponents (frontierSide s X)) := frontierSide_finite_components N s hKX
  have : Finite (ConnectedComponents (frontierSide s Res.tail)) := frontierSide_finite_components Res.neat s hKY
  obtain ⟨e⟩ := frontierSide_pi0_equiv_half_coreUnion N hp hk Res
  rw [Nat.card_congr e]
  let As : Set (W U) := frontierSide s X ∪ (S 0).disk
  let incA : C(frontierSide s X, As) := ⟨fun w => ⟨w.val, Or.inl w.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hsurj : Surjective (ccMap incA) := fun c => by
    obtain ⟨z, rfl⟩ := cc_exists_mk c
    rcases z.property with hfs | ⟨v, hv, hfv⟩
    · exact ⟨ConnectedComponents.mk ⟨z.val, hfs⟩, rfl⟩
    · have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
      have hstr : (S 0).disk ⊆ sideSet U s := by
        have h := (S 0).in_stratum; revert h; cases hp_eq : (S 0).placement <;> simp [hp_eq] at hp ⊢
        · subst hp; intro h; exact h
      let e0 : Disk (S 0).k := PiLp.single 2 ⟨0, (S 0).one_le⟩ (1 : ℝ)
      have he0S : e0 ∈ sphere (0 : Disk (S 0).k) 1 := by simp [e0, PiLp.norm_single]
      have hatt : (S 0).core e0 ∈ frontierSide s X :=
        ⟨by have h := (S 0).attaching; rw [hp] at h; exact h ⟨e0, he0S, rfl⟩,
          hstr ⟨e0, hdom.symm ▸ sphere_subset_closedBall he0S, rfl⟩⟩
      let seg (t : unitInterval) : Disk (S 0).k := (1 - (t : ℝ)) • e0 + (t : ℝ) • v
      have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 :=
        convex_closedBall 0 1 (sphere_subset_closedBall he0S) (hdom ▸ hv)
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      have hj : Joined (incA ⟨(S 0).core e0, hatt⟩) z :=
        ⟨⟨⟨fun t => ⟨(S 0).core (seg t), Or.inr ⟨seg t, hdom.symm ▸ hseg t, rfl⟩⟩,
          ((S 0).smooth.continuous.comp (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
          Subtype.ext (by simp [seg, incA]), Subtype.ext (by simp [seg, hfv])⟩⟩
      exact ⟨ConnectedComponents.mk ⟨(S 0).core e0, hatt⟩,
        ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component _ hj))⟩
  have hnot_inj : ¬ Injective (ccMap incA) := fun hinj =>
    hdiff (hinj (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component _ hjoin))))
  have : Fintype (ConnectedComponents (frontierSide s X)) := Fintype.ofFinite _
  have : Finite (ConnectedComponents As) := Finite.of_surjective _ hsurj
  have : Fintype (ConnectedComponents As) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine lt_of_le_of_ne (Fintype.card_le_of_surjective _ hsurj) fun heq =>
    hnot_inj ((Fintype.bijective_iff_surjective_and_card (ccMap incA)).mpr ⟨hsurj, heq.symm⟩).1

/-- `FrontierComponentsMeetSide U s` is preserved by any single `.half s` `k = 1` subtraction. -/
theorem frontierComponentsMeetSide_of_single_half_one {s : Side} {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hF : FrontierComponentsMeetSide U s X) :
    FrontierComponentsMeetSide U s Res.tail := by
  let T := trace .subtract X Res.tail
  let A : Set (W U) := frontier X ∪ (S 0).disk
  let B : Set (W U) := frontier Res.tail ∪ (Res.cocore 0).set
  have huS : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have hRetA : StratRetract U T A := by dsimp only [T, A]; rw [← huS]; exact Res.retract_core
  have hRetB : StratRetract U T B := by dsimp only [T, B]; rw [← huC]; exact Res.retract_cocore
  obtain ⟨f, hf, hinj, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  have hB_eq : B = frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) := by
    change frontier Res.tail ∪ (Res.cocore 0).set = _; rw [hset]
  obtain ⟨Hsc, hHsc0, hHsc1, hHscfix⟩ :=
    half_cocore_strong_retract isClosed_frontier f hf hinj hbF (hdY.trans fun _ hw hf' => hw (Res.closed.frontier_subset hf'))
  let eB : B ≃ₜ (frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)) := Homeomorph.setCongr hB_eq
  let eFB : ConnectedComponents (frontier Res.tail) ≃ ConnectedComponents B :=
    (cc_equiv_of_retract subset_union_left Hsc hHsc0 hHsc1 hHscfix).trans (ConnectedComponents.congr eB.symm)
  -- `B` has every component meeting `sideSet U s`: follow `eB` -> `T` -> `A` -> `frontier X` -> `sideSet U s` -> `T` -> `B` -> `frontier Res.tail`!
  obtain ⟨hAT, HA, hA0, hAT', hA1, hAfix, hAbot, hAtop⟩ := hRetA
  obtain ⟨hBT, HB, hB0, hBT', hB1, hBfix, hBbot, hBtop⟩ := hRetB
  intro x hx
  let xT : T := ⟨x, Res.nested (Res.closed.frontier_subset hx), hx.2⟩
  have hxA_j : JoinedIn T x (HA (1, xT)) :=
    ⟨⟨⟨fun u => HA (u, xT), HA.continuous.comp (continuous_id.prodMk continuous_const)⟩, hA0 xT, rfl⟩, fun u => hAT' u xT⟩
  have hex_s : ∃ w : T, JoinedIn T x w.val ∧ w.val ∈ sideSet U s := by
    rcases hA1 xT with hfrX | hdisk
    · obtain ⟨y, hyc, -, hys⟩ := hF (HA (1, xT)) hfrX
      have hyT : y ∈ T := hAT (Or.inl (connectedComponentIn_subset _ _ hyc))
      let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
      rw [connectedComponentIn_eq_image hfrX] at hyc
      obtain ⟨z, hz, rfl⟩ := hyc
      obtain ⟨p⟩ := (connectedComponent_eq_iff_joined ⟨HA (1, xT), hfrX⟩ z).mp (connectedComponent_eq hz).symm
      exact ⟨⟨z.val, hyT⟩, hxA_j.trans ⟨p.map continuous_subtype_val, fun u => hAT (Or.inl (p u).property)⟩, hys⟩
    · have hstr : (S 0).disk ⊆ sideSet U s := by
        have h := (S 0).in_stratum; revert h; cases hp_eq : (S 0).placement <;> simp [hp_eq] at hp ⊢
        · subst hp; intro h; exact h
      exact ⟨⟨HA (1, xT), hAT (Or.inr hdisk)⟩, hxA_j, hstr hdisk⟩
  obtain ⟨w, hxw, hws⟩ := hex_s
  have hwB_s : HB (1, w) ∈ sideSet U s := by cases s with | bottom => exact hBbot 1 w hws | top => exact hBtop 1 w hws
  have hwB_j : JoinedIn T x (HB (1, w)) := hxw.trans
    ⟨⟨⟨fun u => HB (u, w), HB.continuous.comp (continuous_id.prodMk continuous_const)⟩, hB0 w, rfl⟩, fun u => hBT' u w⟩
  -- Project `hwB_j` into `B` via `HB (1, -)` and then into `frontier Res.tail` via `Hsc (1, -)`
  obtain ⟨pT, hpT⟩ := hwB_j
  let pB : Path (⟨x, Or.inl hx⟩ : B) ⟨HB (1, w), hB1 w⟩ :=
    ⟨⟨fun u => ⟨HB (1, ⟨pT u, hpT u⟩), hB1 _⟩,
      (HB.continuous.comp (continuous_const.prodMk (pT.continuous.subtype_mk hpT))).subtype_mk _⟩,
      Subtype.ext (by change HB (1, ⟨pT 0, _⟩) = x; rw [show (⟨pT 0, hpT 0⟩ : T) = xT from Subtype.ext pT.source]; exact hBfix 1 xT (Or.inl hx)),
      Subtype.ext (by change HB (1, ⟨pT 1, _⟩) = HB (1, w); rw [show (⟨pT 1, hpT 1⟩ : T) = ⟨HB (1, w), hBT' 1 w⟩ from Subtype.ext pT.target]; exact hBfix 1 _ (hB1 w))⟩
  -- If `HB (1, w) ∈ frontier Res.tail`, done; else it lies in `(Res.cocore 0).set`, connect along cocore to rim `f (e0, 0) ∈ frontierSide s Res.tail`!
  have htarget_fr : ∃ y : frontier Res.tail, Joined (⟨x, Or.inl hx⟩ : B) ⟨y.val, Or.inl y.property⟩ ∧ y.val ∈ sideSet U s := by
    rcases hB1 w with hfrY | hcoc
    · exact ⟨⟨HB (1, w), hfrY⟩, ⟨pB⟩, hwB_s⟩
    · obtain ⟨q, hq, hfq⟩ := hset ▸ hcoc
      let e0 : Disk 3 := PiLp.single 2 ⟨0, by decide⟩ (1 : ℝ)
      have he0S : e0 ∈ sphere (0 : Disk 3) 1 := by simp [e0, PiLp.norm_single]
      have he0_sph : (e0, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
        mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg e0)]; exact mem_sphere_zero_iff_norm.mp he0S)
      have hrim_fr : f (e0, 0) ∈ frontier Res.tail := hbF ⟨(e0, 0), ⟨he0_sph, sphere_subset_closedBall he0_sph, le_rfl⟩, rfl⟩
      have hrim_s : f (e0, 0) ∈ sideSet U s := hflatSide e0 (sphere_subset_closedBall he0S)
      have hconv : Convex ℝ (closedBall (0 : Disk 3 × ℝ) 1 ∩ {z | 0 ≤ z.2}) :=
        (convex_closedBall _ _).inter (convex_halfSpace_ge (LinearMap.snd ℝ (Disk 3) ℝ).isLinear 0)
      let seg (t : unitInterval) : Disk 3 × ℝ := (1 - (t : ℝ)) • q + (t : ℝ) • (e0, 0)
      have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 ∩ {z | 0 ≤ z.2} :=
        hconv hq ⟨sphere_subset_closedBall he0_sph, le_rfl⟩ (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      let pC : Path (⟨HB (1, w), hB1 w⟩ : B) ⟨f (e0, 0), Or.inl hrim_fr⟩ :=
        ⟨⟨fun t => ⟨f (seg t), Or.inr (hset.symm ▸ ⟨seg t, hseg t, rfl⟩)⟩,
          (hf.comp (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
          Subtype.ext (by simp [seg, hfq]), Subtype.ext (by simp [seg])⟩
      exact ⟨⟨f (e0, 0), hrim_fr⟩, ⟨pB.trans pC⟩, hrim_s⟩
  obtain ⟨y, ⟨pxy⟩, hys⟩ := htarget_fr
  let pF : Path (⟨x, hx⟩ : frontier Res.tail) y :=
    ⟨⟨fun u => ⟨(Hsc (1, eB (pxy u))).val, hHsc1 _⟩,
      (continuous_subtype_val.comp (Hsc.continuous.comp (continuous_const.prodMk (eB.continuous.comp pxy.continuous)))).subtype_mk _⟩,
      Subtype.ext (by change (Hsc (1, eB (pxy 0))).val = x; rw [pxy.source]; exact congrArg Subtype.val (hHscfix 1 _ hx)),
      Subtype.ext (by change (Hsc (1, eB (pxy 1))).val = y.val; rw [pxy.target]; exact congrArg Subtype.val (hHscfix 1 _ y.property))⟩
  exact ⟨y.val, (connectedComponentIn_eq_image hx).mpr ⟨y, pathComponent_subset_component _ ⟨pF⟩, rfl⟩,
    Res.closed.frontier_subset y.property, hys⟩

end Poincare4D.H1.Handle.I4C