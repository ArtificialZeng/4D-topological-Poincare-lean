import H2PPocketRetract
/-! Path-detour lemma across the hemisphere boundary `K.hemiPocket` and preservation
of `Inv2` (end components) and `Inv3` (relative `π₁`) under pocket carving. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology
section PocketEnds
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
theorem detour_joined {R : OriginalRealization U} {A S : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (hPC : IsPathConnected (S ∩ K.hemiPocket))
    (x y : ↥(S \ K.openPocket))
    (hJ : Joined (inc (S \ K.openPocket) S sdiff_subset x) (inc (S \ K.openPocket) S sdiff_subset y)) :
    Joined x y := by
  classical
  let S' := S \ K.openPocket; obtain ⟨γ⟩ := hJ
  let Tset : Set unitInterval := {t : unitInterval | (γ t).val ∈ K.closedPocket}
  by_cases hT : Tset.Nonempty
  · have hT_comp : IsCompact Tset := isCompact_univ.of_isClosed_subset
      (K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp γ.continuous)) (subset_univ _)
    let Rset : Set ℝ := (Subtype.val : unitInterval → ℝ) '' Tset
    have hR_comp : IsCompact Rset := hT_comp.image continuous_subtype_val
    have hR_ne : Rset.Nonempty := hT.image _
    let a := sInf Rset; let b := sSup Rset
    have ha_mem : a ∈ Rset := hR_comp.sInf_mem hR_ne
    have hb_mem : b ∈ Rset := hR_comp.sSup_mem hR_ne
    obtain ⟨ta, hta_cp, hta_val⟩ := ha_mem; obtain ⟨tb, htb_cp, htb_val⟩ := hb_mem
    have hU_open : IsOpen {t : unitInterval | (γ t).val ∈ K.openPocket} :=
      K.open_isOpen.preimage (continuous_subtype_val.comp γ.continuous)
    have hta_nop : (γ ta).val ∉ K.openPocket := fun hop => by
      have h0 : (0 : ℝ) < a := lt_of_le_of_ne (by rw [← hta_val]; exact ta.property.1) fun h0eq => by
        have hta0 : ta = 0 := Subtype.ext (hta_val.trans h0eq.symm)
        rw [hta0] at hop; rw [show (γ 0).val = x.val from congrArg (Subtype.val : S → W U) γ.source] at hop
        exact x.property.2 hop
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open ta hop
      let a' := max (0 : ℝ) (a - δ / 2)
      have ha'_lt : a' < a := max_lt h0 (by linarith)
      let ta' : unitInterval := ⟨a', le_max_left _ _, ha'_lt.le.trans (by rw [← hta_val]; exact ta.property.2)⟩
      have hdist : dist ta' ta < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, hta_val, abs_of_neg (sub_neg.2 ha'_lt)]
        have : a - δ / 2 ≤ a' := le_max_right _ _; linarith
      have hmem' : a' ∈ Rset := ⟨ta', K.open_sub_closed (hball hdist), rfl⟩
      exact not_le_of_gt ha'_lt (csInf_le hR_comp.bddBelow hmem')
    have htb_nop : (γ tb).val ∉ K.openPocket := fun hop => by
      have h1 : b < (1 : ℝ) := lt_of_le_of_ne (by rw [← htb_val]; exact tb.property.2) fun h1eq => by
        have htb1 : tb = 1 := Subtype.ext (htb_val.trans h1eq)
        rw [htb1] at hop; rw [show (γ 1).val = y.val from congrArg (Subtype.val : S → W U) γ.target] at hop
        exact y.property.2 hop
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open tb hop
      let b' := min (1 : ℝ) (b + δ / 2)
      have hb'_gt : b < b' := lt_min h1 (by linarith)
      let tb' : unitInterval := ⟨b', (by rw [← htb_val]; exact tb.property.1 : 0 ≤ b).trans hb'_gt.le, min_le_left _ _⟩
      have hdist : dist tb' tb < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, htb_val, abs_of_pos (sub_pos.2 hb'_gt)]
        have : b' ≤ b + δ / 2 := min_le_right _ _; linarith
      have hmem' : b' ∈ Rset := ⟨tb', K.open_sub_closed (hball hdist), rfl⟩
      exact not_le_of_gt hb'_gt (le_csSup hR_comp.bddAbove hmem')
    have hza_hemi : (γ ta).val ∈ S ∩ K.hemiPocket := ⟨(γ ta).property, K.hemi_eq_diff ▸ ⟨hta_cp, hta_nop⟩⟩
    have hzb_hemi : (γ tb).val ∈ S ∩ K.hemiPocket := ⟨(γ tb).property, K.hemi_eq_diff ▸ ⟨htb_cp, htb_nop⟩⟩
    let za : S' := ⟨(γ ta).val, (γ ta).property, hta_nop⟩
    let zb : S' := ⟨(γ tb).val, (γ tb).property, htb_nop⟩
    have ha0_le : 0 ≤ a := by rw [← hta_val]; exact ta.property.1
    have ha1_le : a ≤ 1 := by rw [← hta_val]; exact ta.property.2
    have hb0_le : 0 ≤ b := by rw [← htb_val]; exact tb.property.1
    have hb1_le : b ≤ 1 := by rw [← htb_val]; exact tb.property.2
    have hJ1 : Joined x za := by
      let tpre : unitInterval → unitInterval := fun u => ⟨(u : ℝ) * a,
        mul_nonneg u.property.1 ha0_le, (mul_le_of_le_one_left ha0_le u.property.2).trans ha1_le⟩
      have htpre_cont : Continuous tpre := (continuous_subtype_val.mul continuous_const).subtype_mk fun u =>
        ⟨mul_nonneg u.property.1 ha0_le, (mul_le_of_le_one_left ha0_le u.property.2).trans ha1_le⟩
      have hmem_pre (u : unitInterval) : (γ (tpre u)).val ∈ S' := by
        refine ⟨(γ (tpre u)).property, fun hop => ?_⟩
        by_cases hu1 : (u : ℝ) = 1
        · have heq : tpre u = ta := Subtype.ext (by change (u : ℝ) * a = ta.val; rw [hu1, one_mul, hta_val])
          rw [heq] at hop; exact hta_nop hop
        · have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 hu1
          by_cases ha0 : a = 0
          · have heq : tpre u = ta := Subtype.ext (by change (u : ℝ) * a = ta.val; rw [hta_val, ha0, mul_zero])
            rw [heq] at hop; exact hta_nop hop
          · have ha_pos : 0 < a := lt_of_le_of_ne ha0_le (Ne.symm ha0)
            have hlt : (tpre u : ℝ) < a := mul_lt_of_lt_one_left ha_pos hu_lt
            exact not_le_of_gt hlt (csInf_le hR_comp.bddBelow ⟨tpre u, K.open_sub_closed hop, rfl⟩)
      exact ⟨{ toFun := fun u => ⟨(γ (tpre u)).val, hmem_pre u⟩
               continuous_toFun := (continuous_subtype_val.comp (γ.continuous.comp htpre_cont)).subtype_mk _
               source' := Subtype.ext (by
                 have h0 : tpre 0 = 0 := Subtype.ext (by change (0 : ℝ) * a = 0; ring)
                 change (γ (tpre 0)).val = x.val; rw [h0]; exact congrArg (Subtype.val : S → W U) γ.source)
               target' := Subtype.ext (by
                 have h1 : tpre 1 = ta := Subtype.ext (by change (1 : ℝ) * a = ta.val; rw [one_mul, hta_val])
                 change (γ (tpre 1)).val = (γ ta).val; rw [h1]) }⟩
    have hJ2 : Joined za zb := by
      obtain ⟨δ, hδ⟩ := hPC.joinedIn _ hza_hemi _ hzb_hemi
      exact ⟨{ toFun := fun u => ⟨δ u, (hδ u).1, (K.hemi_eq_diff.symm ▸ (hδ u).2).2⟩
               continuous_toFun := δ.continuous.subtype_mk _
               source' := Subtype.ext δ.source
               target' := Subtype.ext δ.target }⟩
    have hJ3 : Joined zb y := by
      let tsuf : unitInterval → unitInterval := fun u => ⟨(1 - (u : ℝ)) * b + (u : ℝ),
        add_nonneg (mul_nonneg (sub_nonneg.2 u.property.2) hb0_le) u.property.1,
        by nlinarith [u.property.1, u.property.2, hb1_le]⟩
      have htsuf_cont : Continuous tsuf :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val).subtype_mk fun u =>
          ⟨add_nonneg (mul_nonneg (sub_nonneg.2 u.property.2) hb0_le) u.property.1,
           by change (1 - (u : ℝ)) * b + (u : ℝ) ≤ 1; nlinarith [u.property.1, u.property.2, hb1_le]⟩
      have hmem_suf (u : unitInterval) : (γ (tsuf u)).val ∈ S' := by
        refine ⟨(γ (tsuf u)).property, fun hop => ?_⟩
        by_cases hu0 : (u : ℝ) = 0
        · have heq : tsuf u = tb := Subtype.ext (by change (1 - (u : ℝ)) * b + (u : ℝ) = tb.val; rw [hu0, htb_val]; ring)
          rw [heq] at hop; exact htb_nop hop
        · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hu0)
          by_cases hb1 : b = 1
          · have heq : tsuf u = tb := Subtype.ext (by change (1 - (u : ℝ)) * b + (u : ℝ) = tb.val; rw [htb_val, hb1]; ring)
            rw [heq] at hop; exact htb_nop hop
          · have hb_lt : b < 1 := lt_of_le_of_ne hb1_le hb1
            have hgt : b < (tsuf u : ℝ) := by change b < (1 - (u : ℝ)) * b + (u : ℝ); nlinarith
            exact not_le_of_gt hgt (le_csSup hR_comp.bddAbove ⟨tsuf u, K.open_sub_closed hop, rfl⟩)
      exact ⟨{ toFun := fun u => ⟨(γ (tsuf u)).val, hmem_suf u⟩
               continuous_toFun := (continuous_subtype_val.comp (γ.continuous.comp htsuf_cont)).subtype_mk _
               source' := Subtype.ext (by
                 have h0 : tsuf 0 = tb := Subtype.ext (by change (1 - (0 : ℝ)) * b + (0 : ℝ) = tb.val; rw [htb_val]; ring)
                 change (γ (tsuf 0)).val = (γ tb).val; rw [h0])
               target' := Subtype.ext (by
                 have h1 : tsuf 1 = 1 := Subtype.ext (by change (1 - (1 : ℝ)) * b + (1 : ℝ) = 1; ring)
                 change (γ (tsuf 1)).val = y.val; rw [h1]; exact congrArg (Subtype.val : S → W U) γ.target) }⟩
    exact (hJ1.trans hJ2).trans hJ3
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    have hmem (u : unitInterval) : (γ u).val ∈ S' :=
      ⟨(γ u).property, fun hop => Set.eq_empty_iff_forall_notMem.1 hT u (K.open_sub_closed hop)⟩
    exact ⟨{ toFun := fun u => ⟨(γ u).val, hmem u⟩
             continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
             source' := Subtype.ext (congrArg (Subtype.val : S → W U) γ.source)
             target' := Subtype.ext (congrArg (Subtype.val : S → W U) γ.target) }⟩

private theorem hemi_inter_side_pathConnected {R : OriginalRealization U} {A : Set (W U)}
    {s : H1.Handle.Side} {lo hi : ℕ} (K : PocketInTail R A s lo hi) :
    IsPathConnected ((A ∩ sideSet U s) ∩ K.hemiPocket) := by
  let : PathConnectedSpace EqSphere3 := eqSphere3_pathConnected
  let f : EqSphere3 → W U := fun y =>
    (K.embHomeo ⟨(y.val, 0), ⟨by change ‖y.val‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1; rw [show ‖y.val‖ = 1 from y.property]; norm_num,
      le_rfl⟩⟩).val
  have hf_cont : Continuous f := continuous_subtype_val.comp
    (K.embHomeo.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  have himg : f '' univ = (A ∩ sideSet U s) ∩ K.hemiPocket := Set.ext fun x => by
    simp only [image_univ, mem_range, mem_inter_iff]
    constructor
    · rintro ⟨y, rfl⟩
      let q : Half5 := ⟨(y.val, 0), ⟨by change ‖y.val‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1; rw [show ‖y.val‖ = 1 from y.property]; norm_num, le_rfl⟩⟩
      have hH : (K.embHomeo q).val ∈ K.hemiPocket := (K.emb_hemi_iff q).2
        ⟨by change ‖y.val‖ ^ 2 + (0 : ℝ) ^ 2 = 1; rw [show ‖y.val‖ = 1 from y.property]; norm_num, le_rfl⟩
      exact ⟨⟨interior_subset (K.in_interior (K.embHomeo q).property), (K.emb_side_iff q).2 rfl⟩, hH⟩
    · rintro ⟨⟨_, hxS⟩, hxH⟩
      let q := K.embHomeo.symm ⟨x, K.hemi_sub_closed hxH⟩
      have hqx : (K.embHomeo q).val = x := congrArg Subtype.val (K.embHomeo.apply_symm_apply ⟨x, K.hemi_sub_closed hxH⟩)
      have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqx.symm ▸ hxH)
      have hq0 : q.val.2 = 0 := (K.emb_side_iff q).1 (hqx.symm ▸ hxS)
      have hnorm1 : ‖q.val.1‖ = 1 := by
        have hsq : ‖q.val.1‖ ^ 2 = 1 := by have := hqH.1; rw [hq0] at this; linarith
        nlinarith [norm_nonneg q.val.1]
      refine ⟨⟨q.val.1, hnorm1⟩, ?_⟩
      let q' : Half5 := ⟨(q.val.1, 0), ⟨by change ‖q.val.1‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1; rw [hnorm1]; norm_num, le_rfl⟩⟩
      change (K.embHomeo q').val = x
      rw [show q' = q from Subtype.ext (Prod.ext rfl hq0.symm)]; exact hqx
  rw [← himg]; exact isPathConnected_univ.image hf_cont

private def endSub_homeo {X : Type*} [TopologicalSpace X] (A V : Set X) :
    {w : A | w.val ∈ V} ≃ₜ ↥(A ∩ V) where
  toFun u := ⟨u.val.val, u.val.property, u.property⟩
  invFun v := ⟨⟨v.val, v.property.1⟩, v.property.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)

theorem pocket_inv2 {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h2 : H1.Inv2 A) : H1.Inv2 (A \ K.openPocket) := by
  let A' := A \ K.openPocket
  have hHA_eq : A ∩ K.hemiPocket = K.hemiPocket :=
    inter_eq_self_of_subset_right (K.hemi_sub_closed.trans (K.in_interior.trans interior_subset))
  let : ContractibleSpace K.hemiPocket := hemiPocket_contractible K
  have hPCA : IsPathConnected (A ∩ K.hemiPocket) := by
    rw [hHA_eq]; exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  let : ContractibleSpace Half5 := half5_contractible
  have hCP_pc : PathConnectedSpace K.closedPocket := K.embHomeo.surjective.pathConnectedSpace K.embHomeo.continuous
  have sameSide : H1.EndComponents (sideSet U s) A → H1.EndComponents (sideSet U s) A' := by
    rintro ⟨hsurj, hinj⟩; refine ⟨fun y => ?_, fun x₁ x₂ hJ => ?_⟩
    · obtain ⟨x₀, hx₀J⟩ := hsurj (inc A' A sdiff_subset y)
      by_cases hop : x₀.val.val ∈ K.openPocket
      · let e0 : Euclidean4 := toLp 2 (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0)
        have he0 : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [e0]
        let qeq : Half5 := ⟨(e0, 0), ⟨by change ‖e0‖ ^ 2 + 0 ^ 2 ≤ 1; linarith, le_rfl⟩⟩
        let z := (K.embHomeo qeq).val
        have hzH : z ∈ K.hemiPocket := (K.emb_hemi_iff qeq).2 ⟨by change ‖e0‖ ^ 2 + 0 ^ 2 = 1; linarith, le_rfl⟩
        have hzS : z ∈ sideSet U s := (K.emb_side_iff qeq).2 rfl
        let zA' : A' := ⟨z, interior_subset (K.in_interior (K.embHomeo qeq).property), (K.hemi_eq_diff.symm ▸ hzH).2⟩
        obtain ⟨γcp⟩ := PathConnectedSpace.joined (K.embHomeo qeq) ⟨x₀.val.val, K.open_sub_closed hop⟩
        have hJz : Joined (inc A' A sdiff_subset zA') x₀.val :=
          ⟨γcp.map ((inc K.closedPocket A (K.in_interior.trans interior_subset)).continuous)⟩
        exact ⟨⟨zA', hzS⟩, detour_joined K hPCA zA' y (hJz.trans hx₀J)⟩
      · let x₀' : A' := ⟨x₀.val.val, x₀.val.property, hop⟩
        exact ⟨⟨x₀', x₀.property⟩, detour_joined K hPCA x₀' y hx₀J⟩
    · obtain ⟨γ₀⟩ := hinj ⟨inc A' A sdiff_subset x₁.val, x₁.property⟩ ⟨inc A' A sdiff_subset x₂.val, x₂.property⟩
        (by obtain ⟨γ⟩ := hJ; exact ⟨γ.map (inc A' A sdiff_subset).continuous⟩)
      let e1 := endSub_homeo A (sideSet U s)
      have heq_set : (A ∩ sideSet U s) \ K.openPocket = A' ∩ sideSet U s :=
        Set.ext fun z => ⟨fun ⟨⟨ha, hs⟩, hn⟩ => ⟨⟨ha, hn⟩, hs⟩, fun ⟨⟨ha, hn⟩, hs⟩ => ⟨⟨ha, hs⟩, hn⟩⟩
      let u₁ : ↥((A ∩ sideSet U s) \ K.openPocket) := ⟨x₁.val.val, ⟨x₁.val.property.1, x₁.property⟩, x₁.val.property.2⟩
      let u₂ : ↥((A ∩ sideSet U s) \ K.openPocket) := ⟨x₂.val.val, ⟨x₂.val.property.1, x₂.property⟩, x₂.val.property.2⟩
      obtain ⟨δ⟩ := detour_joined K (hemi_inter_side_pathConnected K) u₁ u₂ ⟨γ₀.map e1.continuous⟩
      exact ⟨{ toFun := fun t => ⟨⟨(δ t).val, (δ t).property.1.1, (δ t).property.2⟩, (δ t).property.1.2⟩
               continuous_toFun := (((continuous_subtype_val.comp δ.continuous).subtype_mk _).subtype_mk _)
               source' := Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥((A ∩ sideSet U s) \ K.openPocket) → W U) δ.source))
               target' := Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥((A ∩ sideSet U s) \ K.openPocket) → W U) δ.target)) }⟩
  have oppSide : H1.EndComponents (sideSet U (otherSide s)) A → H1.EndComponents (sideSet U (otherSide s)) A' := by
    rintro ⟨hsurj, hinj⟩; refine ⟨fun y => ?_, fun x₁ x₂ hJ => ?_⟩
    · obtain ⟨x₀, hx₀J⟩ := hsurj (inc A' A sdiff_subset y)
      have hnop : x₀.val.val ∉ K.openPocket := fun hop =>
        disjoint_left.1 K.off_otherSide (K.open_sub_closed hop) x₀.property
      let x₀' : A' := ⟨x₀.val.val, x₀.val.property, hnop⟩
      exact ⟨⟨x₀', x₀.property⟩, detour_joined K hPCA x₀' y hx₀J⟩
    · obtain ⟨γ₀⟩ := hinj ⟨inc A' A sdiff_subset x₁.val, x₁.property⟩ ⟨inc A' A sdiff_subset x₂.val, x₂.property⟩
        (by obtain ⟨γ⟩ := hJ; exact ⟨γ.map (inc A' A sdiff_subset).continuous⟩)
      exact ⟨{ toFun := fun t => ⟨⟨(γ₀ t).val.val, (γ₀ t).val.property,
                 fun hop => disjoint_left.1 K.off_otherSide (K.open_sub_closed hop) (γ₀ t).property⟩, (γ₀ t).property⟩
               continuous_toFun := ((((continuous_subtype_val.comp continuous_subtype_val).comp γ₀.continuous).subtype_mk _).subtype_mk _)
               source' := Subtype.ext (Subtype.ext (congrArg (fun v => v.val.val) γ₀.source))
               target' := Subtype.ext (Subtype.ext (congrArg (fun v => v.val.val) γ₀.target)) }⟩
  cases s
  · exact ⟨sameSide h2.1, oppSide h2.2⟩
  · exact ⟨oppSide h2.1, sameSide h2.2⟩

private def negateIoo (ε : ℝ) : Ioo (-ε) ε ≃ₜ Ioo (-ε) ε where
  toFun t := ⟨-(t : ℝ), ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
  invFun t := ⟨-(t : ℝ), ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
  left_inv t := Subtype.ext (neg_neg _); right_inv t := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

private def emptyCutBandLocal {X : Type} [TopologicalSpace X] (A : Set X) : B1X.CutBand A (∅ : Set X) where
  ε := 1; pos := one_pos; region := ∅; open_region := isOpen_empty
  chart := { toFun := fun x => x.1.property.elim, invFun := fun x => x.property.elim
             left_inv := fun x => x.1.property.elim, right_inv := fun x => x.property.elim
             continuous_toFun := continuous_iff_continuousAt.2 fun x => x.1.property.elim
             continuous_invFun := continuous_iff_continuousAt.2 fun x => x.property.elim }
  zero := fun x _ => x.property.elim; side := fun x => x.1.property.elim

theorem pocket_inv3 {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A)
    (hF_comp : IsCompact (frontier A)) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h2 : H1.Inv2 A) (h5 : H1.Inv5 A) : H1.Inv3 (A \ K.openPocket) := by
  let A' := A \ K.openPocket
  have hA'_closed : IsClosed A' := hA.inter K.open_isOpen.isClosed_compl
  have hEq := H1.neatLevelTarget_holds U A' K.neatNew
  obtain ⟨ε, hε, G, hG, _, eG, hzG, hlG⟩ :=
    B1X.neat_level_open_product K.neatNew (hEq ▸ K.frontier_eq ▸ (hF_comp.union K.hemi_isCompact)) isOpen_univ (subset_univ _)
  let tG := (Homeomorph.setCongr hEq).prodCongr (negateIoo ε)
  let B : B1X.CutBand A' (frontier A') :=
    { ε := ε, pos := hε, region := G, open_region := hG, chart := tG.trans eG
      zero := fun x h0 => by
        change (eG ((Homeomorph.setCongr hEq) x, negateIoo ε ⟨0, h0⟩)).val = x.val
        rw [show negateIoo ε ⟨0, h0⟩ = ⟨0, h0⟩ from Subtype.ext neg_zero]; exact hzG _ h0
      side := fun p => by
        change (eG (tG p)).val ∈ A' ↔ (p.2 : ℝ) ≤ 0; rw [K.neatNew.eq]
        change K.neatNew.c ≤ K.neatNew.ρ (eG (tG p)).val ↔ (p.2 : ℝ) ≤ 0; rw [hlG]
        change K.neatNew.c ≤ K.neatNew.c + (-(p.2 : ℝ)) ↔ (p.2 : ℝ) ≤ 0
        exact ⟨fun h => by linarith, fun h => by linarith⟩ }
  let : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (W U) :=
    (CappedBoundary.cappedOpen U).isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let : SimplyConnectedSpace (W U) := R.simply_connected
  have hA'_sc : ∀ z : A', Subsingleton (FundamentalGroup A' z) :=
    B1X.subsingleton_shell_of_bands hA'_closed (fun _ hx => Or.inl hx) B (emptyCutBandLocal A')
      (by simp [emptyCutBandLocal]) (pocket_inv5 K h5) (fun x => x.property.elim) (fun _ => inferInstance)
  have hthin := B1X.thin_paths_of_based_groups hA'_sc
  have h2' := pocket_inv2 K h2
  have relOf (V : Set (W U)) (hEC : H1.EndComponents V A') :
      RelativePi1Zero (A' ∩ V) A' inter_subset_left := fun x y γ => by
    obtain ⟨δ₀⟩ := hEC.2 ⟨inc _ A' inter_subset_left x, x.property.2⟩
      ⟨inc _ A' inter_subset_left y, y.property.2⟩ ⟨γ⟩
    let δ : Path x y :=
      { toFun := fun t => ⟨(δ₀ t).val.val, (δ₀ t).val.property, (δ₀ t).property⟩
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).comp δ₀.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun u => u.val.val) δ₀.source)
        target' := Subtype.ext (congrArg (fun u => u.val.val) δ₀.target) }
    exact ⟨δ, Quotient.exact ((hthin _ _).elim (Path.Homotopic.Quotient.mk γ)
      (Path.Homotopic.Quotient.mk (δ.map (inc _ A' inter_subset_left).continuous)))⟩
  exact ⟨relOf _ h2'.1, relOf _ h2'.2⟩

end PocketEnds
end Poincare4D.H2N
