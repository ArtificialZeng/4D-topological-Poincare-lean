import I3AInv2Helpers
import H1I2CoreTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# H1 Improvement 3 — Unconditional Proof of L5 (`TwoHandleInv2PreservationLeaf U`)

Proves that any single `.attach` or `.subtract` 2-handle (`k = 2`, placement `.interior` or
`.mixed s`) with precompact open support `O` preserves `InvUpTo 2 n` (`Inv1` and `Inv2`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3A
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Path-connectedness of 2-handle core domains, attaching arcs, and 3-disk cocores -/

private def disk2Unit (θ : ℝ) : Disk 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

private theorem disk2Unit_continuous : Continuous disk2Unit :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])

private theorem disk2Unit_norm (θ : ℝ) : ‖disk2Unit θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [disk2Unit, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private theorem disk2Unit_fc (θ : ℝ) : fc (disk2Unit θ) = Real.cos θ := by simp [fc, disk2Unit]

private theorem exists_angle_disk2 {x : Disk 2} (hx : x ∈ sphere (0 : Disk 2) 1) :
    ∃ θ : ℝ, disk2Unit θ = x ∧ (0 ≤ fc x → θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hnorm : ‖x‖ = 1 := by simpa [mem_sphere_iff_norm] using hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h1 := congrArg (fun r => r ^ 2) hnorm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hy_abs : |x 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x 0)]
  have hy_lo : -1 ≤ x 1 := (abs_le.mp hy_abs).1
  have hy_hi : x 1 ≤ 1 := (abs_le.mp hy_abs).2
  have hsqrt : Real.sqrt (1 - x 1 ^ 2) = |x 0| := by
    rw [show 1 - x 1 ^ 2 = x 0 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hx0 : 0 ≤ x 0
  · refine ⟨Real.arcsin (x 1), ?_, fun _ => Real.arcsin_mem_Icc (x 1)⟩
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i
    · change Real.cos (Real.arcsin (x 1)) = x 0; rw [Real.cos_arcsin, hsqrt, abs_of_nonneg hx0]
    · change Real.sin (Real.arcsin (x 1)) = x 1; exact Real.sin_arcsin hy_lo hy_hi
  · push Not at hx0
    refine ⟨Real.pi - Real.arcsin (x 1), ?_, fun hfc => False.elim (not_le_of_gt hx0 (by simpa [fc] using hfc))⟩
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i
    · change Real.cos (Real.pi - Real.arcsin (x 1)) = x 0
      rw [Real.cos_pi_sub, Real.cos_arcsin, hsqrt, abs_of_neg hx0, neg_neg]
    · change Real.sin (Real.pi - Real.arcsin (x 1)) = x 1
      rw [Real.sin_pi_sub, Real.sin_arcsin hy_lo hy_hi]

private theorem isPathConnected_attachArc_two {p : Placement} {k : ℕ}
    (hp : p = .interior ∨ ∃ s, p = .mixed s) (hk : k = 2) : IsPathConnected (attachArc p k) := by
  subst hk; rcases hp with rfl | ⟨s, rfl⟩
  · have hEq : disk2Unit '' univ = attachArc .interior 2 := by
      ext x; constructor
      · rintro ⟨θ, _, rfl⟩; simp [attachArc, mem_sphere_iff_norm, disk2Unit_norm]
      · intro hx; obtain ⟨θ, hθ, _⟩ := exists_angle_disk2 hx; exact ⟨θ, mem_univ _, hθ⟩
    rw [← hEq]; exact (convex_univ.isPathConnected univ_nonempty).image disk2Unit_continuous
  · have hEq : disk2Unit '' Icc (-(Real.pi / 2)) (Real.pi / 2) = attachArc (.mixed s) 2 := by
      ext x; constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨by simp [mem_sphere_iff_norm, disk2Unit_norm],
          by change 0 ≤ fc (disk2Unit θ); rw [disk2Unit_fc]; exact Real.cos_nonneg_of_mem_Icc hθ⟩
      · rintro ⟨hx, hfc⟩; obtain ⟨θ, hθ, hmem⟩ := exists_angle_disk2 hx; exact ⟨θ, hmem hfc, hθ⟩
    rw [← hEq]
    exact ((convex_Icc _ _).isPathConnected ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).image
      disk2Unit_continuous

private theorem isPathConnected_coreDom_two {p : Placement} {k : ℕ}
    (hp : p = .interior ∨ ∃ s, p = .mixed s) (hk : k = 2) : IsPathConnected (coreDom p k) := by
  subst hk; rcases hp with rfl | ⟨s, rfl⟩
  · exact (convex_closedBall (0 : Disk 2) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩
  · have hconv : Convex ℝ {x : Disk 2 | 0 ≤ fc x} := fun x hx y hy a b ha hb _ => by
      change 0 ≤ (a • x + b • y) ⟨0, by omega⟩; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact ((convex_closedBall (0 : Disk 2) 1).inter hconv).isPathConnected
      ⟨0, mem_closedBall_self zero_le_one, by simp [fc]⟩

private theorem isPathConnected_coreFace_mixed (s : Side) {k : ℕ} (hk : k = 2) :
    IsPathConnected (coreFace (.mixed s) k) := by
  subst hk
  have hconv : Convex ℝ {x : Disk 2 | fc x = 0} := fun x hx y hy a b _ _ _ => by
    change (a • x + b • y) ⟨0, by omega⟩ = 0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show x ⟨0, by omega⟩ = 0 from hx, show y ⟨0, by omega⟩ = 0 from hy]; ring
  exact ((convex_closedBall (0 : Disk 2) 1).inter hconv).isPathConnected
    ⟨0, mem_closedBall_self zero_le_one, by simp [fc]⟩

theorem isPathConnected_sphere_CD {k : ℕ} (hk : k = 2) : IsPathConnected (sphere (0 : CD k) 1) := by
  subst hk
  let e0 : Disk 2 := disk2Unit 0
  have he0 : ‖e0‖ = 1 := disk2Unit_norm 0
  have hbase : (e0, (0 : ℝ)) ∈ sphere (0 : CD 2) 1 := by
    simp [mem_sphere_iff_norm, Prod.norm_def, he0]
  refine ⟨(e0, 0), hbase, ?_⟩
  intro q hq
  have hqnorm : max ‖q.1‖ ‖q.2‖ = 1 := by simpa [mem_sphere_iff_norm, Prod.norm_def] using hq
  have hq1 : ‖q.1‖ ≤ 1 := le_max_left _ _ |>.trans_eq hqnorm
  have hq2 : ‖q.2‖ ≤ 1 := le_max_right _ _ |>.trans_eq hqnorm
  have hsph2 := isPathConnected_attachArc_two (p := .interior) (Or.inl rfl) rfl
  have hjoin_vert (x : Disk 2) (hx : ‖x‖ = 1) (r : ℝ) (hr : ‖r‖ ≤ 1) :
      JoinedIn (sphere (0 : CD 2) 1) (x, 0) (x, r) := by
    refine ⟨⟨⟨fun t => (x, (t : ℝ) * r), continuous_const.prodMk (continuous_subtype_val.mul continuous_const)⟩,
      by simp, by simp⟩, fun t => ?_⟩
    change (x, (t : ℝ) * r) ∈ sphere (0 : CD 2) 1
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, hx]
    have htr : ‖(t : ℝ) * r‖ ≤ 1 := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact (mul_le_mul t.2.2 hr (norm_nonneg r) zero_le_one).trans (by norm_num)
    exact max_eq_left htr
  rcases max_choice ‖q.1‖ ‖q.2‖ with h1 | h2
  · have hx1 : ‖q.1‖ = 1 := h1.symm.trans hqnorm
    have hsph : JoinedIn (sphere (0 : Disk 2) 1) e0 q.1 :=
      hsph2.joinedIn e0 (by change ‖e0 - 0‖ = 1; simpa using he0)
        q.1 (by change ‖q.1 - 0‖ = 1; simpa using hx1)
    have h0 : JoinedIn (sphere (0 : CD 2) 1) (e0, 0) (q.1, 0) :=
      (hsph.map (continuous_id.prodMk continuous_const).continuousOn).mono (by
        rintro _ ⟨x, hx, rfl⟩
        change (x, (0 : ℝ)) ∈ sphere (0 : CD 2) 1
        rw [mem_sphere_zero_iff_norm, Prod.norm_def, mem_sphere_zero_iff_norm.mp hx]; simp)
    exact h0.trans (hjoin_vert q.1 hx1 q.2 hq2)
  · have hr1 : ‖q.2‖ = 1 := h2.symm.trans hqnorm
    have hhoriz : JoinedIn (sphere (0 : CD 2) 1) (e0, q.2) (q.1, q.2) := by
      refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) • e0 + (t : ℝ) • q.1, q.2),
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)).prodMk continuous_const⟩,
        by simp, by simp⟩, fun t => ?_⟩
      change ((1 - (t : ℝ)) • e0 + (t : ℝ) • q.1, q.2) ∈ sphere (0 : CD 2) 1
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, hr1]
      have hle : ‖(1 - (t : ℝ)) • e0 + (t : ℝ) • q.1‖ ≤ 1 := by
        calc ‖(1 - (t : ℝ)) • e0 + (t : ℝ) • q.1‖
            ≤ ‖(1 - (t : ℝ)) • e0‖ + ‖(t : ℝ) • q.1‖ := norm_add_le _ _
          _ = (1 - (t : ℝ)) * ‖e0‖ + (t : ℝ) * ‖q.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1]
          _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by nlinarith [t.2.1, he0, hq1]
          _ = 1 := by ring
      exact max_eq_right hle
    exact (hjoin_vert e0 he0 q.2 hr1.le).trans hhoriz

/-! ## Unconditional proof of L5 for `.attach` and `.subtract` -/

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem interiorStratum_disjoint_side (s : Side) :
    Disjoint (interiorStratum U) (sideSet U s) := by
  rw [Set.disjoint_left]; intro w hint hside
  cases s with
  | bottom => exact hint (Or.inl hside)
  | top => exact hint (Or.inr hside)

theorem sideSet_disjoint_of_ne {s₁ s₂ : Side} (hne : s₁ ≠ s₂) :
    Disjoint (sideSet U s₁) (sideSet U s₂) := by
  rw [Set.disjoint_left]; intro w h1 h2
  cases s₁ <;> cases s₂
  · exact hne rfl
  · rcases h1 with ⟨p, hp⟩; rcases h2 with ⟨u, hu⟩
    have h := congrArg (fun z : W U => (z.val.2 : ℝ)) (hp.trans hu.symm)
    change (0 : ℝ) = 1 at h; norm_num at h
  · rcases h1 with ⟨u, hu⟩; rcases h2 with ⟨p, hp⟩
    have h := congrArg (fun z : W U => (z.val.2 : ℝ)) (hu.trans hp.symm)
    change (1 : ℝ) = 0 at h; norm_num at h
  · exact hne rfl

theorem inv2_attach_twoHandle {n : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    (hX : IsClosed X) (S : HandleSiteR2 X N .attach) (h2 : IsI3TwoHandle S)
    (O : Set (W U)) (Res : HandleResultR2 X N .attach (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) : InvUpTo 2 n Res.tail := by
  have hInv1 : Inv1 X := hInv.1 (by omega)
  have hInv2 : Inv2 X := hInv.2.1 (by omega)
  have hk : S.k = 2 := h2.1
  have hp : S.placement = .interior ∨ ∃ s₀, S.placement = .mixed s₀ := h2.2
  have hUeq : (⋃ _ : Fin 1, S.disk) = S.disk := iUnion_const S.disk
  have hCeq : X ∪ ⋃ _ : Fin 1, S.disk = X ∪ S.disk := by rw [hUeq]
  apply invUpTo_two_core_to_tail n (fun _ : Fin 1 => S) O Res
  rw [hCeq, invUpTo_two_iff]
  have hdisk_pc : IsPathConnected S.disk :=
    (isPathConnected_coreDom_two hp hk).image S.smooth.continuous
  have hatt_pc : IsPathConnected (S.core '' attachArc S.placement S.k) :=
    (isPathConnected_attachArc_two hp hk).image S.smooth.continuous
  have hmeetX : S.disk ∩ X = S.core '' attachArc S.placement S.k := by
    ext w; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hwX⟩
      by_contra hna
      have hna' : x ∉ attachArc S.placement S.k := fun h => hna ⟨x, h, rfl⟩
      exact S.side ⟨x, ⟨hx, hna'⟩, rfl⟩ hwX
    · rintro ⟨x, hx, rfl⟩
      have hxd : x ∈ coreDom S.placement S.k := by
        cases hpl : S.placement <;> simp only [coreDom, attachArc, hpl] at hx ⊢
        · exact sphere_subset_closedBall hx
        · exact sphere_subset_closedBall hx
        · exact ⟨sphere_subset_closedBall hx.1, hx.2⟩
      exact ⟨⟨x, hxd, rfl⟩, hX.frontier_subset (S.attaching ⟨x, hx, rfl⟩)⟩
  obtain ⟨a₀, ha₀_att⟩ := hatt_pc.nonempty
  have ha₀X : a₀ ∈ X := (hmeetX ▸ ha₀_att).2
  have hreachX (y : (X ∪ S.disk : Set (W U))) : ∃ z : X, JoinedIn (X ∪ S.disk) y.val z.val := by
    rcases y.2 with hyX | hyD
    · exact ⟨⟨y.val, hyX⟩, JoinedIn.refl (Or.inl hyX)⟩
    · exact ⟨⟨a₀, ha₀X⟩, (hdisk_pc.joinedIn y.val hyD a₀ (hmeetX ▸ ha₀_att).1).mono subset_union_right⟩
  have hInv1C : Inv1 (X ∪ S.disk) := inv1_of_closed_reachable_subset hX subset_union_left hInv1 hreachX
  have : LocallyPathConnectedSpace X := neat_locallyPathConnected N
  have hDcomp : IsCompact S.disk := hUeq ▸ compact_coresR2 (fun _ : Fin 1 => S)
  have hEnd (s : Side) : EndComponents (sideSet U s) (X ∪ S.disk) := by
    have hEndX : EndComponents (sideSet U s) X := by cases s <;> [exact hInv2.1; exact hInv2.2]
    constructor
    · intro y
      obtain ⟨z, hz⟩ := hreachX y
      obtain ⟨x, hx⟩ := hEndX.1 z
      refine ⟨⟨⟨x.val.val, Or.inl x.val.2⟩, x.2⟩, ?_⟩
      exact (((joinedIn_iff_joined x.val.2 z.2).mpr hx).mono subset_union_left).trans hz.symm |>.joined_subtype
    · intro x y hxy
      have htoX (w : {z : (X ∪ S.disk : Set (W U)) | z.val ∈ sideSet U s}) :
          ∃ w' : {z : X | z.val ∈ sideSet U s}, JoinedIn ((X ∪ S.disk) ∩ sideSet U s) w.val.val w'.val.val := by
        rcases w.val.2 with hwX | hwD
        · exact ⟨⟨⟨w.val.val, hwX⟩, w.2⟩, JoinedIn.refl ⟨Or.inl hwX, w.2⟩⟩
        · rcases hp with hpi | ⟨s₀, hpm⟩
          · have hint : w.val.val ∈ interiorStratum U := by
              have hs := S.in_stratum; rw [hpi] at hs
              obtain ⟨u, hu, huw⟩ := hwD
              exact huw ▸ hs ⟨u, hpi ▸ hu, rfl⟩
            exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side s) hint w.2)
          · have hss : s₀ = s := by
              have hs := S.in_stratum; rw [hpm] at hs
              obtain ⟨u, hu, huw⟩ := hwD
              by_cases huf : u ∈ coreFace S.placement S.k
              · have hs0 : w.val.val ∈ sideSet U s₀ := huw ▸ hs.2 ⟨u, hpm ▸ huf, rfl⟩
                by_contra hne
                exact Set.disjoint_left.mp (sideSet_disjoint_of_ne hne) hs0 w.2
              · exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side s)
                  (huw ▸ hs.1 ⟨u, ⟨hpm ▸ hu, fun h => huf (hpm.symm ▸ h)⟩, rfl⟩) w.2)
            subst hss
            have hface_pc : IsPathConnected (S.core '' coreFace (.mixed s₀) S.k) :=
              (isPathConnected_coreFace_mixed s₀ hk).image S.smooth.continuous
            let e1 : Disk S.k := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
            have he1_norm : ‖e1‖ = 1 := by simp [e1]
            have he1_fc : fc e1 = 0 := by
              unfold fc; split_ifs with h0
              · simp [e1]
              · omega
            have he1_face : e1 ∈ coreFace (.mixed s₀) S.k :=
              ⟨by simp [he1_norm], he1_fc⟩
            have he1_att : e1 ∈ attachArc (.mixed s₀) S.k :=
              ⟨by simp [mem_sphere_iff_norm, he1_norm], le_of_eq he1_fc.symm⟩
            have hw_face : w.val.val ∈ S.core '' coreFace (.mixed s₀) S.k := by
              obtain ⟨u, hu, huw⟩ := hwD
              by_contra hnf
              have hnf' : u ∉ coreFace S.placement S.k := fun h => hnf ⟨u, hpm ▸ h, huw⟩
              have hs := S.in_stratum; rw [hpm] at hs
              exact Set.disjoint_left.mp (interiorStratum_disjoint_side s₀)
                (huw ▸ hs.1 ⟨u, ⟨hpm ▸ hu, fun h => hnf' (hpm.symm ▸ h)⟩, rfl⟩) w.2
            have hface_sub : S.core '' coreFace (.mixed s₀) S.k ⊆ (X ∪ S.disk) ∩ sideSet U s₀ := by
              rintro _ ⟨u, hu, rfl⟩
              have hs := S.in_stratum; rw [hpm] at hs
              have huc : u ∈ coreDom (.mixed s₀) S.k := ⟨hu.1, le_of_eq hu.2.symm⟩
              exact ⟨Or.inr ⟨u, hpm.symm ▸ huc, rfl⟩, hs.2 ⟨u, hu, rfl⟩⟩
            have he1_X : S.core e1 ∈ X :=
              hX.frontier_subset (S.attaching ⟨e1, hpm.symm ▸ he1_att, rfl⟩)
            have he1_S : S.core e1 ∈ sideSet U s₀ := (hface_sub ⟨e1, he1_face, rfl⟩).2
            refine ⟨⟨⟨S.core e1, he1_X⟩, he1_S⟩, ?_⟩
            exact (hface_pc.joinedIn w.val.val hw_face (S.core e1) ⟨e1, he1_face, rfl⟩).mono hface_sub
      obtain ⟨x', hx'⟩ := htoX x
      obtain ⟨y', hy'⟩ := htoX y
      have hxyC : JoinedIn (X ∪ S.disk) x'.val.val y'.val.val :=
        (hx'.mono inter_subset_left).symm.trans
          (((joinedIn_iff_joined x.val.2 y.val.2).mpr hxy).trans (hy'.mono inter_subset_left))
      have hxyX : JoinedIn X x'.val.val y'.val.val :=
        joinedIn_of_union_single_cell hX hDcomp.isClosed
          ⟨⟨a₀, ha₀X⟩, fun w hw => by
            have hwa : w ∈ S.core '' attachArc S.placement S.k := hmeetX ▸ hw
            exact (hatt_pc.joinedIn a₀ ha₀_att w hwa).mono (fun z hz => (hmeetX ▸ hz).2)⟩ hxyC
      have hxyS : JoinedIn (X ∩ sideSet U s) x'.val.val y'.val.val := by
        have hj := hEndX.2 x' y' ((joinedIn_iff_joined x'.val.2 y'.val.2).mp hxyX)
        obtain ⟨γ⟩ := hj
        exact ⟨γ.map (continuous_subtype_val.comp continuous_subtype_val),
          fun t => ⟨(γ t).val.2, (γ t).2⟩⟩
      have hfull : JoinedIn ((X ∪ S.disk) ∩ sideSet U s) x.val.val y.val.val :=
        hx'.trans ((hxyS.mono (inter_subset_inter_left _ subset_union_left)).trans hy'.symm)
      obtain ⟨γ, hγ⟩ := hfull
      exact ⟨⟨⟨fun t => ⟨⟨γ t, (hγ t).1⟩, (hγ t).2⟩,
        (γ.continuous.subtype_mk _).subtype_mk _⟩,
        Subtype.ext (Subtype.ext γ.source), Subtype.ext (Subtype.ext γ.target)⟩⟩
  exact ⟨hInv1C, hEnd .bottom, hEnd .top⟩

end Poincare4D.H1.Handle.I3A
