import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Close_02a_GlobalSetupA14D

/-!
# AGY #72 — Frontier #2 M3 Closer Part 02: Zone Classification & Global Cap Transversality on Amendment A1 (`SwarmV5FinalM3Close_02_TransversalityA14D`)

Proves:
1. Exact 3-zone partition (`isOuter`, `isTube`, `isInner`) and `isFarOuter` neighborhood agreement
   (`discCoreMap4D D_cap =ᶠ[𝓝 x.1] discCoreMap4D U_disc`) for `SwarmV5FinalM3CloseSetup_A1`.
2. **Zero tube intersections** (`swarmV5FinalM3Close_no_tube_inter`): via `plan.V_pw`,
   `core_tube_inj`, `core_tube_disj_own_outer`, `core_tube_disj_own_inner`, `imgBall_avoid_other_U`,
   `imgBall_avoid_foreign_sym`, and `imgBall_avoid_other_g`.
3. Inner-cap stereographic bijection helpers (`innerSpherePt`, `innerSphereLift`, `_mem_inner`,
   `_right_inv`, `_left_inv`, `_core_eq`).
4. **M3.3 `cap_transverse`** (`swarmV5FinalM3Close_cap_transverse`) across all `(O, O)`, `(I, O)`,
   `(O, I)`, `(I, I)` hits.
5. **ALL 28/30 fields of `SwarmV5TubedCapsPackage m2.S3'`** (`swarmV5FinalM3Close_build_thinned28_A1`
   and unconditional `swarmV5FinalM3Close_exists_thinned28_A1`).

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ZonesAndTransversalityA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
  {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
  {m2 : SwarmV5FinalM2_A1 fb pre}

abbrev SwarmV5FinalM3CloseSetup_A1.ctr (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) : Euc 2 :=
  (S.dodge.ψ k b).symm h.1.2.1.1

abbrev SwarmV5FinalM3CloseSetup_A1.isOuter (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) : Prop :=
  ∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, (S.cap k b).ρ_exc h ≤ ‖x.1 - S.ctr k b h‖

abbrev SwarmV5FinalM3CloseSetup_A1.isTube (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) (x : ClosedD2) : Prop :=
  1 / 2 * (S.cap k b).ρ_exc h ≤ ‖x.1 - S.ctr k b h‖ ∧ ‖x.1 - S.ctr k b h‖ < (S.cap k b).ρ_exc h

abbrev SwarmV5FinalM3CloseSetup_A1.isInner (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) (x : ClosedD2) : Prop :=
  ‖x.1 - S.ctr k b h‖ < 1 / 2 * (S.cap k b).ρ_exc h

abbrev SwarmV5FinalM3CloseSetup_A1.isFarOuter (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) : Prop :=
  ∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, S.ρ_dodge k b h < ‖x.1 - h.1.2.1.1‖

abbrev SwarmV5FinalM3CloseSetup_A1.innerSpherePt (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) (x : ClosedD2) : SphereS2 :=
  swarmW12SphereFlipHomeo (S.plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h)) ((S.cap k b).flip_b h)
    (swarmW10StereoAtInv (S.plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h))
      ((S.cap k b).c_cap h • (x.1 - S.ctr k b h)))

lemma SwarmV5FinalM3CloseSetup_A1.zone_trichotomy (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    S.isOuter k b x ∨ (∃ h, S.isTube k b h x) ∨ (∃ h, S.isInner k b h x) := by
  by_cases ho : S.isOuter k b x
  · exact Or.inl ho
  · unfold isOuter at ho; push Not at ho; obtain ⟨h, hlt⟩ := ho
    by_cases ht : 1 / 2 * (S.cap k b).ρ_exc h ≤ ‖x.1 - S.ctr k b h‖
    · exact Or.inr (Or.inl ⟨h, ht, hlt⟩)
    · exact Or.inr (Or.inr ⟨h, not_le.mp ht⟩)

lemma SwarmV5FinalM3CloseSetup_A1.inner_unique (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {h₁ h₂ : swarmV5FinalM3HitsOnU_A1 m2 k b} {x : ClosedD2}
    (h1 : S.isInner k b h₁ x) (h2 : S.isInner k b h₂ x) : h₁ = h₂ := by
  by_contra hne
  exact Set.disjoint_left.mp ((S.cap k b).pw hne)
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [h1, (S.cap k b).ρ_pos h₁]))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [h2, (S.cap k b).ρ_pos h₂]))

lemma SwarmV5FinalM3CloseSetup_A1.inner_not_outer (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {h : swarmV5FinalM3HitsOnU_A1 m2 k b} {x : ClosedD2}
    (hi : S.isInner k b h x) (ho : S.isOuter k b x) : False := by
  linarith [hi, ho h, (S.cap k b).ρ_pos h]

lemma SwarmV5FinalM3CloseSetup_A1.farOuter_of_psi_far (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2}
    (hψ : ∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b,
      S.ρ_dodge k b h < ‖S.dodge.ψ k b x.1 - h.1.2.1.1‖) :
    S.isFarOuter k b x := fun h => by
  by_contra hle; push Not at hle
  by_cases hin : ∃ h' : swarmV5FinalM3HitsOnU_A1 m2 k b, ‖x.1 - h'.1.2.1.1‖ < S.ρ_dodge k b h'
  · obtain ⟨h', hh'⟩ := hin
    have hm := (S.ψ_maps_ball k b h' x.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hh')).1
    rw [Metric.mem_ball, dist_eq_norm] at hm; linarith [hψ h']
  · push Not at hin
    have hfix := (S.ψ_fix_outside k b x.1 hin).1
    have := hψ h; rw [hfix] at this; linarith

lemma SwarmV5FinalM3CloseSetup_A1.farOuter_exc_gt (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} (hf : S.isFarOuter k b x)
    (h : swarmV5FinalM3HitsOnU_A1 m2 k b) :
    (S.cap k b).ρ_exc h < ‖x.1 - S.ctr k b h‖ := by
  by_contra hle; push Not at hle
  have hm := S.exc_sub_dodge k b h (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle))
  rw [Metric.mem_ball, dist_eq_norm] at hm; linarith [hf h]

lemma SwarmV5FinalM3CloseSetup_A1.farOuter_psi_eq (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} (hf : S.isFarOuter k b x) :
    S.dodge.ψ k b x.1 = x.1 :=
  (S.ψ_fix_outside k b x.1 fun h => (hf h).le).1

lemma SwarmV5FinalM3CloseSetup_A1.farOuter_core_eq (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} (hf : S.isFarOuter k b x) :
    (S.cap k b).D_cap.core x = swarmV5FinalUCore fb k b x := by
  rw [(S.cap k b).core_outer x fun h => (S.farOuter_exc_gt hf h).le]
  congr 1; exact Subtype.ext (S.farOuter_psi_eq hf)

lemma SwarmV5FinalM3CloseSetup_A1.farOuter_coreMap_ev (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} (hf : S.isFarOuter k b x) (hx : ‖x.1‖ < 1) :
    discCoreMap4D (S.cap k b).D_cap =ᶠ[𝓝 x.1] discCoreMap4D (swarmV5FinalUDisc fb k b) := by
  classical
  let _ : Fintype (swarmV5FinalM3HitsOnU_A1 m2 k b) := (swarmV5FinalM3_A1_hits_on_U_finite m2 k b).fintype
  let B_cl : Set (Euc 2) := ⋃ h : swarmV5FinalM3HitsOnU_A1 m2 k b,
    Metric.closedBall h.1.2.1.1 (S.ρ_dodge k b h)
  have hBcl : IsClosed B_cl := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  have hnot : x.1 ∈ B_clᶜ := by
    intro hm; obtain ⟨h, hh⟩ := mem_iUnion.mp hm
    rw [Metric.mem_closedBall, dist_eq_norm] at hh; linarith [hf h]
  refine ((S.cap k b).coreMap_outer_ev x hx fun h => S.farOuter_exc_gt hf h).trans ?_
  filter_upwards [hBcl.isOpen_compl.mem_nhds hnot] with z hz
  have hzf : ∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, S.ρ_dodge k b h ≤ ‖z - h.1.2.1.1‖ := fun h => by
    by_contra hlt; push Not at hlt
    exact hz (mem_iUnion.mpr ⟨h, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)⟩)
  rw [(S.ψ_fix_outside k b z hzf).1]

lemma SwarmV5FinalM3CloseSetup_A1.innerSpherePt_inj (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) :
    Function.Injective (S.innerSpherePt k b h) := fun x₁ x₂ heq => by
  have h1 := congrArg (swarmV5FinalM3InnerCapInv
    (S.plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h)) ((S.cap k b).flip_b h) ((S.cap k b).c_cap h)) heq
  rw [swarmV5FinalM3_innerCap_left_inv _ _ ((S.cap k b).c_pos h),
      swarmV5FinalM3_innerCap_left_inv _ _ ((S.cap k b).c_pos h)] at h1
  exact Subtype.ext (sub_left_inj.mp h1)

lemma SwarmV5FinalM3CloseSetup_A1.innerSphere_lift (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b)
    {u : SphereS2} (hu : S.d_pole h.1.1 / 2 ≤ dist u (S.plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h))) :
    ∃ x : ClosedD2, S.isInner k b h x ∧ S.innerSpherePt k b h x = u := by
  let u_g := S.plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h)
  let fl := (S.cap k b).flip_b h
  let c := (S.cap k b).c_cap h
  let d := swarmV5FinalM3InnerCapInv u_g fl c u
  have hdp_pos : 0 < S.d_pole h.1.1 / 2 := half_pos (S.d_pole_pos h.1.1)
  have hsm : 2 / (c * (S.cap k b).ρ_exc h) < (S.d_pole h.1.1 / 2) / 2 :=
    ((S.cap k b).c_small h).trans_le ((S.ρ_loc_le h.1.1).trans (by linarith [S.d_pole_pos h.1.1]))
  have hd_lt : ‖d‖ < 1 / 2 * (S.cap k b).ρ_exc h :=
    swarmV5FinalM3_innerCapInv_norm_lt ((S.cap k b).c_pos h) ((S.cap k b).ρ_pos h) hdp_pos hsm hu
  have hx_mem : S.ctr k b h + d ∈ ClosedD2 := by
    have hb := (S.cap k b).in_half h (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm, add_sub_cancel_left]; linarith [(S.cap k b).ρ_pos h]))
    exact mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hb])
  refine ⟨⟨S.ctr k b h + d, hx_mem⟩, by change ‖S.ctr k b h + d - S.ctr k b h‖ < _; rwa [add_sub_cancel_left], ?_⟩
  have hne : u ≠ u_g := fun h => by rw [h, dist_self] at hu; linarith
  change swarmW12SphereFlipHomeo u_g fl
    (swarmW10StereoAtInv u_g (c • (S.ctr k b h + d - S.ctr k b h))) = u
  rw [add_sub_cancel_left]
  exact swarmV5FinalM3_innerCap_right_inv u_g fl ((S.cap k b).c_pos h) hne

lemma SwarmV5FinalM3CloseSetup_A1.hit_sigma_ne (_S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k l : fb.B.S3.S.κ} {b b' : Bool}
    {h : swarmV5FinalM3HitsOnU_A1 m2 k b} {h' : swarmV5FinalM3HitsOnU_A1 m2 l b'}
    (hne : (⟨(k, b), h⟩ : Σ p : fb.B.S3.S.κ × Bool, swarmV5FinalM3HitsOnU_A1 m2 p.1 p.2) ≠
      ⟨(l, b'), h'⟩) :
    (⟨h.1.1, swarmV5FinalM3HitUToW'_A1 h⟩ : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m) ≠
      ⟨h'.1.1, swarmV5FinalM3HitUToW'_A1 h'⟩ := fun he => by
  have hm : h.1.1 = h'.1.1 := congrArg Sigma.fst he
  have hkb : (k, b) = (l, b') :=
    congrArg (fun p : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m => p.2.1.1) he
  have hxy : h.1.2 = h'.1.2 :=
    congrArg (fun p : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m => p.2.1.2) he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
  exact hne (by congr 1; exact Subtype.ext (Prod.ext hm hxy))

/-- **Zero Tube Intersections (`swarmV5FinalM3Close_no_tube_inter`)**:
No point in any piping tube annulus `T(k, b, h)` meets any other point of any piped cap `(l, b')`. -/
theorem swarmV5FinalM3Close_no_tube_inter (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {h : swarmV5FinalM3HitsOnU_A1 m2 k b}
    {x y : ClosedD2} (hne : (k, b, x) ≠ (l, b', y))
    (htx : S.isTube k b h x) :
    (S.cap k b).D_cap.core x ≠ (S.cap l b').D_cap.core y := by
  have hx_mem : (S.cap k b).D_cap.core x ∈ (S.cap k b).imgBall h :=
    (S.cap k b).core_tube_mem h x htx.1 htx.2
  rcases S.zone_trichotomy l b' y with ho | ⟨h', ht'⟩ | ⟨h', hi'⟩
  · by_cases hkb : (k, b) = (l, b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      exact (S.cap k b).core_tube_disj_own_outer h x y htx.1 htx.2 ho
    · intro hEq; rw [(S.cap l b').core_outer y ho] at hEq
      exact Set.disjoint_left.mp ((S.cap k b).imgBall_avoid_other_U h l b' (Ne.symm hkb))
        hx_mem ⟨_, hEq.symm⟩
  · by_cases hsame : (⟨(k, b), h⟩ : Σ p : fb.B.S3.S.κ × Bool, swarmV5FinalM3HitsOnU_A1 m2 p.1 p.2) =
        ⟨(l, b'), h'⟩
    · cases hsame
      intro hEq
      have hxy : x = y := (S.cap k b).core_tube_inj h htx ht' hEq
      exact hne (by subst hxy; rfl)
    · intro hEq
      exact Set.disjoint_left.mp (S.plan.V_pw (S.hit_sigma_ne hsame))
        ((S.cap k b).imgBall_sub_V h hx_mem)
        ((S.cap l b').imgBall_sub_V h' (hEq ▸ (S.cap l b').core_tube_mem h' y ht'.1 ht'.2))
  · by_cases hsame : (⟨(k, b), h⟩ : Σ p : fb.B.S3.S.κ × Bool, swarmV5FinalM3HitsOnU_A1 m2 p.1 p.2) =
        ⟨(l, b'), h'⟩
    · cases hsame
      exact (S.cap k b).core_tube_disj_own_inner h x y htx.1 htx.2 hi'
    · intro hEq; rw [(S.cap l b').core_inner h' y hi'.le] at hEq
      by_cases hml : h'.1.1 = h.1.1
      · have hWne : (⟨((l, b'), h'.1.2), hml ▸ h'.2⟩ : swarmV5FinalM3HitsOnW'_A1 m2 h.1.1) ≠
            swarmV5FinalM3HitUToW'_A1 h := fun he =>
          hsame (by
            have hkb : (l, b') = (k, b) := congrArg (fun t => t.1.1) he
            have hxy : h'.1.2 = h.1.2 := congrArg (fun t => t.1.2) he
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
            exact congrArg (Sigma.mk (l, b')) (Subtype.ext (Prod.ext hml.symm hxy.symm)))
        have hmem_g : (S.cap k b).D_cap.core x ∈
            Set.range (S.plan.gSphere h.1.1 ⟨((l, b'), h'.1.2), hml ▸ h'.2⟩).core := by
          rw [Set.mem_range]; refine ⟨S.innerSpherePt l b' h' y, ?_⟩
          rw [S.plan.gSphere_core, hEq]
          have htr : ∀ (m : fb.B.S3.S.κ) (hm : m = h.1.1) (hu : swarmV5FinalM3HitsOnW'_A1 m2 m)
              (w : SphereS2), (m2.sym h.1.1).sphere.parallelPushoff (S.plan.vOff h.1.1 ⟨hu.1, hm ▸ hu.2⟩) w =
              (m2.sym m).sphere.parallelPushoff (S.plan.vOff m hu) w := by
            rintro m rfl hu w; rfl
          exact htr h'.1.1 hml (swarmV5FinalM3HitUToW'_A1 h') _
        exact Set.disjoint_left.mp ((S.cap k b).imgBall_avoid_other_g h _ hWne) hx_mem hmem_g
      · exact Set.disjoint_left.mp ((S.cap k b).imgBall_avoid_foreign_sym h h'.1.1 hml)
          hx_mem ⟨_, hEq.symm⟩

lemma swarmV5FinalM3Close_outer_outer_far (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hox : S.isOuter k b x) (hoy : S.isOuter l b' y)
    (hEq : (S.cap k b).D_cap.core x = (S.cap l b').D_cap.core y) :
    S.isFarOuter k b x ∧ ‖x.1‖ < 1 / 2 ∧ S.isFarOuter l b' y ∧ ‖y.1‖ < 1 / 2 ∧
      swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb l b' y := by
  rw [(S.cap k b).core_outer x hox, (S.cap l b').core_outer y hoy] at hEq
  let x' : ClosedD2 := ⟨S.dodge.ψ k b x.1, S.dodge.maps_closedD2 k b x⟩
  let y' : ClosedD2 := ⟨S.dodge.ψ l b' y.1, S.dodge.maps_closedD2 l b' y⟩
  have hne' : (k, b, x') ≠ (l, b', y') := fun he => by
    obtain ⟨rfl, hb⟩ := Prod.mk.inj he
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj hb
    exact hne (by congr 1; congr 1; exact Subtype.ext ((S.dodge.ψ k b).injective (congrArg Subtype.val hxy)))
  have hfx : S.isFarOuter k b x := S.farOuter_of_psi_far fun h => by
    by_contra hle; push Not at hle
    exact S.dodge_avoid_USeg k b h x' (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle))
      (swarmV5FinalM3_U_dp_mem_segSet fb hne' hEq)
  have hfy : S.isFarOuter l b' y := S.farOuter_of_psi_far fun h => by
    by_contra hle; push Not at hle
    exact S.dodge_avoid_USeg l b' h y' (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle))
      (swarmV5FinalM3_U_dp_mem_segSet fb hne'.symm hEq.symm)
  have hxx' : x' = x := Subtype.ext (S.farOuter_psi_eq hfx)
  have hyy' : y' = y := Subtype.ext (S.farOuter_psi_eq hfy)
  change swarmV5FinalUCore fb k b x' = swarmV5FinalUCore fb l b' y' at hEq
  rw [hxx', hyy'] at hEq
  obtain ⟨hx_lt, hy_lt⟩ := swarmV5FinalM3_U_inter_lt_half fb hne hEq
  exact ⟨hfx, hx_lt, hfy, hy_lt, hEq⟩

lemma swarmV5FinalM3Close_inner_outer_far (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {h : swarmV5FinalM3HitsOnU_A1 m2 k b}
    {x y : ClosedD2} (hix : S.isInner k b h x) (hoy : S.isOuter l b' y)
    (hEq : (S.cap k b).D_cap.core x = (S.cap l b').D_cap.core y) :
    S.isFarOuter l b' y ∧ ‖y.1‖ < 1 / 2 ∧
      (m2.sym h.1.1).sphere.parallelPushoff (S.plan.vOff h.1.1 (swarmV5FinalM3HitUToW'_A1 h))
        (S.innerSpherePt k b h x) = swarmV5FinalUCore fb l b' y := by
  rw [(S.cap k b).core_inner h x hix.le, (S.cap l b').core_outer y hoy] at hEq
  let y' : ClosedD2 := ⟨S.dodge.ψ l b' y.1, S.dodge.maps_closedD2 l b' y⟩
  obtain ⟨_, _, _, hpr, _, _, _⟩ := S.su_pair h.1.1 l b' (swarmV5FinalM3HitUToW'_A1 h)
  have hq := hpr ⟨(S.innerSpherePt k b h x, y'), hEq⟩
  have hfy : S.isFarOuter l b' y := S.farOuter_of_psi_far hq.2.1
  have hyy' : y' = y := Subtype.ext (S.farOuter_psi_eq hfy)
  refine ⟨hfy, ?_, ?_⟩
  · have hylt : ‖y'.1‖ < 1 / 2 := hq.2.2.1; rwa [hyy'] at hylt
  · change _ = swarmV5FinalUCore fb l b' y' at hEq; rwa [hyy'] at hEq

/-- **M3.3 Global Mutual & Self Transversality (`swarmV5FinalM3Close_cap_transverse`)**:
Every pair `(k, b, x) ≠ (l, b', y)` of piped cap core maps is transverse in `M`! -/
theorem swarmV5FinalM3Close_cap_transverse (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (x y : ClosedD2) (hne : (k, b, x) ≠ (l, b', y)) :
    IsManifoldTransverseAt 4
      (discCoreMap4D (S.cap k b).D_cap) (discCoreMap4D (S.cap l b').D_cap) x.1 y.1 := by
  by_cases hEq : (S.cap k b).D_cap.core x = (S.cap l b').D_cap.core y
  · have hEqM : discCoreMap4D (S.cap k b).D_cap x.1 = discCoreMap4D (S.cap l b').D_cap y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    rw [← manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEqM]
    rcases S.zone_trichotomy k b x with hox | ⟨h, htx⟩ | ⟨h, hix⟩
    · rcases S.zone_trichotomy l b' y with hoy | ⟨h', hty⟩ | ⟨h', hiy⟩
      · obtain ⟨hfx, hxl, hfy, hyl, hUU⟩ := swarmV5FinalM3Close_outer_outer_far S hne hox hoy hEq
        rw [swarmV5FinalM3_sign_congr_nhds P.orient
          (S.farOuter_coreMap_ev hfx (by linarith)) (S.farOuter_coreMap_ev hfy (by linarith)),
          swarmV5FinalUDisc_discCoreMap, swarmV5FinalUDisc_discCoreMap]
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mpr
          (fb.U.cap_transverse k l b b' x y hne)
        have h1 : (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k)) x.1 =
            swarmV5FinalUCore fb k b x := by cases b <;> exact discCoreMap4D_eq_core _ x
        have h2 : (if b' then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) y.1 =
            swarmV5FinalUCore fb l b' y := by cases b' <;> exact discCoreMap4D_eq_core _ y
        rw [h1, h2, hUU]
      · exact (swarmV5FinalM3Close_no_tube_inter S hne.symm hty hEq.symm).elim
      · obtain ⟨hfx, hxl, hSU⟩ := swarmV5FinalM3Close_inner_outer_far S hiy hox hEq.symm
        obtain ⟨_, _, _, hpr, _, _, _⟩ := S.su_pair h'.1.1 k b (swarmV5FinalM3HitUToW'_A1 h')
        rw [← manifoldTransverseSign4D_swap P.orient hEqM,
            swarmV5FinalM3_sign_congr_nhds P.orient Filter.EventuallyEq.rfl
              (S.farOuter_coreMap_ev hfx (by linarith)),
            swarmV5FinalM3Close_inner_cap_sign_left P.orient _ _ (m2.sym h'.1.1).sphere _
              ((S.cap l b').c_pos h') _ _ _ _ _ ((S.cap l b').coreMap_inner_ev h' y hiy)]
        exact mul_ne_zero (swarmV5FinalM3CloseInnerSign_ne_zero _ _ _)
          (hpr ⟨(S.innerSpherePt l b' h' y, x), hSU⟩).2.2.2
    · exact (swarmV5FinalM3Close_no_tube_inter S hne htx hEq).elim
    · rcases S.zone_trichotomy l b' y with hoy | ⟨h', hty⟩ | ⟨h', hiy⟩
      · obtain ⟨hfy, hyl, hSU⟩ := swarmV5FinalM3Close_inner_outer_far S hix hoy hEq
        obtain ⟨_, _, _, hpr, _, _, _⟩ := S.su_pair h.1.1 l b' (swarmV5FinalM3HitUToW'_A1 h)
        rw [swarmV5FinalM3_sign_congr_nhds P.orient Filter.EventuallyEq.rfl
              (S.farOuter_coreMap_ev hfy (by linarith)),
            swarmV5FinalM3Close_inner_cap_sign_left P.orient _ _ (m2.sym h.1.1).sphere _
              ((S.cap k b).c_pos h) _ _ _ _ _ ((S.cap k b).coreMap_inner_ev h x hix)]
        exact mul_ne_zero (swarmV5FinalM3CloseInnerSign_ne_zero _ _ _)
          (hpr ⟨(S.innerSpherePt k b h x, y), hSU⟩).2.2.2
      · exact (swarmV5FinalM3Close_no_tube_inter S hne.symm hty hEq.symm).elim
      · have hSS : (m2.sym h.1.1).sphere.parallelPushoff
            (S.plan.vOff h.1.1 (swarmV5FinalM3HitUToW'_A1 h)) (S.innerSpherePt k b h x) =
            (m2.sym h'.1.1).sphere.parallelPushoff
              (S.plan.vOff h'.1.1 (swarmV5FinalM3HitUToW'_A1 h')) (S.innerSpherePt l b' h' y) := by
          rw [← (S.cap k b).core_inner h x hix.le, ← (S.cap l b').core_inner h' y hiy.le]; exact hEq
        have hqne : ((⟨h.1.1, swarmV5FinalM3HitUToW'_A1 h⟩ : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m),
            S.innerSpherePt k b h x) ≠
            (⟨h'.1.1, swarmV5FinalM3HitUToW'_A1 h'⟩, S.innerSpherePt l b' h' y) := by
          intro he
          by_cases hsame : (⟨(k, b), h⟩ : Σ p : fb.B.S3.S.κ × Bool, swarmV5FinalM3HitsOnU_A1 m2 p.1 p.2) =
              ⟨(l, b'), h'⟩
          · cases hsame
            exact hne (by congr 1; congr 1; exact S.innerSpherePt_inj k b h (Prod.mk.inj he).2)
          · exact S.hit_sigma_ne hsame (Prod.mk.inj he).1
        obtain ⟨_, _, _, hpr, _, _⟩ :=
          S.ss_pair h.1.1 h'.1.1 (swarmV5FinalM3HitUToW'_A1 h) (swarmV5FinalM3HitUToW'_A1 h')
        rw [swarmV5FinalM3Close_inner_cap_sign_both P.orient _ _ _ _
              (m2.sym h.1.1).sphere (m2.sym h'.1.1).sphere _ _
              ((S.cap k b).c_pos h) ((S.cap l b').c_pos h') _ _ _ _ _ _ hEqM
              ((S.cap k b).coreMap_inner_ev h x hix) ((S.cap l b').coreMap_inner_ev h' y hiy)]
        exact mul_ne_zero (mul_ne_zero (swarmV5FinalM3CloseInnerSign_ne_zero _ _ _)
            (swarmV5FinalM3CloseInnerSign_ne_zero _ _ _))
          (hpr ⟨(S.innerSpherePt k b h x, S.innerSpherePt l b' h' y), hqne, hSS⟩).2.2
  · intro hEqM
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hEqM
    exact (hEq hEqM).elim

/-- **28/30 Thinned Package from `SwarmV5FinalM3CloseSetup_A1` (`swarmV5FinalM3Close_build_thinned28_A1`)**. -/
def swarmV5FinalM3Close_build_thinned28_A1 (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2) :
    SwarmV5FinalM3Thinned28_A1 fb pre m2 :=
  swarmV5FinalM3Close_build_thinned28_of_transverse S.cap (swarmV5FinalM3Close_cap_transverse S)

/-- **UNCONDITIONAL 28/30 Thinned Package on Amendment A1 (`swarmV5FinalM3Close_exists_thinned28_A1`)**:
Closes ALL 28 non-Clause-6 fields of `SwarmV5TubedCapsPackage m2.S3'` (M3.1 + M3.2 + M3.3) with
ZERO extra hypotheses! -/
theorem swarmV5FinalM3Close_exists_thinned28_A1
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    Nonempty (SwarmV5FinalM3Thinned28_A1 fb pre m2) :=
  let ⟨S⟩ := swarmV5FinalM3Close_exists_setup_A1 fb pre m2
  ⟨swarmV5FinalM3Close_build_thinned28_A1 S⟩

end ZonesAndTransversalityA1

#print axioms swarmV5FinalM3Close_cap_transverse
#print axioms swarmV5FinalM3Close_exists_thinned28_A1

end Poincare4DModern.Core
