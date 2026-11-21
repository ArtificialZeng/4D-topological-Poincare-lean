import H3AssemblyR4

/-! T1 Soundness Audit (compiled evidence for `H3_AUDIT.md`):
1. `h3aTargetR4_false_of_slabCount_lt_five`: `H3aTargetR4` / `H3aTargetR3` refuted if `slabCount < 5`.
2. `h3cTargetR4_of_zero_handles`, `h3dTargetR4_of_zero_handles`: zero-handles degenerate case PROVED.
3. Four independent refutations of universal `H3dTargetR4` / `H3dTargetR3`:
   - `h3d_empty_of_plus_root_hit` / `h3d_empty_of_minus_root_hit` (`CollarOff` vs unconstrained `N.descending`)
   - `h3d_empty_of_nonconstant_N7_height` / `_M1_height` / `_M2_height` (`RelativeMorseData` vs `B_flow`/`X_flow`)
   - `h3d_empty_of_unjoined_Btower` (`H3a` does not attach `Bconstructed` to `cover.pair`)
   - `h3d_empty_of_covered_M2_component` (`H3d.negligible` vs unconstrained `N.descending`)
4. Concrete non-vacuous models (`no_sphere_crosses_wall_with_finite_hits`, `tilted_slice_no_constant_height`).
5. Quantifier & witness-exposure confirmation (`packageR4_exposes_same_T`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X.AuditT1
open Poincare4D.H2R5 (BlueprintCore BlueprintR21 PresentationExportR21)
open Poincare4D.H3
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

/-! ## 1. H3a refuted when `B.raw.slabCount < 5` -/
theorem slabLevelsR2_empty_of_lt_five {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} (T : RawMiddle Bc) (h : Bc.raw.slabCount < 5) :
    IsEmpty (SlabLevelsR2 T) := by
  refine ⟨fun L => ?_⟩
  have hc := Fintype.card_le_of_injective L.slab L.slab_injective
  simp at hc
  omega

theorem h3aTargetR3_false_of_slabCount_lt_five (B : BlueprintR21 O) (F : FlowExportR3 B)
    (h : B.raw.slabCount < 5) : ¬ H3aTargetR3 B F := by
  rintro ⟨T, a, -⟩
  exact (slabLevelsR2_empty_of_lt_five T h).false a.slabs

theorem h3aTargetR4_false_of_slabCount_lt_five (B : BlueprintR21 O) (Q : JointExportR4 B)
    (h : B.raw.slabCount < 5) : ¬ H3aTargetR4 B Q :=
  h3aTargetR3_false_of_slabCount_lt_five B Q.flowExport h

/-! ## 2. Zero-handles degenerate case: H3c and H3d HOLD -/
private theorem empty_AIndex_of_zero_three {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} (hNS : AugmentedNonsingular T)
    (i : ℕ) (h0 : (Bc.raw.Xhandles i).three = 0) : IsEmpty (AIndex T i) := by
  let _ := (T.Xsystem i).finiteA
  have hc := card_of_bijective (T.unverifiedCoefficients i).intersectionMap (hNS i)
  rw [h0] at hc
  exact Fintype.card_eq_zero_iff.mp hc

private theorem empty_Bcount_of_zero_AIndex {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} (a : H3aCertificateR3 T)
    (i : ℕ) (hA : IsEmpty (AIndex T i)) : (T.Bconstructed i).count = 0 := by
  by_contra hne
  let j0 : Fin (T.Bconstructed i).count := ⟨0, Nat.pos_of_ne_zero hne⟩
  exact hA.false (Sum.inr (Sum.inl ((a.ksrc i).plusIndex.symm ((a.bsys i).cover.coverage (j0, false)).2.1)))

theorem h3cTargetR3_of_zero_handles (B : BlueprintR21 O) (F : FlowExportR3 B)
    (h0 : ∀ i, (B.raw.Xhandles i).three = 0) : H3cTargetR3 B F := by
  intro T a _hG hNS
  have hA : ∀ i, IsEmpty (AIndex T i) := fun i => empty_AIndex_of_zero_three hNS i (h0 i)
  have htwo : ∀ i, (B.raw.Xhandles i).two = 0 := fun i => by
    by_contra hne
    exact (hA i).false (Sum.inl ⟨0, Nat.pos_of_ne_zero hne⟩)
  let N : PassNormalization T :=
    { basis := fun _ => LinearEquiv.refl ℤ _
      matching := fun i =>
        haveI : IsEmpty (Fin (B.core.raw.Xhandles i).three) := ⟨fun k => (Fin.cast (h0 i) k).elim0⟩
        letI := hA i
        Equiv.equivOfIsEmpty _ _
      delta := fun i _ α => (hA i).elim α
      descending := fun i k => (Fin.cast (h0 i) k).elim0
      embedded := fun i k => (Fin.cast (h0 i) k).elim0 }
  let C : PostPassConfiguration N :=
    { finite := fun i k _ => (Fin.cast (h0 i) k).elim0
      sign := fun i k _ => (Fin.cast (h0 i) k).elim0
      sign_unit := fun i k _ => (Fin.cast (h0 i) k).elim0
      on_main := fun i k _ => (Fin.cast (h0 i) k).elim0
      standard := fun i k => (Fin.cast (h0 i) k).elim0
      standard_positive := fun i k => (Fin.cast (h0 i) k).elim0
      coefficient_comparison := fun i _ α => (hA i).elim α }
  let c : HandlePassCertificateR2 (a.toR2 F.flow) N C :=
    { passed := B.raw.Xhandles
      passedExport := B.Xexport
      three_eq := fun _ => rfl
      two_eq := fun _ => rfl
      middle_eq := fun _ => rfl
      ascending_eq := fun _ _ _ => rfl
      descending_eq := fun i k => (Fin.cast (h0 i) k).elim0
      boundary_eq := fun i _ j => (Fin.cast (htwo i) j).elim0
      transverse := fun i k _ => (Fin.cast (h0 i) k).elim0
      passedD := fun i k => (Fin.cast (h0 i) k).elim0
      passedD_regular := fun i k => (Fin.cast (h0 i) k).elim0 }
  exact ⟨N, C, c, fun i k => (Fin.cast (h0 i) k).elim0⟩

theorem h3cTargetR4_of_zero_handles (B : BlueprintR21 O) (Q : JointExportR4 B)
    (h0 : ∀ i, (B.raw.Xhandles i).three = 0) : H3cTargetR4 B Q :=
  h3cTargetR3_of_zero_handles B Q.flowExport h0

theorem pi1Negligible_empty {X : Type} [TopologicalSpace X] : Pi1Negligible (X := X) ∅ := by
  let f := inc (∅ᶜ : Set X) univ (subset_univ _)
  let inv : C((univ : Set X), (∅ᶜ : Set X)) := ⟨fun z => ⟨z.val, by simp⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨fun y => ⟨inv y, Joined.refl _⟩, ?_, ?_⟩
  · intro x y ⟨γ⟩
    exact ⟨⟨⟨fun t => inv (γ t), inv.continuous.comp γ.continuous⟩,
      congrArg inv γ.source, congrArg inv γ.target⟩⟩
  · intro x
    let F := FundamentalGroupoid.map f
    let G := FundamentalGroupoid.map inv
    have hGF : ∀ a : FundamentalGroup (∅ᶜ : Set X) x,
        FundamentalGroup.map inv (f x) (FundamentalGroup.map f x a) = a := fun a =>
      Quotient.inductionOn a fun γ => congrArg Quotient.mk (by ext t; rfl)
    have hFG : ∀ b : FundamentalGroup (univ : Set X) (f x),
        FundamentalGroup.map f x (FundamentalGroup.map inv (f x) b) = b := fun b =>
      Quotient.inductionOn b fun γ => congrArg Quotient.mk (by ext t; rfl)
    exact ⟨fun a b hab => by rw [← hGF a, ← hGF b, hab],
      fun b => ⟨FundamentalGroup.map inv (f x) b, hFG b⟩⟩

theorem h3dTargetR3_of_zero_handles (B : BlueprintR21 O) (F : FlowExportR3 B)
    (h0 : ∀ i, (B.raw.Xhandles i).three = 0) : H3dTargetR3 B F := by
  intro T a N C c _hG _hP
  have hA : ∀ i, IsEmpty (AIndex T i) := fun i =>
    ⟨fun α => (Fin.cast (h0 i) ((N.matching i).symm α)).elim0⟩
  have hB0 : ∀ i, (T.Bconstructed i).count = 0 := fun i => empty_Bcount_of_zero_AIndex a i (hA i)
  have hEv : ∀ i, IsEmpty (IntersectionEvent N i) := fun i => ⟨fun e => (Fin.cast (h0 i) e.1).elim0⟩
  let X : PostPassTowers N C :=
    { XT := fun _ => ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
      pair := fun _ j => j.elim0
      coverage := fun i =>
        haveI : IsEmpty {e : IntersectionEvent N i // Excess C e} := ⟨fun e => (hEv i).false e.1⟩
        Equiv.equivOfIsEmpty _ _
      coverage_eq := fun _ j => j.elim0
      sourceFrame := fun _ j => j.elim0
      targetFrame := fun _ j => j.elim0
      source_tower := fun _ j => j.elim0
      target_tower := fun _ j => j.elim0
      attachment := fun _ j => j.elim0 }
  let J : RequestFamily N C X :=
    { BsourceFrame := fun i j => (Fin.cast (hB0 i) j).elim0
      BtargetFrame := fun i j => (Fin.cast (hB0 i) j).elim0
      Bsource := fun i j => (Fin.cast (hB0 i) j).elim0
      Btarget := fun i j => (Fin.cast (hB0 i) j).elim0
      Bmorse := fun i j => (Fin.cast (hB0 i) j).elim0
      Xmorse := fun _ j => j.elim0 }
  let base : H3dCertificateR2 (a.toR2 F.flow) X J :=
    { not_moved := fun _ j => j.elim0
      same_height := fun _ j => j.elim0
      negligible := fun i => by
        have hempty : {x : T.M2 i | (∃ k, x ∈ range (N.descending i k)) ∨
            (∃ α, x ∈ range (ascending T i α)) ∨ ∃ t, x ∈ range ((X.XT i).tower t).e} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_or, not_exists]
          exact ⟨fun k => (Fin.cast (h0 i) k).elim0, fun α => (hA i).elim α, fun t => t.elim0⟩
        rw [hempty]; exact pi1Negligible_empty
      Battachment := fun i j => (Fin.cast (hB0 i) j).elim0
      Bshadows_disjoint := fun i j => (Fin.cast (hB0 i) j).elim0
      plus_pushed := fun i j => (Fin.cast (hB0 i) j).elim0
      minusRequest := fun i j => (Fin.cast (hB0 (i+1)) j).elim0
      minus_source := fun i j => (Fin.cast (hB0 (i+1)) j).elim0
      minus_target := fun i j => (Fin.cast (hB0 (i+1)) j).elim0
      minus_attachment := fun i j => (Fin.cast (hB0 (i+1)) j).elim0
      minus_pushed := fun i j => (Fin.cast (hB0 (i+1)) j).elim0
      minus_shadows_disjoint := fun i j => (Fin.cast (hB0 (i+1)) j).elim0
      B_flow := fun i j => (Fin.cast (hB0 i) j).elim0
      X_flow := fun _ j => j.elim0
      minus_flow := fun i j => (Fin.cast (hB0 (i+1)) j).elim0
      X_off_D := fun _ t => t.elim0
      X_off_A := fun _ t => t.elim0
      X_off_plus := fun _ t => t.elim0
      X_off_minus := fun _ t => t.elim0
      Xshadow_injective := fun _ j => j.elim0
      Xshadow_off_sheets := fun _ j => j.elim0
      Xshadow_off_towers := fun _ j => j.elim0
      Xshadows_disjoint := fun _ j => j.elim0
      Xshadow_off_copies := fun _ j => j.elim0 }
  exact ⟨X, J, ⟨⟨base, fun i j => (Fin.cast (hB0 i) j).elim0,
    fun i j => (Fin.cast (hB0 (i+1)) j).elim0⟩⟩⟩

theorem h3dTargetR4_of_zero_handles (B : BlueprintR21 O) (Q : JointExportR4 B)
    (h0 : ∀ i, (B.raw.Xhandles i).three = 0) : H3dTargetR4 B Q :=
  h3dTargetR3_of_zero_handles B Q.flowExport h0

/-! ## 3. Four independent refutations of universal `H3dTargetR3` / `H3dTargetR4` -/

theorem h3d_empty_of_plus_root_hit {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R}
    {T : RawMiddle Bc} {a : H3aCertificateR3 T} {N : PassNormalization T}
    {C : PostPassConfiguration N}
    (i : ℕ) (j : Fin (T.Bconstructed i).count) (k : Fin (Bc.raw.Xhandles i).three)
    (s : Sphere2) (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed i).tree j))
    (hz : (z.2 : ℂ) = 0)
    (hhit : (N.descending i k s).val =
      ((T.Bthread i j).e (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z)).val) :
    IsEmpty (Σ (X : PostPassTowers N C) (J : RequestFamily N C X), H3dCertificateR3 Φ a X J) := by
  refine ⟨fun ⟨X, J, d⟩ => ?_⟩
  obtain ⟨t, ht⟩ := (d.base.Battachment i j).root_covers z hz
  have hcol := (d.plus_collar_off i j ⟨(0, t), by simp⟩).1 k
  have hroot := (d.base.plus_pushed i j).collar_root t
  rw [ht] at hroot
  exact hcol ⟨N.descending i k s, mem_range_self s, hhit.trans (congrArg Subtype.val hroot).symm⟩

theorem h3d_empty_of_minus_root_hit {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R}
    {T : RawMiddle Bc} {a : H3aCertificateR3 T} {N : PassNormalization T}
    {C : PostPassConfiguration N}
    (i : ℕ) (j : Fin (T.Bconstructed (i+1)).count) (k : Fin (Bc.raw.Xhandles i).three)
    (s : Sphere2) (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed (i+1)).tree j))
    (hz : (z.2 : ℂ) = 0)
    (hhit : (N.descending i k s).val =
      ((a.minus.thread i j).e (ThreadingContract.rootOpenIn ((T.Bconstructed (i+1)).tree j) z)).val) :
    IsEmpty (Σ (X : PostPassTowers N C) (J : RequestFamily N C X), H3dCertificateR3 Φ a X J) := by
  refine ⟨fun ⟨X, J, d⟩ => ?_⟩
  obtain ⟨t, ht⟩ := (d.base.minus_attachment i j).root_covers z hz
  have hcol := (d.minus_collar_off i j ⟨(0, t), by simp⟩).1 k
  have hroot := (d.base.minus_pushed i j).collar_root t
  rw [ht] at hroot
  exact hcol ⟨N.descending i k s, mem_range_self s, hhit.trans (congrArg Subtype.val hroot).symm⟩

theorem h3d_empty_of_nonconstant_N7_height {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R}
    {T : RawMiddle Bc} {a : H3aCertificateR3 T} {N : PassNormalization T}
    {C : PostPassConfiguration N}
    (i : ℕ) (j : Fin (T.Bconstructed i).count)
    {x y : W U} (hx : x ∈ T.N i 7) (hy : y ∈ T.N i 7)
    (hne : Φ.height x ≠ Φ.height y) :
    IsEmpty (Σ (X : PostPassTowers N C) (J : RequestFamily N C X), H3dCertificateR3 Φ a X J) := by
  refine ⟨fun ⟨X, J, d⟩ => hne ?_⟩
  have h1 := (J.Bmorse i j).target_level ⟨x, hx⟩
  have h2 := (J.Bmorse i j).target_level ⟨y, hy⟩
  rw [d.base.B_flow i j] at h1 h2
  exact h1.trans h2.symm

theorem h3d_empty_of_nonconstant_M1_height {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R}
    {T : RawMiddle Bc} {a : H3aCertificateR3 T} {N : PassNormalization T}
    {C : PostPassConfiguration N}
    (i : ℕ) (j : Fin (T.Bconstructed i).count)
    {x y : W U} (hx : x ∈ T.M1 i) (hy : y ∈ T.M1 i)
    (hne : Φ.height x ≠ Φ.height y) :
    IsEmpty (Σ (X : PostPassTowers N C) (J : RequestFamily N C X), H3dCertificateR3 Φ a X J) := by
  refine ⟨fun ⟨X, J, d⟩ => hne ?_⟩
  have h1 := (J.Bmorse i j).source_level ⟨x, (a.xsys i).thread_level.symm ▸ hx⟩
  have h2 := (J.Bmorse i j).source_level ⟨y, (a.xsys i).thread_level.symm ▸ hy⟩
  rw [d.base.B_flow i j] at h1 h2
  exact h1.trans h2.symm

theorem h3d_empty_of_nonconstant_M2_height {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R}
    {T : RawMiddle Bc} {a : H3aCertificateR3 T} {N : PassNormalization T}
    {C : PostPassConfiguration N}
    (i : ℕ) (e : IntersectionEvent N i) (he : Excess C e)
    {x y : W U} (hx : x ∈ T.M2 i) (hy : y ∈ T.M2 i)
    (hne : Φ.height x ≠ Φ.height y) :
    IsEmpty (Σ (X : PostPassTowers N C) (J : RequestFamily N C X), H3dCertificateR3 Φ a X J) := by
  refine ⟨fun ⟨X, J, d⟩ => hne ?_⟩
  let j : Fin (X.XT i).count := ((X.coverage i).symm ⟨e, he⟩).1
  have h1 := (J.Xmorse i j).source_level ⟨x, hx⟩
  have h2 := (J.Xmorse i j).source_level ⟨y, hy⟩
  rw [d.base.X_flow i j] at h1 h2
  exact h1.trans h2.symm

theorem h3d_empty_of_unjoined_Btower {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R}
    {T : RawMiddle Bc} {a : H3aCertificateR3 T} {N : PassNormalization T}
    {C : PostPassConfiguration N}
    (i : ℕ) (j : Fin (T.Bconstructed i).count)
    (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed i).tree j))
    (hz : (z.2 : ℂ) = 0)
    (hsep : ¬ Joined (((T.Bconstructed i).tower j).e
      (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z))
      ((a.bsys i).d ((a.bsys i).cover.pair j).k ((a.bsys i).cover.pair j).first.x)) :
    IsEmpty (Σ (X : PostPassTowers N C) (J : RequestFamily N C X), H3dCertificateR3 Φ a X J) := by
  refine ⟨fun ⟨X, J, d⟩ => hsep ?_⟩
  let att := d.base.Battachment i j
  obtain ⟨t, ht⟩ := att.root_covers z hz
  have h0 : att.shadow (0, t) = ((T.Bconstructed i).tower j).e
      (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z) := by
    rw [att.shadow_root, J.Btarget, ht]
  have h1 : att.shadow (1, 0) =
      (a.bsys i).d ((a.bsys i).cover.pair j).k ((a.bsys i).cover.pair j).first.x := by
    rw [att.shadow_loop]
    have hd := att.d_half 0
    have hzero : (⟨(0 : unitInterval).val / 2, by constructor <;> norm_num⟩ : unitInterval) = 0 :=
      Subtype.ext (by norm_num)
    rw [hzero] at hd
    exact hd.trans (congrArg ((a.bsys i).d ((a.bsys i).cover.pair j).k) ((a.bsys i).cover.pair j).d_start)
  let seg : Path (0 : unitInterval) t :=
    { toFun := fun s => ⟨s.val * t.val, by
        constructor
        · exact mul_nonneg s.property.1 t.property.1
        · nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]⟩
      continuous_toFun := (continuous_subtype_val.mul continuous_const).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let g1 : Path ((0 : unitInterval), t) ((0 : unitInterval), (0 : unitInterval)) :=
    (Path.refl (0 : unitInterval)).prod seg.symm
  let g2 : Path ((0 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (0 : unitInterval)) :=
    { toFun := fun s => (s, 0)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  have hj1 : Joined (att.shadow (0, t)) (att.shadow (0, 0)) := ⟨g1.map att.shadow.continuous⟩
  have hj2 : Joined (att.shadow (0, 0)) (att.shadow (1, 0)) := ⟨g2.map att.shadow.continuous⟩
  rw [← h0, ← h1]
  exact hj1.trans hj2

theorem h3d_empty_of_covered_M2_component {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R}
    {T : RawMiddle Bc} {a : H3aCertificateR3 T} {N : PassNormalization T}
    {C : PostPassConfiguration N}
    (i : ℕ) (y : T.M2 i)
    (hcov : ∀ x : T.M2 i, Joined x y →
      (∃ k, x ∈ range (N.descending i k)) ∨ (∃ α, x ∈ range (ascending T i α))) :
    IsEmpty (Σ (X : PostPassTowers N C) (J : RequestFamily N C X), H3dCertificateR3 Φ a X J) := by
  refine ⟨fun ⟨X, J, d⟩ => ?_⟩
  obtain ⟨x, ⟨γ⟩⟩ := (d.base.negligible i).1 ⟨y, trivial⟩
  have hj : Joined x.val y :=
    ⟨⟨⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩,
      congrArg Subtype.val γ.source, congrArg Subtype.val γ.target⟩⟩
  rcases hcov x.val hj with hk | hα
  · exact x.property (Or.inl hk)
  · exact x.property (Or.inr (Or.inl hα))

/-! ## 4. Concrete non-vacuous models and witness-exposure confirmation -/

theorem no_sphere_crosses_wall_with_finite_hits {Y : Type*} [TopologicalSpace Y]
    (Upos Uneg : Set Y) (hUp : IsOpen Upos) (hUn : IsOpen Uneg) (hdisj : Disjoint Upos Uneg)
    (f : C(Sphere2, Y)) (hconn : IsPreconnected ((f ⁻¹' (Upos ∪ Uneg)ᶜ)ᶜ : Set Sphere2))
    (h1 : ∃ s : Sphere2, f s ∈ Upos) (h2 : ∃ s : Sphere2, f s ∈ Uneg) : False := by
  have hsub : (f ⁻¹' (Upos ∪ Uneg)ᶜ)ᶜ ⊆ f ⁻¹' Upos ∪ f ⁻¹' Uneg := by
    intro s hs
    by_cases hp : f s ∈ Upos
    · exact Or.inl hp
    · exact Or.inr (by simpa [mem_compl_iff, mem_preimage, mem_union, hp] using hs)
  obtain ⟨s1, hs1⟩ := h1; obtain ⟨s2, hs2⟩ := h2
  obtain ⟨s, -, ha, hb⟩ := hconn (f ⁻¹' Upos) (f ⁻¹' Uneg)
    (hUp.preimage f.continuous) (hUn.preimage f.continuous)
    hsub ⟨s1, by simp [hs1], hs1⟩ ⟨s2, by simp [hs2], hs2⟩
  exact Set.disjoint_left.mp hdisj ha hb

theorem tilted_slice_no_constant_height :
    ¬ ∃ c : ℝ, ∀ p : (Fin 4 → ℝ) × ℝ, p.2 = p.1 0 → p.2 = c := by
  rintro ⟨c, hc⟩
  have h0 : (0 : ℝ) = c := hc (fun _ => 0, 0) rfl
  have h1 : (1 : ℝ) = c := hc (fun _ => 1, 1) rfl
  linarith

theorem packageR4_exposes_same_T (B : BlueprintR21 O) (Q : JointExportR4 B)
    (p : PackageR4 B Q) :
    ∃ (T : RawMiddle B.core) (a : H3aCertificateR3 T),
      T = p.toR3.T ∧ G0middleR3 Q.flowExport.flow T a :=
  ⟨p.toR3.T, p.toR3.a, rfl, p.toR3.prov.1⟩

end Poincare4D.H3X.AuditT1
