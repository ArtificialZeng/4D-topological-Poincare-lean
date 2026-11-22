import I5CStatements

/-!
# §10 H1 Improvement 5 (`I5C`) — Outer-disk site construction, `Inv5` base case, and `iterProg` padding

Proved structural lemmas for `i5GeometryW_of_leaves`:
* `generatesPi1Normal_zero_iff_inv5`: empty normal generating family is equivalent to `Inv5`.
* `iterProg_stepW_mono`: padding a `stepW i5Allowed` sequence with empty batches (`j = 0`, `O = ∅`).
* `outerSite_of_empty_interiorMeet`: a `TransverseInteriorDisk` with empty `interiorMeet` directly
  yields a `HandleSiteR2 X N mode` with `k = 2`, `placement = .interior`, `core = D.map`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Base case `r = 0` equals `Inv5` -/

theorem generatesPi1Normal_zero_iff_inv5 (Y : Set (W U)) :
    GeneratesPi1Normal (M := frontier Y) (r := 0) Fin.elim0 (fun i => Fin.elim0 i) ↔ Inv5 Y := by
  unfold GeneratesPi1Normal Inv5
  constructor
  · intro h x
    have hx := h x
    have hempty : { g : FundamentalGroup (frontier Y) x |
        ∃ (i : Fin 0) (β : Path x (Fin.elim0 i)),
          g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦Fin.elim0 i⟧) } = ∅ := by
      ext g; simp
    rw [hempty, Subgroup.normalClosure_empty] at hx
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊥ : Subgroup (FundamentalGroup (frontier Y) x)) := by rw [hx]; trivial
    have hb : b ∈ (⊥ : Subgroup (FundamentalGroup (frontier Y) x)) := by rw [hx]; trivial
    rw [Subgroup.mem_bot] at ha hb
    exact ha.trans hb.symm
  · intro h x
    haveI : Subsingleton (FundamentalGroup (frontier Y) x) := h x
    ext g
    simp only [Subgroup.mem_top, iff_true]
    have hg : g = 1 := Subsingleton.elim g 1
    rw [hg]
    exact Subgroup.one_mem _

/-! ## Padding `iterProg (stepW i5Allowed)` with empty batches -/

theorem stepW_mono (allowed : Mode → Placement → ℕ → Prop)
    (B X : Set (W U)) (N : NeatFrontier U X)
    {Q Q' : (Y : Set (W U)) → NeatFrontier U Y → Prop}
    (hQQ' : ∀ Y NY, Q Y NY → Q' Y NY)
    (h : stepW allowed B X N Q) : stepW allowed B X N Q' := by
  obtain ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, hQ⟩ := h
  exact ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, fun Res => hQQ' _ _ (hQ Res)⟩

theorem iterProg_stepW_succ (B : Set (W U)) (Q : Set (W U) → Prop) :
    ∀ (L : ℕ) (X : Set (W U)) (N : NeatFrontier U X),
      iterProg (stepW i5Allowed) L B X N (fun Y _ => Q Y) →
      iterProg (stepW i5Allowed) (L + 1) B X N (fun Y _ => Q Y)
  | 0, X, N, hQ => by
    refine ⟨.attach, 0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      ∅, isOpen_empty, fun i => Fin.elim0 i, empty_subset B, fun Res => ?_⟩
    have hEq : Res.tail = X := by
      have h := Res.outside
      simpa only [sdiff_empty] using h
    change Q Res.tail
    rw [hEq]
    exact hQ
  | L + 1, X, N, h =>
    stepW_mono i5Allowed B X N (fun Y NY hY => iterProg_stepW_succ B Q L Y NY hY) h

theorem iterProg_stepW_mono (B : Set (W U)) (Q : Set (W U) → Prop)
    {L L' : ℕ} (hLL' : L ≤ L') (X : Set (W U)) (N : NeatFrontier U X)
    (h : iterProg (stepW i5Allowed) L B X N (fun Y _ => Q Y)) :
    iterProg (stepW i5Allowed) L' B X N (fun Y _ => Q Y) := by
  induction hLL' with
  | refl => exact h
  | step _ ih => exact iterProg_stepW_succ B Q _ X N ih

/-! ## Radial sign at boundary from interior side -/

private theorem radial_nonneg_of_lt_on_ball {g : Disk 2 → ℝ} {z : Disk 2} {c : ℝ}
    (hg : DifferentiableAt ℝ g z) (hz : z ∈ sphere (0 : Disk 2) 1)
    (hgz : g z = c) (hlt : ∀ w ∈ ball (0 : Disk 2) 1, g w < c) :
    0 ≤ fderiv ℝ g z z := by
  let φ : ℝ → ℝ := fun t => g (z + t • z)
  have hlin : HasDerivAt (fun t : ℝ => z + t • z) z 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add z
    simpa only [one_smul, id_eq] using h1
  have hφ : HasDerivAt φ (fderiv ℝ g z z) 0 := by
    have h0 : z + (0 : ℝ) • z = z := by simp
    have hd : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • z) := by rw [h0]; exact hg.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hlin
  have htend : Tendsto (fun t : ℝ => (φ t - φ 0) / t) (𝓝[<] 0) (𝓝 (fderiv ℝ g z z)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hφ
    have hsub : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun t ht => ne_of_lt ht)
    exact (h1.mono_left hsub).congr (fun t => by simp [slope_def_field])
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 0, 0 ≤ (φ t - φ 0) / t := by
    have hmem : Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with t ht
    have hnorm : ‖z + t • z‖ < 1 := by
      have heq : z + t • z = (1 + t) • z := by rw [add_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), mem_sphere_zero_iff_norm.mp hz,
        mul_one]
      linarith [ht.2]
    have hmem_ball : z + t • z ∈ ball (0 : Disk 2) 1 := by simpa [mem_ball_zero_iff] using hnorm
    have hlt' : φ t < φ 0 := by
      have h0 : φ 0 = c := by simp [φ, hgz]
      rw [h0]
      exact hlt _ hmem_ball
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hlt'.le) ht.2.le
  exact ge_of_tendsto htend hev

private theorem radial_nonpos_of_gt_on_ball {g : Disk 2 → ℝ} {z : Disk 2} {c : ℝ}
    (hg : DifferentiableAt ℝ g z) (hz : z ∈ sphere (0 : Disk 2) 1)
    (hgz : g z = c) (hgt : ∀ w ∈ ball (0 : Disk 2) 1, c < g w) :
    fderiv ℝ g z z ≤ 0 := by
  have h := radial_nonneg_of_lt_on_ball (g := -g) (c := -c) hg.neg hz (by simp [hgz])
    (fun w hw => neg_lt_neg (hgt w hw))
  rw [fderiv_neg] at h
  simpa using h

/-! ## Building `HandleSiteR2` directly when `interiorMeet X D = ∅` -/

theorem outerSite_of_empty_interiorMeet {X : Set (W U)} {N : NeatFrontier U X}
    (hX : IsClosed X) {B : Set (W U)} (D : TransverseInteriorDisk X N B)
    (hempty : interiorMeet X D = ∅) :
    ∃ (mode : Mode) (S : HandleSiteR2 X N mode),
      S.k = 2 ∧ S.placement = .interior ∧ S.disk = D.disk ∧
      (∀ (hp : S.placement = .interior) (hk : S.k = 2) (t : unitInterval),
        (siteBoundaryLoop S hp hk t).val = (D.boundaryLoop t).val) := by
  have hpre : IsPreconnected (D.map '' ball (0 : Disk 2) 1) :=
    (convex_ball (0 : Disk 2) 1).isPreconnected.image D.map D.smooth.continuous.continuousOn
  have hsub : D.map '' ball (0 : Disk 2) 1 ⊆ interior X ∪ Xᶜ := by
    rintro w ⟨z, hz, rfl⟩
    by_cases hw : D.map z ∈ X
    · left
      by_contra hni
      have hf : D.map z ∈ frontier X := ⟨subset_closure hw, hni⟩
      have hm : z ∈ interiorMeet X D := ⟨hz, hf⟩
      rw [hempty] at hm
      exact hm
    · exact Or.inr hw
  have hdisj : Disjoint (interior X) Xᶜ := disjoint_compl_right.mono_left interior_subset
  have h0mem : D.map 0 ∈ D.map '' ball (0 : Disk 2) 1 := ⟨0, mem_ball_self zero_lt_one, rfl⟩
  have hcontDiff : ContDiff ℝ ∞ (N.ρ ∘ D.map) :=
    (contMDiff_iff_contDiff.mp (N.smooth.comp D.smooth))
  have hdiff : ∀ z : Disk 2, DifferentiableAt ℝ (N.ρ ∘ D.map) z := fun z =>
    (hcontDiff.differentiable (by simp)) z
  have hside_or : D.map '' ball (0 : Disk 2) 1 ⊆ Xᶜ ∨ D.map '' ball (0 : Disk 2) 1 ⊆ interior X := by
    rcases hsub h0mem with h0 | h0
    · exact Or.inr (hpre.subset_left_of_subset_union isOpen_interior hX.isOpen_compl hdisj hsub
        ⟨D.map 0, h0mem, h0⟩)
    · exact Or.inl (hpre.subset_right_of_subset_union isOpen_interior hX.isOpen_compl hdisj hsub
        ⟨D.map 0, h0mem, h0⟩)
  have hcore_diff : coreDom .interior 2 \ attachArc .interior 2 = ball (0 : Disk 2) 1 := by
    simp [coreDom, attachArc]
  rcases hside_or with hcompl | hint
  · refine ⟨.attach, {
      k := 2
      one_le := by omega
      le_two := le_rfl
      placement := .interior
      core := D.map
      smooth := D.smooth
      injOn := D.injOn
      immersion := D.immersion
      in_stratum := D.in_interior
      attaching := D.boundary_frontier
      side := by rw [hcore_diff]; exact hcompl
      transverse := fun z hz => by
        change 0 < fderiv ℝ (N.ρ ∘ D.map) z z
        have hgz : (N.ρ ∘ D.map) z = N.c := by
          have hf := D.boundary_frontier ⟨z, hz, rfl⟩
          exact (Set.ext_iff.mp (neat_frontier_eq N) (D.map z)).mp hf
        have hlt : ∀ w ∈ ball (0 : Disk 2) 1, (N.ρ ∘ D.map) w < N.c := by
          intro w hw
          have hnx : D.map w ∉ X := hcompl ⟨w, hw, rfl⟩
          exact lt_of_not_ge (fun hle => hnx ((Set.ext_iff.mp N.eq (D.map w)).mpr hle))
        exact lt_of_le_of_ne (radial_nonneg_of_lt_on_ball (hdiff z) hz hgz hlt)
          (Ne.symm (D.transverse_boundary z hz))
      face_transverse := trivial }, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  · refine ⟨.subtract, {
      k := 2
      one_le := by omega
      le_two := le_rfl
      placement := .interior
      core := D.map
      smooth := D.smooth
      injOn := D.injOn
      immersion := D.immersion
      in_stratum := D.in_interior
      attaching := D.boundary_frontier
      side := by rw [hcore_diff]; exact hint
      transverse := fun z hz => by
        change fderiv ℝ (N.ρ ∘ D.map) z z < 0
        have hgz : (N.ρ ∘ D.map) z = N.c := by
          have hf := D.boundary_frontier ⟨z, hz, rfl⟩
          exact (Set.ext_iff.mp (neat_frontier_eq N) (D.map z)).mp hf
        have hgt : ∀ w ∈ ball (0 : Disk 2) 1, N.c < (N.ρ ∘ D.map) w := by
          intro w hw
          have hix : D.map w ∈ interior X := hint ⟨w, hw, rfl⟩
          rw [neat_interior_eq N] at hix
          exact hix
        exact lt_of_le_of_ne (radial_nonpos_of_gt_on_ball (hdiff z) hz hgz hgt)
          (D.transverse_boundary z hz)
      face_transverse := trivial }, rfl, rfl, rfl, fun _ _ _ => rfl⟩

end Poincare4D.H1.Handle.I5C
