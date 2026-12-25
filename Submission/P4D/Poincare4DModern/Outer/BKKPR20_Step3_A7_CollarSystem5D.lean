import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_AnnularWhitneyMove5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CollarNeighborhoods5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ExcessPairPartition5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Shared Engine: Excess Partition, Pairwise-Disjoint Whitney Collar System, and Dual-Sphere Assembly

Shared reusable machinery used identically by BOTH Stage 1 (belt duals `Ŝ_i` via lower-half finger
moves) and Stage 2 (attaching duals `T̂_j` via upper-half tubing):
1. `countable_of_locallyFinite_nonempty_A7`, `locallyFinite_of_proper_bound_A7`,
   `isManifoldTransverseAt_of_sign_ne_zero_A7`, `isManifoldTransverseAt_stereo_of_localCoreMap_A7`.
2. `exists_excess_partition_for_two_families_A7`:
   generalizes `exists_excess_partition_finite_incidence_4d` to any two locally finite,
   pairwise-disjoint embedded `AnnularCInfFramedSphere` families `(F, G)` with Kronecker
   algebraic intersections `δ_{perm i, j}`, extracting both a positive diagonal `(θ_F, θ_G)`
   and a finite-incidence excess pairing `(χ, pairX, pairY, x, y)`.
3. `DualCollarSystem_A7` and `exists_dual_collar_system_A7`:
   builds pairwise-disjoint, locally finite Whitney collars `Φ_col m` on `(F, G)` (with `F`
   FIXED on `parabSheetF` and `G` MOVED on `parabSheetG`), avoiding a closed obstacle `Obs_avoid`,
   all foreign sheets, and all distinguished diagonal points, with pairwise-disjoint patch
   rectangles on each `G j`.
4. `exists_dual_spheres_from_clean_whitney_discs_A7`:
   executes `exists_dual_whitney_move_finite_patches_A7` on every `G (perm i)` across its finitely
   many incident Whitney discs `W m : WhitneyDiscCore_A7`, producing framed immersed geometric duals
   `dual i` with unique transverse hit at `(θ_F i, θ_G i)`, full avoidance of `Obs_disj` and all
   other `F i'`, and locally finite framings.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

/-! ## Part 1 — Countability, Local Finiteness, & Transversality Helpers -/

section PointSetHelpers

/-- Any locally finite family of nonempty sets in a second-countable topological space has a
countable index type. -/
theorem countable_of_locallyFinite_nonempty_A7
    {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    {α : Type*} {A : α → Set M} (hA_lf : LocallyFinite A) (hA_ne : ∀ a, (A a).Nonempty) :
    Countable α := by
  let U : M → Set M := fun x => interior (Classical.choose (hA_lf x))
  have hU_open : ∀ x, IsOpen (U x) := fun _ => isOpen_interior
  have hx_U : ∀ x, x ∈ U x := fun x =>
    mem_interior_iff_mem_nhds.mpr (Classical.choose_spec (hA_lf x)).1
  have hU_fin : ∀ x, {a : α | (A a ∩ U x).Nonempty}.Finite := fun x =>
    (Classical.choose_spec (hA_lf x)).2.subset fun a ⟨y, hyA, hyU⟩ =>
      ⟨y, hyA, interior_subset hyU⟩
  obtain ⟨S, hS_cnt, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have huniv : (Set.univ : Set α) ⊆ ⋃ x ∈ S, {a : α | (A a ∩ U x).Nonempty} := by
    intro a _
    obtain ⟨y, hyA⟩ := hA_ne a
    have hyU : y ∈ ⋃ x, U x := mem_iUnion.mpr ⟨y, hx_U y⟩
    rw [← hS_cov] at hyU
    rcases mem_iUnion₂.mp hyU with ⟨x, hxS, hyUx⟩
    exact mem_iUnion₂.mpr ⟨x, hxS, ⟨y, hyA, hyUx⟩⟩
  have hcnt_univ : (Set.univ : Set α).Countable :=
    (hS_cnt.biUnion fun x _ => (hU_fin x).countable).mono huniv
  exact Set.countable_univ_iff.mp hcnt_univ

/-- If `r : M → HalfLine` is proper and every point of `A i` stays within uniform `r`-distance
`≤ C` of a point in `B i` (where `B` is locally finite), then `A` is locally finite. -/
theorem locallyFinite_of_proper_bound_A7
    {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} (hr : IsProperMap r)
    {α : Type*} {A B : α → Set M} (hB_lf : LocallyFinite B)
    {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ i, ∀ x ∈ A i, ∃ b ∈ B i, dist (r x) (r b) ≤ C) :
    LocallyFinite A := by
  intro x₀
  let V : Set M := {y : M | dist (r y) (r x₀) < 1}
  have hV_open : IsOpen V := isOpen_lt (hr.continuous.dist continuous_const) continuous_const
  have hx₀_V : x₀ ∈ V := by change dist (r x₀) (r x₀) < 1; rw [dist_self]; norm_num
  have hCB_cpt : IsCompact (Metric.closedBall (r x₀) (C + 1)) := by
    have hsub : Subtype.val '' Metric.closedBall (r x₀) (C + 1) ⊆
        Set.Icc ((r x₀).1 - (C + 1)) ((r x₀).1 + (C + 1)) := by
      rintro _ ⟨t, ht, rfl⟩
      have h1 : |t.1 - (r x₀).1| ≤ C + 1 := by
        simpa only [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq] using ht
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    have hcl : IsClosed (Subtype.val '' Metric.closedBall (r x₀) (C + 1)) :=
      (isClosed_Ici.isClosedEmbedding_subtypeVal.isClosedMap _ Metric.isClosed_closedBall)
    exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (isCompact_Icc.of_isClosed_subset hcl hsub)
  let K : Set M := r ⁻¹' Metric.closedBall (r x₀) (C + 1)
  have hK_cpt : IsCompact K := hr.isCompact_preimage hCB_cpt
  have hfinB : {i : α | (B i ∩ K).Nonempty}.Finite := hB_lf.finite_nonempty_inter_compact hK_cpt
  refine ⟨V, hV_open.mem_nhds hx₀_V, hfinB.subset ?_⟩
  rintro i ⟨y, hyA, hyV⟩
  obtain ⟨b, hbB, hdist⟩ := hbound i y hyA
  refine ⟨b, hbB, ?_⟩
  change dist (r b) (r x₀) ≤ C + 1
  have h1 : dist (r b) (r y) ≤ C := by rwa [dist_comm]
  have h2 : dist (r y) (r x₀) < 1 := hyV
  linarith [dist_triangle (r b) (r y) (r x₀)]

/-- Compactness of `Set.range G.core` for any `AnnularCInfFramedSphere`. -/
lemma isCompact_annular_core_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) : IsCompact (Set.range G.core) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact isCompact_range G.core.continuous

/-- Compactness of `Set.range G.framing` for any `AnnularCInfFramedSphere`. -/
lemma isCompact_annular_framing_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) : IsCompact (Set.range G.framing) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range G.framing.continuous

/-- Nonzero `manifoldTransverseSign4D` implies `IsManifoldTransverseAt 4`. -/
lemma isManifoldTransverseAt_of_sign_ne_zero_A7
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    IsManifoldTransverseAt 4 α β x y := by
  intro _
  let e := chartAt Euc4 (α x)
  have hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap ≠ 0 := by
    intro h0
    apply hne
    unfold manifoldTransverseSign4D transverseSign
    simp [e, h0]
  exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).mp hdet

/-- Transfer nonzero `manifoldTransverseSign4D` in local hemisphere coordinates `annularSphereLocalCoreMap4D`
to `IsManifoldTransverseAt 4` in reflected stereographic coordinates `sphereReflectTo s ∘ sphereS2HemispherePlus` at `0`. -/
lemma isManifoldTransverseAt_stereo_of_sign_ne_zero_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F G : AnnularCInfFramedSphere M ∅) (s t : SphereS2)
    (hEq : F.core s = G.core t)
    (hsgn : manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D F s) (annularSphereLocalCoreMap4D G t)
      (sphereLocalCoord4D s) (sphereLocalCoord4D t) ≠ 0) :
    IsManifoldTransverseAt 4
      (fun u : Euc 2 => F.extMap (sphereReflectTo s (sphereS2HemispherePlus u), 0))
      (fun v : Euc 2 => G.extMap (sphereReflectTo t (sphereS2HemispherePlus v), 0))
      0 0 := by
  have hzero : sphereS2HemispherePlus 0 = Core.northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, Core.northPoleS2, stereoDenom]
  have hs0 : (⟨sphereReflectTo s (sphereS2HemispherePlus 0),
      sphereReflectTo_mem_sphere s (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = s :=
    Subtype.ext (by change sphereReflectTo s (sphereS2HemispherePlus 0) = s.1; rw [hzero, sphereReflectTo_northPole])
  have ht0 : (⟨sphereReflectTo t (sphereS2HemispherePlus 0),
      sphereReflectTo_mem_sphere t (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = t :=
    Subtype.ext (by change sphereReflectTo t (sphereS2HemispherePlus 0) = t.1; rw [hzero, sphereReflectTo_northPole])
  have hGt0 : G.extMap (sphereReflectTo t (sphereS2HemispherePlus 0), 0) = G.core t := by
    have h0 : sphereReflectTo t (sphereS2HemispherePlus 0) = t.1 := congrArg Subtype.val ht0
    rw [h0]; exact G.extMap_eq t ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨εF, hεF, hF_sgn⟩ := annular_sphere_plus_constant_sign_A7 s
  obtain ⟨εG, hεG, hG_sgn⟩ := annular_sphere_plus_constant_sign_A7 t
  apply isManifoldTransverseAt_of_sign_ne_zero_A7 orient
  have h1 := hF_sgn orient F (fun v : Euc 2 => G.extMap (sphereReflectTo t (sphereS2HemispherePlus v), 0)) 0 0
    (by rw [hs0, hGt0]; exact hEq)
  rw [hs0] at h1
  rw [h1]
  have h2 := hG_sgn orient G (annularSphereLocalCoreMap4D F s) 0 (sphereLocalCoord4D s)
    (by rw [ht0]; change G.core t = annularLocalCoreMap4D F s (sphereLocalCoord4D s); rw [annularLocalCoreMap4D_apply_coord]; exact hEq.symm)
  rw [ht0] at h2
  have hsw1 := manifoldTransverseSign4D_swap orient
    (α := annularSphereLocalCoreMap4D F s)
    (β := fun v : Euc 2 => G.extMap (sphereReflectTo t (sphereS2HemispherePlus v), 0))
    (x := sphereLocalCoord4D s) (y := 0)
    (by change annularLocalCoreMap4D F s (sphereLocalCoord4D s) = _; rw [annularLocalCoreMap4D_apply_coord, hGt0]; exact hEq)
  have hsw2 := manifoldTransverseSign4D_swap orient
    (α := annularSphereLocalCoreMap4D F s) (β := annularSphereLocalCoreMap4D G t)
    (x := sphereLocalCoord4D s) (y := sphereLocalCoord4D t)
    (by change annularLocalCoreMap4D F s (sphereLocalCoord4D s) = annularLocalCoreMap4D G t (sphereLocalCoord4D t)
        rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]; exact hEq)
  rw [← hsw1, h2, hsw2]
  have hεF_ne : εF ≠ 0 := by rcases hεF with rfl | rfl <;> decide
  have hεG_ne : εG ≠ 0 := by rcases hεG with rfl | rfl <;> decide
  exact mul_ne_zero hεF_ne (mul_ne_zero hεG_ne hsgn)

end PointSetHelpers

/-! ## Part 2 — General Excess-Pair Partition for Any Two Kronecker-Dual Sphere Families -/

section GeneralExcessPartition

/-- Given ANY two locally finite, pairwise-disjoint embedded `AnnularCInfFramedSphere` families
`(F, G)` with finite transverse intersections and Kronecker algebraic pairing `δ_{perm i, j}`,
extracts a positive diagonal `(θ_F, θ_G)` and pairs all excess crossings with opposite signs,
injective tagged endpoints, and finite incident fibers. -/
theorem exists_excess_partition_for_two_families_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι κ : Type} (perm : ι ≃ κ)
    (F : ι → AnnularCInfFramedSphere M ∅) (G : κ → AnnularCInfFramedSphere M ∅)
    (hF_inj : ∀ i, Function.Injective (F i).core)
    (hG_inj : ∀ j, Function.Injective (G j).core)
    (hF_disj : Pairwise (Disjoint on fun i => Set.range (F i).core))
    (hG_disj : Pairwise (Disjoint on fun j => Set.range (G j).core))
    (hF_lf : LocallyFinite (fun i => Set.range (F i).core))
    (hG_lf : LocallyFinite (fun j => Set.range (G j).core))
    (hfin : ∀ i j, {p : SphereS2 × SphereS2 | (F i).core p.1 = (G j).core p.2}.Finite)
    (htrans : ∀ i j (p : SphereS2 × SphereS2), (F i).core p.1 = (G j).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (F i) p.1) (annularSphereLocalCoreMap4D (G j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0)
    (hkronecker : ∀ i j, annularAlgInter orient (F i) (G j) (hfin i j) = if perm i = j then 1 else 0) :
    ∃ (θ_F θ_G : ι → SphereS2) (χ : Type) (pairX : χ → ι) (pairY : χ → κ)
      (x y : χ → Bool → SphereS2),
      (∀ i, (F i).core (θ_F i) = (G (perm i)).core (θ_G i)) ∧
      (∀ i, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (F i) (θ_F i))
        (annularSphereLocalCoreMap4D (G (perm i)) (θ_G i))
        (sphereLocalCoord4D (θ_F i)) (sphereLocalCoord4D (θ_G i)) = 1) ∧
      (∀ k s, (F (pairX k)).core (x k s) = (G (pairY k)).core (y k s)) ∧
      (∀ k s, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (F (pairX k)) (x k s))
        (annularSphereLocalCoreMap4D (G (pairY k)) (y k s))
        (sphereLocalCoord4D (x k s)) (sphereLocalCoord4D (y k s)) = signToInt s) ∧
      (∀ k s, x k s ≠ θ_F (pairX k)) ∧
      (∀ k s, y k s ≠ θ_G (perm.symm (pairY k))) ∧
      (∀ i j (a b : SphereS2), (F i).core a = (G j).core b →
        (perm i = j → (a, b) ≠ (θ_F i, θ_G i)) →
        ∃ k s, (pairX k, x k s) = (i, a) ∧ (pairY k, y k s) = (j, b)) ∧
      Function.Injective (fun q : χ × Bool => (pairX q.1, x q.1 q.2)) ∧
      Function.Injective (fun q : χ × Bool => (pairY q.1, y q.1 q.2)) ∧
      (∀ i, {k : χ | pairX k = i}.Finite) ∧
      (∀ j, {k : χ | pairY k = j}.Finite) := by
  let X : ι → κ → Set (SphereS2 × SphereS2) := fun i j => {q | (F i).core q.1 = (G j).core q.2}
  let sig (i : ι) (j : κ) (q : X i j) : ℤ :=
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (F i) q.1.1)
      (annularSphereLocalCoreMap4D (G j) q.1.2)
      (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
  have hsig_pm (i : ι) (j : κ) (q : X i j) : sig i j q = 1 ∨ sig i j q = -1 :=
    manifoldTransverseSign4D_eq_pm_one_s3b orient (htrans i j q.1 q.2)
  letI (i : ι) (j : κ) : Fintype (X i j) := (hfin i j).fintype
  have hdiag_ex (i : ι) : ∃ q : X i (perm i), sig i (perm i) q = 1 := by
    by_contra hno
    push Not at hno
    have hle : ∀ q : X i (perm i), sig i (perm i) q ≤ 0 := fun q => by
      rcases hsig_pm i (perm i) q with h | h
      · exact (hno q h).elim
      · linarith
    have hsum_le : ∑ q : X i (perm i), sig i (perm i) q ≤ 0 :=
      Finset.sum_nonpos fun q _ => hle q
    have hsum1 : ∑ q : X i (perm i), sig i (perm i) q = 1 := by
      simpa [annularAlgInter, X, sig] using hkronecker i (perm i)
    linarith
  let θ_F : ι → SphereS2 := fun i => (Classical.choose (hdiag_ex i)).1.1
  let θ_G : ι → SphereS2 := fun i => (Classical.choose (hdiag_ex i)).1.2
  have hθ_eq (i : ι) : (F i).core (θ_F i) = (G (perm i)).core (θ_G i) := (Classical.choose (hdiag_ex i)).2
  have hθ_sgn (i : ι) : sig i (perm i) (Classical.choose (hdiag_ex i)) = 1 := Classical.choose_spec (hdiag_ex i)
  have hG_uniq {i : ι} {j j' : κ} {a b b' : SphereS2}
      (h1 : (F i).core a = (G j).core b) (h2 : (F i).core a = (G j').core b') : (j, b) = (j', b') := by
    have hj : j = j' := by
      by_contra hne
      exact Set.disjoint_left.mp (hG_disj hne) ⟨b, h1.symm⟩ ⟨b', h2.symm⟩
    subst j'
    exact Prod.ext rfl (hG_inj j (h1.symm.trans h2))
  have hF_uniq {i i' : ι} {j : κ} {a a' b : SphereS2}
      (h1 : (F i).core a = (G j).core b) (h2 : (F i').core a' = (G j).core b) : (i, a) = (i', a') := by
    have hi : i = i' := by
      by_contra hne
      exact Set.disjoint_left.mp (hF_disj hne) ⟨a, h1⟩ ⟨a', h2⟩
    subst i'
    exact Prod.ext rfl (hF_inj i (h1.trans h2.symm))
  let bsign (i : ι) (j : κ) (q : X i j) : Bool := decide (0 < sig i j q)
  have hs (i : ι) (j : κ) (q : X i j) : signToInt (bsign i j q) = sig i j q := by
    rcases hsig_pm i j q with h | h <;> simp only [bsign, h] <;> decide
  let Ex (i : ι) (j : κ) : Set (X i j) := {q | perm i = j → q.1 ≠ (θ_F i, θ_G i)}
  have hEx_fin (i : ι) (j : κ) : (Ex i j).Finite := Set.toFinite _
  letI (i : ι) (j : κ) : Fintype (Ex i j) := (hEx_fin i j).fintype
  have hsum_all (i : ι) (j : κ) :
      (∑ q : X i j, signToInt (bsign i j q)) = if perm i = j then 1 else 0 := by
    calc (∑ q : X i j, signToInt (bsign i j q))
        = ∑ q : X i j, sig i j q := Finset.sum_congr rfl fun q _ => hs i j q
      _ = annularAlgInter orient (F i) (G j) (hfin i j) := rfl
      _ = _ := hkronecker i j
  have hsum_ex (i : ι) (j : κ) : (∑ q : Ex i j, signToInt (bsign i j q.1)) = 0 := by
    by_cases hij : perm i = j
    · subst j
      let p₀ : X i (perm i) := ⟨(θ_F i, θ_G i), hθ_eq i⟩
      have hsplit : (∑ q : X i (perm i), signToInt (bsign i (perm i) q)) =
          signToInt (bsign i (perm i) p₀) +
          ∑ q ∈ Finset.univ.erase p₀, signToInt (bsign i (perm i) q) :=
        (Finset.add_sum_erase Finset.univ (fun q : X i (perm i) => signToInt (bsign i (perm i) q))
          (Finset.mem_univ p₀)).symm
      let e : {q : X i (perm i) // q ∈ Finset.univ.erase p₀} ≃ Ex i (perm i) :=
        { toFun := fun q => ⟨q.1, fun _ he => (Finset.mem_erase.mp q.2).1 (Subtype.ext he)⟩
          invFun := fun q => ⟨q.1, Finset.mem_erase.mpr ⟨fun he => q.2 rfl (congrArg Subtype.val he), Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq : (∑ q ∈ Finset.univ.erase p₀, signToInt (bsign i (perm i) q)) =
          ∑ q : Ex i (perm i), signToInt (bsign i (perm i) q.1) := by
        rw [← Finset.sum_attach (Finset.univ.erase p₀)]
        exact Fintype.sum_equiv e (fun q => signToInt (bsign i (perm i) q.1))
          (fun q => signToInt (bsign i (perm i) q.1)) (fun _ => rfl)
      have hp₀ : signToInt (bsign i (perm i) p₀) = 1 := (hs i (perm i) p₀).trans (by
        have hp₀_eq : p₀ = Classical.choose (hdiag_ex i) := Subtype.ext rfl
        rw [hp₀_eq]; exact hθ_sgn i)
      have hall := hsum_all i (perm i)
      simp only [↓reduceIte] at hall
      rw [hsplit, hp₀, heq] at hall
      linarith
    · let e : Ex i j ≃ X i j :=
        { toFun := Subtype.val
          invFun := fun q => ⟨q, fun h => (hij h).elim⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun q => signToInt (bsign i j q.1))
        (fun q => signToInt (bsign i j q)) (fun _ => rfl), hsum_all]
      simp [hij]
  have hEx_bal (i : ι) (j : κ) : IsAlgebraicallyBalanced (Ex i j) (sig i j) := by
    obtain ⟨inv, hinv, _, hopp⟩ :=
      exists_signReversing_involution_of_sum_zero (S := Ex i j) (fun q => bsign i j q.1) (hsum_ex i j)
    refine IsAlgebraicallyBalanced.of_opposite_involution (hEx_fin i j) ?_ inv hinv ?_
    · intro q _; rw [← hs i j q]; cases bsign i j q <;> simp [signToInt]
    · intro q; rw [← hs i j (inv q).1, ← hs i j q.1, hopp q]; cases bsign i j q.1 <;> simp [signToInt]
  let Pos (i : ι) (j : κ) := {q : X i j // q ∈ Ex i j ∧ sig i j q = 1}
  let Neg (i : ι) (j : κ) := {q : X i j // q ∈ Ex i j ∧ sig i j q = -1}
  let e (i : ι) (j : κ) : Pos i j ≃ Neg i j := (hEx_bal i j).2.2.some
  let χ := Σ i : ι, Σ j : κ, Pos i j
  let pt (k : χ) (s : Bool) : X k.1 k.2.1 := if s then k.2.2.1 else (e k.1 k.2.1 k.2.2).1
  have hpt (k : χ) (s : Bool) : pt k s ∈ Ex k.1 k.2.1 := by
    cases s
    · simpa [pt] using (e k.1 k.2.1 k.2.2).2.1
    · simpa [pt] using k.2.2.2.1
  have hsign (k : χ) (s : Bool) : sig k.1 k.2.1 (pt k s) = signToInt s := by
    cases s
    · simpa [pt, signToInt] using (e k.1 k.2.1 k.2.2).2.2
    · simpa [pt, signToInt] using k.2.2.2.2
  have hhit (k : χ) (s : Bool) : (F k.1).core (pt k s).1.1 = (G k.2.1).core (pt k s).1.2 := (pt k s).2
  have hx_diag (k : χ) (s : Bool) : (pt k s).1.1 ≠ θ_F k.1 := by
    intro h
    have h' : (F k.1).core (pt k s).1.1 = (G (perm k.1)).core (θ_G k.1) := h ▸ hθ_eq k.1
    have he := hG_uniq (hhit k s) h'
    exact (hpt k s) (congrArg Prod.fst he).symm (Prod.ext h (congrArg (fun v : κ × SphereS2 => v.2) he))
  have hy_diag (k : χ) (s : Bool) : (pt k s).1.2 ≠ θ_G (perm.symm k.2.1) := by
    intro h
    have h' : (F (perm.symm k.2.1)).core (θ_F (perm.symm k.2.1)) = (G k.2.1).core (pt k s).1.2 := by
      rw [h]; simpa only [perm.apply_symm_apply] using hθ_eq (perm.symm k.2.1)
    have he := hF_uniq (hhit k s) h'
    have hi : k.1 = perm.symm k.2.1 := congrArg Prod.fst he
    have hij : perm k.1 = k.2.1 := (congrArg perm hi).trans (perm.apply_symm_apply _)
    exact (hpt k s) hij (Prod.ext
      ((congrArg (fun v : ι × SphereS2 => v.2) he).trans (congrArg θ_F hi).symm)
      (h.trans (congrArg θ_G hi).symm))
  have hlabel (k l : χ) (s t : Bool) (hi : k.1 = l.1) (hj : k.2.1 = l.2.1) (hp : (pt k s).1 = (pt l t).1) :
      (k, s) = (l, t) := by
    rcases k with ⟨i, j, a⟩; rcases l with ⟨i', j', b⟩
    change i = i' at hi; change j = j' at hj; subst i'; subst j'
    have he : signToInt s = signToInt t :=
      (hsign ⟨i, j, a⟩ s).symm.trans ((congrArg (sig i j) (Subtype.ext hp)).trans (hsign ⟨i, j, b⟩ t))
    have hst : s = t := by cases s <;> cases t <;> simp [signToInt] at he ⊢
    subst t
    cases s
    · have hab : a = b := (e i j).injective (Subtype.ext (Subtype.ext hp)); subst b; rfl
    · have hab : a = b := Subtype.ext (Subtype.ext hp); subst b; rfl
  let J (i : ι) : Set κ := {j | (Set.range (G j).core ∩ Set.range (F i).core).Nonempty}
  let I (j : κ) : Set ι := {i | (Set.range (F i).core ∩ Set.range (G j).core).Nonempty}
  have hJ (i : ι) : (J i).Finite := hG_lf.finite_nonempty_inter_compact (isCompact_annular_core_A7 (F i))
  have hI (j : κ) : (I j).Finite := hF_lf.finite_nonempty_inter_compact (isCompact_annular_core_A7 (G j))
  have hfin_pos (i : ι) (j : κ) : Finite (Pos i j) :=
    (Set.toFinite _ : Set.Finite {q : X i j | q ∈ Ex i j ∧ sig i j q = 1}).to_subtype
  have hfinX (i : ι) : {k : χ | k.1 = i}.Finite := by
    haveI : Finite (J i) := (hJ i).to_subtype
    haveI : ∀ j : J i, Finite (Pos i j.1) := fun j => hfin_pos i j.1
    refine (Set.finite_range (fun q : Σ j : J i, Pos i j.1 => (⟨i, q.1.1, q.2⟩ : χ))).subset ?_
    rintro ⟨a, j, q⟩ h; change a = i at h; subst a
    exact ⟨⟨⟨j, ⟨_, ⟨_, q.1.2.symm⟩, ⟨_, rfl⟩⟩⟩, q⟩, rfl⟩
  have hfinY (j : κ) : {k : χ | k.2.1 = j}.Finite := by
    haveI : Finite (I j) := (hI j).to_subtype
    haveI : ∀ i : I j, Finite (Pos i.1 j) := fun i => hfin_pos i.1 j
    refine (Set.finite_range (fun q : Σ i : I j, Pos i.1 j => (⟨q.1.1, j, q.2⟩ : χ))).subset ?_
    rintro ⟨i, b, q⟩ h; change b = j at h; subst b
    exact ⟨⟨⟨i, ⟨_, ⟨_, rfl⟩, ⟨_, q.1.2.symm⟩⟩⟩, q⟩, rfl⟩
  refine ⟨θ_F, θ_G, χ, fun k => k.1, fun k => k.2.1, fun k s => (pt k s).1.1, fun k s => (pt k s).1.2,
    hθ_eq, hθ_sgn, hhit, hsign, hx_diag, hy_diag, ?_, ?_, ?_, hfinX, hfinY⟩
  · intro i j a b hEq hne
    let q : X i j := ⟨(a, b), hEq⟩
    have hm : q ∈ Ex i j := hne
    rcases (hEx_bal i j).2.1 q hm with hpos | hneg
    · exact ⟨⟨i, j, ⟨q, hm, hpos⟩⟩, true, rfl, rfl⟩
    · let q' : Neg i j := ⟨q, hm, hneg⟩
      refine ⟨⟨i, j, (e i j).symm q'⟩, false, ?_, ?_⟩
      · change (i, (e i j ((e i j).symm q')).1.1.1) = (i, a); rw [Equiv.apply_symm_apply]
      · change (j, (e i j ((e i j).symm q')).1.1.2) = (j, b); rw [Equiv.apply_symm_apply]
  · rintro ⟨k, s⟩ ⟨l, t⟩ heq
    have hi : k.1 = l.1 := congrArg Prod.fst heq
    have hx : (pt k s).1.1 = (pt l t).1.1 := congrArg (fun v : ι × SphereS2 => v.2) heq
    have h' : (F k.1).core (pt k s).1.1 = (G l.2.1).core (pt l t).1.2 :=
      (congrArg₂ (fun i q => (F i).core q) hi hx).trans (hhit l t)
    have hj := hG_uniq (hhit k s) h'
    exact hlabel k l s t hi (congrArg Prod.fst hj) (Prod.ext hx (congrArg (fun v : κ × SphereS2 => v.2) hj))
  · rintro ⟨k, s⟩ ⟨l, t⟩ heq
    have hj : k.2.1 = l.2.1 := congrArg Prod.fst heq
    have hy : (pt k s).1.2 = (pt l t).1.2 := congrArg (fun v : κ × SphereS2 => v.2) heq
    have h' : (F l.1).core (pt l t).1.1 = (G k.2.1).core (pt k s).1.2 :=
      (hhit l t).trans (congrArg₂ (fun j q => (G j).core q) hj hy).symm
    have hi := hF_uniq (hhit k s) h'
    exact hlabel k l s t (congrArg Prod.fst hi) hj (Prod.ext (congrArg (fun v : ι × SphereS2 => v.2) hi) hy)

end GeneralExcessPartition

/-! ## Part 3 — Pairwise-Disjoint Whitney Collar System on `(F, G)` -/

section DualCollarSystem

/-- Complete globally separated Whitney collar system for all excess pairs between a fixed sphere
family `F` (`parabSheetF`) and a moved sphere family `G` (`parabSheetG`), avoiding `Obs_avoid`. -/
structure DualCollarSystem_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι κ : Type} (perm : ι ≃ κ)
    (F : ι → AnnularCInfFramedSphere M ∅) (G : κ → AnnularCInfFramedSphere M ∅)
    (Obs_avoid : Set M) (r : M → HalfLine) (C_sph : ℝ) where
  θ_F : ι → SphereS2
  θ_G : ι → SphereS2
  hθ_eq : ∀ i, (F i).core (θ_F i) = (G (perm i)).core (θ_G i)
  hθ_sgn : ∀ i, manifoldTransverseSign4D orient
    (annularSphereLocalCoreMap4D (F i) (θ_F i))
    (annularSphereLocalCoreMap4D (G (perm i)) (θ_G i))
    (sphereLocalCoord4D (θ_F i)) (sphereLocalCoord4D (θ_G i)) = 1
  χ : Type
  hχ_cnt : Countable χ
  pairX : χ → ι
  pairY : χ → κ
  x : χ → Bool → SphereS2
  y : χ → Bool → SphereS2
  hhit : ∀ m s, (F (pairX m)).core (x m s) = (G (pairY m)).core (y m s)
  hcomplete : ∀ i j (a b : SphereS2), (F i).core a = (G j).core b →
    (perm i = j → (a, b) ≠ (θ_F i, θ_G i)) →
    ∃ m s, (pairX m, x m s) = (i, a) ∧ (pairY m, y m s) = (j, b)
  hfinX : ∀ i, {m : χ | pairX m = i}.Finite
  hfinY : ∀ j, {m : χ | pairY m = j}.Finite
  -- Per-pair collar data (fixed `F` on `parabSheetF`, moved `G` on `parabSheetG`)
  p_F : χ → SphereS2
  φ_F : χ → (Euc 2 ≃ₜ Euc 2)
  b_flip : χ → Bool
  hφF_cd : ∀ m, ContDiff ℝ ∞ (φ_F m)
  hφF_inv_cd : ∀ m, ContDiff ℝ ∞ (φ_F m).symm
  p_G : χ → SphereS2
  φ_G : χ → (Euc 2 ≃ₜ Euc 2)
  hφG_cd : ∀ m, ContDiff ℝ ∞ (φ_G m)
  hφG_inv_cd : ∀ m, ContDiff ℝ ∞ (φ_G m).symm
  r_patch : χ → ℝ
  hrpatch : ∀ m, 0 < r_patch m
  hy_pos_G : ∀ m, sphereReflectTo (p_G m) (sphereS2HemispherePlus (φ_G m (WithLp.toLp 2 ![(0 : ℝ), 1]))) = (y m true).1
  hy_neg_G : ∀ m, sphereReflectTo (p_G m) (sphereS2HemispherePlus (φ_G m (WithLp.toLp 2 ![(0 : ℝ), -1]))) = (y m false).1
  hpatch_disj_G : ∀ m₁ m₂, m₁ ≠ m₂ → pairY m₁ = pairY m₂ →
    Disjoint
      ((fun p : Euc 2 => sphereReflectTo (p_G m₁) (sphereS2HemispherePlus (φ_G m₁ p))) ''
        {p : Euc 2 | |p 0| ≤ r_patch m₁ ∧ |p 1| ≤ 1 + r_patch m₁})
      ((fun p : Euc 2 => sphereReflectTo (p_G m₂) (sphereS2HemispherePlus (φ_G m₂ p))) ''
        {p : Euc 2 | |p 0| ≤ r_patch m₂ ∧ |p 1| ≤ 1 + r_patch m₂})
  hpatch_avoid_diag_G : ∀ m, (θ_G (perm.symm (pairY m))).1 ∉
    (fun p : Euc 2 => sphereReflectTo (p_G m) (sphereS2HemispherePlus (φ_G m p))) ''
      {p : Euc 2 | |p 0| ≤ r_patch m ∧ |p 1| ≤ 1 + r_patch m}
  ρ_c : χ → ℝ
  Φ_col : χ → Euc4 → M
  U_col : χ → Set M
  hρc_pos : ∀ m, 0 < ρ_c m
  hρc_lt : ∀ m, ρ_c m < 1 / 4
  hU_open : ∀ m, IsOpen (U_col m)
  hU_cpt : ∀ m, IsCompact (closure (U_col m))
  hU_pw : Pairwise (Disjoint on fun m => closure (U_col m))
  hU_lf : LocallyFinite (fun m => closure (U_col m))
  hU_diam : ∀ m, ∀ w ∈ closure (U_col m),
    dist (r w) (r ((F (pairX m)).core (x m true))) < 2 * C_sph + 1
  hU_disj_obs : ∀ m, Disjoint (closure (U_col m)) Obs_avoid
  hU_disj_otherF : ∀ m i', i' ≠ pairX m → Disjoint (closure (U_col m)) (Set.range (F i').core)
  hU_disj_otherG : ∀ m j', j' ≠ pairY m → Disjoint (closure (U_col m)) (Set.range (G j').core)
  hΦ_sm : ∀ m, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col m) (Metric.thickening (ρ_c m) parabLensBdry4D)
  hΦ_inj : ∀ m, Set.InjOn (Φ_col m) (Metric.thickening (ρ_c m) parabLensBdry4D)
  hΦ_bij : ∀ m, ∀ z ∈ Metric.thickening (ρ_c m) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col m z) ∘ Φ_col m) z)
  hΦ_U : ∀ m, Φ_col m '' Metric.thickening (ρ_c m) parabLensBdry4D ⊆ U_col m
  hΦ_F_eq : ∀ m, ∀ s t : ℝ, |s| ≤ 1 + ρ_c m / 4 → |t| < ρ_c m / 4 →
    Φ_col m (parabSheetF (WithLp.toLp 2 ![s, t])) =
      (F (pairX m)).extMap (sphereReflectTo (p_F m) (sphereS2HemispherePlus
        (φ_F m (flipEuc2 (b_flip m) (WithLp.toLp 2 ![s, t])))), 0)
  hΦ_F_in_F : ∀ m, ∀ s t : ℝ, |s| ≤ 1 + ρ_c m / 4 → |t| < ρ_c m / 4 →
    Φ_col m (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (F (pairX m)).core
  hΦ_G_match : ∀ m, ∀ t s : ℝ, |s| ≤ 1 + min (ρ_c m / 4) (r_patch m) → |t| < min (ρ_c m / 4) (r_patch m) →
    (G (pairY m)).core ⟨sphereReflectTo (p_G m) (sphereS2HemispherePlus (φ_G m (WithLp.toLp 2 ![t, s]))),
      sphereReflectTo_mem_sphere (p_G m) (sphereS2HemispherePlus_mem_sphere _)⟩ =
    Φ_col m (parabSheetG (WithLp.toLp 2 ![t, s]))
  hSbot_col : ∀ m, ∀ z ∈ Metric.thickening (ρ_c m) parabLensBdry4D,
    Φ_col m z ∈ Set.range (F (pairX m)).core → ∃ q : Euc 2, z = parabSheetF q
  hΦ_int_disj : ∀ m, Disjoint (Φ_col m '' (parabLensInt4D ∩ Metric.thickening (ρ_c m) parabLensBdry4D))
    (Set.range (F (pairX m)).core)
  hΦ_top_disj : ∀ m, Disjoint (Φ_col m '' {z ∈ Metric.thickening (ρ_c m) parabLensBdry4D | |z 1| < 1 / 2 ∧ 0 < z 2})
    (Set.range (F (pairX m)).core)

set_option maxHeartbeats 1200000 in
/-- Constructs a complete globally separated `DualCollarSystem_A7` on any two Kronecker-dual
embedded sphere families `(F, G)` avoiding a closed obstacle `Obs_avoid`, together with interior
disjointness of the bottom Whitney arc `s ↦ CS.Φ_col m (parabSheetF (s, 0))` (`-1 < s < 1`) from
`G (CS.pairY m)`. -/
theorem exists_dual_collar_system_with_avoid_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι κ : Type} (perm : ι ≃ κ)
    (F : ι → AnnularCInfFramedSphere M ∅) (G : κ → AnnularCInfFramedSphere M ∅)
    (hF_inj : ∀ i, Function.Injective (F i).core)
    (hF_bij : ∀ i (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F i).framing (u, v)) ∘ annularSphereLocalFramedMap4D (F i) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))))
    (hG_inj : ∀ j, Function.Injective (G j).core)
    (hG_bij : ∀ j (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G j).framing (u, v)) ∘ annularSphereLocalFramedMap4D (G j) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))))
    (hF_disj : Pairwise (Disjoint on fun i => Set.range (F i).core))
    (hG_disj : Pairwise (Disjoint on fun j => Set.range (G j).core))
    (hF_lf : LocallyFinite (fun i => Set.range (F i).core))
    (hG_lf : LocallyFinite (fun j => Set.range (G j).core))
    (hfin : ∀ i j, {p : SphereS2 × SphereS2 | (F i).core p.1 = (G j).core p.2}.Finite)
    (htrans : ∀ i j (p : SphereS2 × SphereS2), (F i).core p.1 = (G j).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (F i) p.1) (annularSphereLocalCoreMap4D (G j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0)
    (hkronecker : ∀ i j, annularAlgInter orient (F i) (G j) (hfin i j) = if perm i = j then 1 else 0)
    {Obs_avoid : Set M} (hObs_cl : IsClosed Obs_avoid)
    (hG_disj_obs : ∀ j, Disjoint (Set.range (G j).core) Obs_avoid)
    (hF_obs_fin : ∀ i, {u : SphereS2 | (F i).core u ∈ Obs_avoid}.Finite)
    {r : M → HalfLine} (hr_cont : Continuous r)
    {C_sph : ℝ} (hCsph_nn : 0 ≤ C_sph)
    (hF_diam : ∀ i u₁ u₂, dist (r ((F i).core u₁)) (r ((F i).core u₂)) ≤ C_sph)
    (hG_diam : ∀ j v₁ v₂, dist (r ((G j).core v₁)) (r ((G j).core v₂)) ≤ C_sph) :
    ∃ CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph,
      ∀ m (s : ℝ), -1 < s → s < 1 →
        CS.Φ_col m (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) ∉ Set.range (G (CS.pairY m)).core := by
  obtain ⟨θ_F, θ_G, χ, pairX, pairY, x, y, hθ_eq, hθ_sgn, hhit, hsign, hx_diag, hy_diag,
    hcomplete, hx_inj, hy_inj, hfinX, hfinY⟩ :=
    exists_excess_partition_for_two_families_A7 orient perm F G hF_inj hG_inj hF_disj hG_disj
      hF_lf hG_lf hfin htrans hkronecker
  let fibX (i : ι) := {m : χ // pairX m = i}
  letI (i : ι) : Fintype (fibX i) := (hfinX i).fintype
  let eX (i : ι) : Fin (Fintype.card (fibX i)) ≃ fibX i := (Fintype.equivFin (fibX i)).symm
  have harcs_F (i : ι) : ∃ (p_F : SphereS2) (R_F : ℝ) (Ψ_F : Euc 2 ≃ₜ Euc 2)
      (y_F : Fin (Fintype.card (fibX i)) → ℝ) (δ_F : ℝ),
      0 < R_F ∧ 0 < δ_F ∧ ContDiff ℝ ∞ Ψ_F ∧ ContDiff ℝ ∞ Ψ_F.symm ∧
      (∀ k, sphereReflectTo p_F (sphereS2HemispherePlus (R_F • Ψ_F (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_F k]))) =
        (x (eX i k).1 false).1) ∧
      (∀ k, sphereReflectTo p_F (sphereS2HemispherePlus (R_F • Ψ_F (WithLp.toLp 2 ![(1 / 4 : ℝ), y_F k]))) =
        (x (eX i k).1 true).1) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + δ_F → |u 1 - y_F k| ≤ δ_F →
        (⟨sphereReflectTo p_F (sphereS2HemispherePlus (R_F • Ψ_F u)),
          sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉
        ({θ_F i} ∪ {u : SphereS2 | (F i).core u ∈ Obs_avoid})) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → 2 * δ_F < |y_F k₁ - y_F k₂|) := by
    let a : Fin (Fintype.card (fibX i)) → SphereS2 := fun k => x (eX i k).1 false
    let b : Fin (Fintype.card (fibX i)) → SphereS2 := fun k => x (eX i k).1 true
    let Z : Set SphereS2 := {θ_F i} ∪ {u : SphereS2 | (F i).core u ∈ Obs_avoid}
    have hZ_fin : Z.Finite := (Set.finite_singleton _).union (hF_obs_fin i)
    have hnot_obs : ∀ m s, (F (pairX m)).core (x m s) ∉ Obs_avoid := fun m s hmem =>
      Set.disjoint_left.mp (hG_disj_obs (pairY m)) ⟨y m s, (hhit m s).symm⟩ hmem
    have ha_Z : ∀ k, a k ∉ Z := fun k hmem => by
      rcases hmem with h1 | h2
      · exact hx_diag (eX i k).1 false ((eX i k).2.symm ▸ h1)
      · exact hnot_obs (eX i k).1 false ((eX i k).2.symm ▸ h2)
    have hb_Z : ∀ k, b k ∉ Z := fun k hmem => by
      rcases hmem with h1 | h2
      · exact hx_diag (eX i k).1 true ((eX i k).2.symm ▸ h1)
      · exact hnot_obs (eX i k).1 true ((eX i k).2.symm ▸ h2)
    have ha_inj : Function.Injective a := fun k₁ k₂ hEq => by
      have h1 : (pairX (eX i k₁).1, x (eX i k₁).1 false) = (pairX (eX i k₂).1, x (eX i k₂).1 false) :=
        Prod.ext ((eX i k₁).2.trans (eX i k₂).2.symm) hEq
      have h2 := @hx_inj ((eX i k₁).1, false) ((eX i k₂).1, false) h1
      exact (eX i).injective (Subtype.ext (congrArg Prod.fst h2))
    have hb_inj : Function.Injective b := fun k₁ k₂ hEq => by
      have h1 : (pairX (eX i k₁).1, x (eX i k₁).1 true) = (pairX (eX i k₂).1, x (eX i k₂).1 true) :=
        Prod.ext ((eX i k₁).2.trans (eX i k₂).2.symm) hEq
      have h2 := @hx_inj ((eX i k₁).1, true) ((eX i k₂).1, true) h1
      exact (eX i).injective (Subtype.ext (congrArg Prod.fst h2))
    have hab : ∀ k₁ k₂, a k₁ ≠ b k₂ := fun k₁ k₂ hEq => by
      have h1 : (pairX (eX i k₁).1, x (eX i k₁).1 false) = (pairX (eX i k₂).1, x (eX i k₂).1 true) :=
        Prod.ext ((eX i k₁).2.trans (eX i k₂).2.symm) hEq
      have h2 := @hx_inj ((eX i k₁).1, false) ((eX i k₂).1, true) h1
      exact Bool.noConfusion (congrArg Prod.snd h2)
    obtain ⟨p_F, R_F, Ψ_F, y_F, δ_F, hRF, hδF, hΨ_cd, hΨ_inv, _, ha_eq, hb_eq, hrect, hsep⟩ :=
      exists_pairwiseDisjoint_arcs_in_sphereS2 a b hZ_fin ha_Z hb_Z ha_inj hb_inj hab
    exact ⟨p_F, R_F, Ψ_F, y_F, δ_F, hRF, hδF, hΨ_cd, hΨ_inv, ha_eq, hb_eq, hrect, hsep⟩
  let fibY (j : κ) := {m : χ // pairY m = j}
  letI (j : κ) : Fintype (fibY j) := (hfinY j).fintype
  let eY (j : κ) : Fin (Fintype.card (fibY j)) ≃ fibY j := (Fintype.equivFin (fibY j)).symm
  have harcs_G (j : κ) : ∃ (p_G : SphereS2) (R_G : ℝ) (Ψ_G : Euc 2 ≃ₜ Euc 2)
      (y_G : Fin (Fintype.card (fibY j)) → ℝ) (δ_G : ℝ),
      0 < R_G ∧ 0 < δ_G ∧ ContDiff ℝ ∞ Ψ_G ∧ ContDiff ℝ ∞ Ψ_G.symm ∧
      (∀ k, sphereReflectTo p_G (sphereS2HemispherePlus (R_G • Ψ_G (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_G k]))) =
        (y (eY j k).1 false).1) ∧
      (∀ k, sphereReflectTo p_G (sphereS2HemispherePlus (R_G • Ψ_G (WithLp.toLp 2 ![(1 / 4 : ℝ), y_G k]))) =
        (y (eY j k).1 true).1) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + δ_G → |u 1 - y_G k| ≤ δ_G →
        (⟨sphereReflectTo p_G (sphereS2HemispherePlus (R_G • Ψ_G u)),
          sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉
        ({θ_G (perm.symm j)} : Set SphereS2)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → 2 * δ_G < |y_G k₁ - y_G k₂|) := by
    let a : Fin (Fintype.card (fibY j)) → SphereS2 := fun k => y (eY j k).1 false
    let b : Fin (Fintype.card (fibY j)) → SphereS2 := fun k => y (eY j k).1 true
    let Z : Set SphereS2 := {θ_G (perm.symm j)}
    have ha_Z : ∀ k, a k ∉ Z := fun k hmem => hy_diag (eY j k).1 false ((eY j k).2.symm ▸ hmem)
    have hb_Z : ∀ k, b k ∉ Z := fun k hmem => hy_diag (eY j k).1 true ((eY j k).2.symm ▸ hmem)
    have ha_inj : Function.Injective a := fun k₁ k₂ hEq => by
      have h1 : (pairY (eY j k₁).1, y (eY j k₁).1 false) = (pairY (eY j k₂).1, y (eY j k₂).1 false) :=
        Prod.ext ((eY j k₁).2.trans (eY j k₂).2.symm) hEq
      have h2 := @hy_inj ((eY j k₁).1, false) ((eY j k₂).1, false) h1
      exact (eY j).injective (Subtype.ext (congrArg Prod.fst h2))
    have hb_inj : Function.Injective b := fun k₁ k₂ hEq => by
      have h1 : (pairY (eY j k₁).1, y (eY j k₁).1 true) = (pairY (eY j k₂).1, y (eY j k₂).1 true) :=
        Prod.ext ((eY j k₁).2.trans (eY j k₂).2.symm) hEq
      have h2 := @hy_inj ((eY j k₁).1, true) ((eY j k₂).1, true) h1
      exact (eY j).injective (Subtype.ext (congrArg Prod.fst h2))
    have hab : ∀ k₁ k₂, a k₁ ≠ b k₂ := fun k₁ k₂ hEq => by
      have h1 : (pairY (eY j k₁).1, y (eY j k₁).1 false) = (pairY (eY j k₂).1, y (eY j k₂).1 true) :=
        Prod.ext ((eY j k₁).2.trans (eY j k₂).2.symm) hEq
      have h2 := @hy_inj ((eY j k₁).1, false) ((eY j k₂).1, true) h1
      exact Bool.noConfusion (congrArg Prod.snd h2)
    obtain ⟨p_G, R_G, Ψ_G, y_G, δ_G, hRG, hδG, hΨ_cd, hΨ_inv, _, ha_eq, hb_eq, hrect, hsep⟩ :=
      exists_pairwiseDisjoint_arcs_in_sphereS2 a b (Set.finite_singleton _) ha_Z hb_Z ha_inj hb_inj hab
    exact ⟨p_G, R_G, Ψ_G, y_G, δ_G, hRG, hδG, hΨ_cd, hΨ_inv, ha_eq, hb_eq, hrect, hsep⟩
  let pF (i : ι) := Classical.choose (harcs_F i)
  let RF (i : ι) := Classical.choose (Classical.choose_spec (harcs_F i))
  let ΨF (i : ι) := Classical.choose (Classical.choose_spec (Classical.choose_spec (harcs_F i)))
  let yF (i : ι) := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (harcs_F i))))
  let δF (i : ι) := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (harcs_F i)))))
  have hF_spec (i : ι) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (harcs_F i)))))
  let pG (j : κ) := Classical.choose (harcs_G j)
  let RG (j : κ) := Classical.choose (Classical.choose_spec (harcs_G j))
  let ΨG (j : κ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (harcs_G j)))
  let yG (j : κ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (harcs_G j))))
  let δG (j : κ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (harcs_G j)))))
  have hG_spec (j : κ) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (harcs_G j)))))
  let kX (m : χ) : Fin (Fintype.card (fibX (pairX m))) := (eX (pairX m)).symm ⟨m, rfl⟩
  let kY (m : χ) : Fin (Fintype.card (fibY (pairY m))) := (eY (pairY m)).symm ⟨m, rfl⟩
  have hkX_eq (m : χ) : (eX (pairX m) (kX m)).1 = m := congrArg Subtype.val ((eX (pairX m)).apply_symm_apply ⟨m, rfl⟩)
  have hkY_eq (m : χ) : (eY (pairY m) (kY m)).1 = m := congrArg Subtype.val ((eY (pairY m)).apply_symm_apply ⟨m, rfl⟩)
  let φ_F (m : χ) : Euc 2 ≃ₜ Euc 2 := stripChartDiffeo_A7 (RF (pairX m)) (hF_spec (pairX m)).1 (ΨF (pairX m)) (yF (pairX m) (kX m)) false
  let φ_G (m : χ) : Euc 2 ≃ₜ Euc 2 := stripChartDiffeo_A7 (RG (pairY m)) (hG_spec (pairY m)).1 (ΨG (pairY m)) (yG (pairY m) (kY m)) true
  let r_patch (m : χ) : ℝ := min (δG (pairY m) / 2) (1 / 8)
  have hrpatch_pos (m : χ) : 0 < r_patch m := lt_min (half_pos (hG_spec (pairY m)).2.1) (by norm_num)
  let Ψ_F_m (m : χ) : Euc 2 → Euc 3 := fun q => sphereReflectTo (pF (pairX m)) (sphereS2HemispherePlus (φ_F m q))
  let Ψ_G_m (m : χ) : Euc 2 → Euc 3 := fun q => sphereReflectTo (pG (pairY m)) (sphereS2HemispherePlus (φ_G m q))
  have hΨGm_inj (m : χ) : Function.Injective (Ψ_G_m m) :=
    (Function.Involutive.injective (sphereReflectTo_involutive _)).comp (sphereS2HemispherePlus_injective.comp (φ_G m).injective)
  have hΨFm_inj (m : χ) : Function.Injective (Ψ_F_m m) :=
    (Function.Involutive.injective (sphereReflectTo_involutive _)).comp (sphereS2HemispherePlus_injective.comp (φ_F m).injective)
  -- Non-dependent disjointness helpers on a fixed sphere `j : κ` or `i : ι`
  have hpatch_disj_G_aux (j : κ) (m₁ m₂ : χ) (hm₁ : pairY m₁ = j) (hm₂ : pairY m₂ = j) (hne : m₁ ≠ m₂) :
      Disjoint (Ψ_G_m m₁ '' {q : Euc 2 | |q 0| ≤ r_patch m₁ ∧ |q 1| ≤ 1 + r_patch m₁})
        (Ψ_G_m m₂ '' {q : Euc 2 | |q 0| ≤ r_patch m₂ ∧ |q 1| ≤ 1 + r_patch m₂}) := by
    let k₁ : Fin (Fintype.card (fibY j)) := (eY j).symm ⟨m₁, hm₁⟩
    let k₂ : Fin (Fintype.card (fibY j)) := (eY j).symm ⟨m₂, hm₂⟩
    have hk_ne : k₁ ≠ k₂ := fun h => hne (by
      have h1 := congrArg (fun k => (eY j k).1) h
      simpa only [k₁, k₂, Equiv.apply_symm_apply] using h1)
    have hEq1 : ∀ q, Ψ_G_m m₁ q = sphereReflectTo (pG j) (sphereS2HemispherePlus (RG j • ΨG j (stage3ArcAffine (yG j k₁) true q))) := by
      intro q; cases hm₁; rfl
    have hEq2 : ∀ q, Ψ_G_m m₂ q = sphereReflectTo (pG j) (sphereS2HemispherePlus (RG j • ΨG j (stage3ArcAffine (yG j k₂) true q))) := by
      intro q; cases hm₂; rfl
    have hr1 : r_patch m₁ ≤ δG j / 2 := by cases hm₁; exact min_le_left _ _
    have hr2 : r_patch m₂ ≤ δG j / 2 := by cases hm₂; exact min_le_left _ _
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    rw [hEq1 q₁, hEq2 q₂] at hEq
    have hinj : Function.Injective (fun u : Euc 2 => sphereReflectTo (pG j) (sphereS2HemispherePlus (RG j • ΨG j u))) :=
      (Function.Involutive.injective (sphereReflectTo_involutive _)).comp (sphereS2HemispherePlus_injective.comp
        ((smul_right_injective (Euc 2) (hG_spec j).1.ne').comp (ΨG j).injective))
    have hst := hinj hEq.symm
    have h1 : (stage3ArcAffine (yG j k₁) true q₁) 1 = (stage3ArcAffine (yG j k₂) true q₂) 1 :=
      congrArg (fun v : Euc 2 => v 1) hst
    simp [stage3ArcAffine] at h1
    have hsep := (hG_spec j).2.2.2.2.2.2.2 k₁ k₂ hk_ne
    have hdiff : |yG j k₁ - yG j k₂| ≤ |q₁ 0| + |q₂ 0| := by
      rw [show yG j k₁ - yG j k₂ = q₂ 0 - q₁ 0 by linarith]
      exact (abs_sub _ _).trans (by linarith)
    linarith [(hG_spec j).2.1, hq₁.1.trans hr1, hq₂.1.trans hr2]
  have hpatch_disj_G : ∀ m₁ m₂, m₁ ≠ m₂ → pairY m₁ = pairY m₂ →
      Disjoint (Ψ_G_m m₁ '' {q : Euc 2 | |q 0| ≤ r_patch m₁ ∧ |q 1| ≤ 1 + r_patch m₁})
        (Ψ_G_m m₂ '' {q : Euc 2 | |q 0| ≤ r_patch m₂ ∧ |q 1| ≤ 1 + r_patch m₂}) :=
    fun m₁ m₂ hne hY => hpatch_disj_G_aux (pairY m₁) m₁ m₂ rfl hY.symm hne
  have hαF_disj_same_aux (i : ι) (m₁ m₂ : χ) (hm₁ : pairX m₁ = i) (hm₂ : pairX m₂ = i) (hne : m₁ ≠ m₂) :
      Disjoint (Ψ_F_m m₁ '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m₁) / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m₁) / 2) (1 / 8)})
        (Ψ_F_m m₂ '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m₂) / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m₂) / 2) (1 / 8)}) := by
    let k₁ : Fin (Fintype.card (fibX i)) := (eX i).symm ⟨m₁, hm₁⟩
    let k₂ : Fin (Fintype.card (fibX i)) := (eX i).symm ⟨m₂, hm₂⟩
    have hk_ne : k₁ ≠ k₂ := fun h => hne (by
      have h1 := congrArg (fun k => (eX i k).1) h
      simpa only [k₁, k₂, Equiv.apply_symm_apply] using h1)
    have hEq1 : ∀ q, Ψ_F_m m₁ q = sphereReflectTo (pF i) (sphereS2HemispherePlus (RF i • ΨF i (stage3ArcAffine (yF i k₁) false q))) := by
      intro q; cases hm₁; rfl
    have hEq2 : ∀ q, Ψ_F_m m₂ q = sphereReflectTo (pF i) (sphereS2HemispherePlus (RF i • ΨF i (stage3ArcAffine (yF i k₂) false q))) := by
      intro q; cases hm₂; rfl
    have hr1 : min (δF (pairX m₁) / 2) (1 / 8) ≤ δF i / 2 := by cases hm₁; exact min_le_left _ _
    have hr2 : min (δF (pairX m₂) / 2) (1 / 8) ≤ δF i / 2 := by cases hm₂; exact min_le_left _ _
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    rw [hEq1 q₁, hEq2 q₂] at hEq
    have hinj : Function.Injective (fun u : Euc 2 => sphereReflectTo (pF i) (sphereS2HemispherePlus (RF i • ΨF i u))) :=
      (Function.Involutive.injective (sphereReflectTo_involutive _)).comp (sphereS2HemispherePlus_injective.comp
        ((smul_right_injective (Euc 2) (hF_spec i).1.ne').comp (ΨF i).injective))
    have hst := hinj hEq.symm
    have h1 : (stage3ArcAffine (yF i k₁) false q₁) 1 = (stage3ArcAffine (yF i k₂) false q₂) 1 :=
      congrArg (fun v : Euc 2 => v 1) hst
    simp [stage3ArcAffine] at h1
    have hsep := (hF_spec i).2.2.2.2.2.2.2 k₁ k₂ hk_ne
    have hdiff : |yF i k₁ - yF i k₂| ≤ |q₁ 1| + |q₂ 1| := by
      rw [show yF i k₁ - yF i k₂ = q₂ 1 - q₁ 1 by linarith]
      exact (abs_sub _ _).trans (by linarith)
    linarith [(hF_spec i).2.1, hq₁.2.trans hr1, hq₂.2.trans hr2]
  have hαF_disj_same : ∀ m₁ m₂, m₁ ≠ m₂ → pairX m₁ = pairX m₂ →
      Disjoint (Ψ_F_m m₁ '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m₁) / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m₁) / 2) (1 / 8)})
        (Ψ_F_m m₂ '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m₂) / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m₂) / 2) (1 / 8)}) :=
    fun m₁ m₂ hne hX => hαF_disj_same_aux (pairX m₁) m₁ m₂ rfl hX.symm hne
  have hpatch_avoid_diag_G : ∀ m, (θ_G (perm.symm (pairY m))).1 ∉
      Ψ_G_m m '' {q : Euc 2 | |q 0| ≤ r_patch m ∧ |q 1| ≤ 1 + r_patch m} := by
    rintro m ⟨q, hq, hEq⟩
    let u := stage3ArcAffine (yG (pairY m) (kY m)) true q
    have hu0 : |u 0| ≤ 1 / 4 + δG (pairY m) := by
      change |q 1 / 4| ≤ 1 / 4 + δG (pairY m)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 : |q 1| ≤ 1 + δG (pairY m) / 2 := hq.2.trans (by linarith [min_le_left (δG (pairY m) / 2) (1 / 8)])
      linarith [(hG_spec (pairY m)).2.1]
    have hu1 : |u 1 - yG (pairY m) (kY m)| ≤ δG (pairY m) := by
      change |yG (pairY m) (kY m) + q 0 - yG (pairY m) (kY m)| ≤ δG (pairY m)
      rw [add_sub_cancel_left]
      exact hq.1.trans ((min_le_left _ _).trans (by linarith [(hG_spec (pairY m)).2.1]))
    exact (hG_spec (pairY m)).2.2.2.2.2.2.1 (kY m) u hu0 hu1 (Subtype.ext hEq)
  let α_F (m : χ) (s : ℝ) : M :=
    (F (pairX m)).core ⟨Ψ_F_m m (WithLp.toLp 2 ![s, (0 : ℝ)]),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
  let α_G (m : χ) (s : ℝ) : M :=
    (G (pairY m)).core ⟨Ψ_G_m m (WithLp.toLp 2 ![(0 : ℝ), s]),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
  have hαF_cont (m : χ) : Continuous (α_F m) := by
    have h1 : Continuous (fun s : ℝ => Ψ_F_m m (WithLp.toLp 2 ![s, (0 : ℝ)])) :=
      (continuous_sphereReflectTo _).comp (contDiff_sphereS2HemispherePlus.continuous.comp
        ((φ_F m).continuous.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const]))))
    exact (F (pairX m)).core.continuous.comp (h1.subtype_mk _)
  have hαG_cont (m : χ) : Continuous (α_G m) := by
    have h1 : Continuous (fun s : ℝ => Ψ_G_m m (WithLp.toLp 2 ![(0 : ℝ), s])) :=
      (continuous_sphereReflectTo _).comp (contDiff_sphereS2HemispherePlus.continuous.comp
        ((φ_G m).continuous.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun k => by fin_cases k <;> [exact continuous_const; exact continuous_id]))))
    exact (G (pairY m)).core.continuous.comp (h1.subtype_mk _)
  have hx_neg_m (m : χ) : Ψ_F_m m (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (x m false).1 := by
    have h1 := (hF_spec (pairX m)).2.2.2.2.1 (kX m)
    rw [hkX_eq m] at h1
    have hst : stage3ArcAffine (yF (pairX m) (kX m)) false (WithLp.toLp 2 ![(-1 : ℝ), 0]) =
        WithLp.toLp 2 ![-(1 / 4 : ℝ), yF (pairX m) (kX m)] := by
      ext k; fin_cases k <;> simp [stage3ArcAffine] <;> ring
    change sphereReflectTo (pF (pairX m)) (sphereS2HemispherePlus
      (RF (pairX m) • ΨF (pairX m) (stage3ArcAffine (yF (pairX m) (kX m)) false (WithLp.toLp 2 ![(-1 : ℝ), 0])))) = _
    rw [hst]; exact h1
  have hx_pos_m (m : χ) : Ψ_F_m m (WithLp.toLp 2 ![(1 : ℝ), 0]) = (x m true).1 := by
    have h1 := (hF_spec (pairX m)).2.2.2.2.2.1 (kX m)
    rw [hkX_eq m] at h1
    have hst : stage3ArcAffine (yF (pairX m) (kX m)) false (WithLp.toLp 2 ![(1 : ℝ), 0]) =
        WithLp.toLp 2 ![(1 / 4 : ℝ), yF (pairX m) (kX m)] := by
      ext k; fin_cases k <;> simp [stage3ArcAffine]
    change sphereReflectTo (pF (pairX m)) (sphereS2HemispherePlus
      (RF (pairX m) • ΨF (pairX m) (stage3ArcAffine (yF (pairX m) (kX m)) false (WithLp.toLp 2 ![(1 : ℝ), 0])))) = _
    rw [hst]; exact h1
  have hy_neg_m (m : χ) : Ψ_G_m m (WithLp.toLp 2 ![(0 : ℝ), -1]) = (y m false).1 := by
    have h1 := (hG_spec (pairY m)).2.2.2.2.1 (kY m)
    rw [hkY_eq m] at h1
    have hst : stage3ArcAffine (yG (pairY m) (kY m)) true (WithLp.toLp 2 ![(0 : ℝ), -1]) =
        WithLp.toLp 2 ![-(1 / 4 : ℝ), yG (pairY m) (kY m)] := by
      ext k; fin_cases k <;> simp [stage3ArcAffine] <;> ring
    change sphereReflectTo (pG (pairY m)) (sphereS2HemispherePlus
      (RG (pairY m) • ΨG (pairY m) (stage3ArcAffine (yG (pairY m) (kY m)) true (WithLp.toLp 2 ![(0 : ℝ), -1])))) = _
    rw [hst]; exact h1
  have hy_pos_m (m : χ) : Ψ_G_m m (WithLp.toLp 2 ![(0 : ℝ), 1]) = (y m true).1 := by
    have h1 := (hG_spec (pairY m)).2.2.2.2.2.1 (kY m)
    rw [hkY_eq m] at h1
    have hst : stage3ArcAffine (yG (pairY m) (kY m)) true (WithLp.toLp 2 ![(0 : ℝ), 1]) =
        WithLp.toLp 2 ![(1 / 4 : ℝ), yG (pairY m) (kY m)] := by
      ext k; fin_cases k <;> simp [stage3ArcAffine]
    change sphereReflectTo (pG (pairY m)) (sphereS2HemispherePlus
      (RG (pairY m) • ΨG (pairY m) (stage3ArcAffine (yG (pairY m) (kY m)) true (WithLp.toLp 2 ![(0 : ℝ), 1])))) = _
    rw [hst]; exact h1
  have hαG_int_avoid_allF : ∀ m (s : ℝ), -1 < s → s < 1 → ∀ i', α_G m s ∉ Set.range (F i').core := by
    rintro m s hs1 hs2 i' ⟨a, haEq⟩
    let b : SphereS2 := ⟨Ψ_G_m m (WithLp.toLp 2 ![(0 : ℝ), s]),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
    have hb_in_patch : b.1 ∈ Ψ_G_m m '' {q : Euc 2 | |q 0| ≤ r_patch m ∧ |q 1| ≤ 1 + r_patch m} :=
      ⟨WithLp.toLp 2 ![(0 : ℝ), s], ⟨by simp [(hrpatch_pos m).le], by
        change |s| ≤ 1 + r_patch m; linarith [(abs_lt.mpr ⟨hs1, hs2⟩).le, hrpatch_pos m]⟩, rfl⟩
    have hb_not_diag : perm i' = pairY m → (a, b) ≠ (θ_F i', θ_G i') := by
      intro hij hab
      have hb_eq : b = θ_G (perm.symm (pairY m)) := by
        rw [← hij, perm.symm_apply_apply]; exact congrArg Prod.snd hab
      exact hpatch_avoid_diag_G m (hb_eq ▸ hb_in_patch)
    obtain ⟨m', s', _, hm'Y⟩ := hcomplete i' (pairY m) a b haEq hb_not_diag
    have hYeq : pairY m' = pairY m := congrArg Prod.fst hm'Y
    have hb_eq : y m' s' = b := congrArg Prod.snd hm'Y
    have hm'_eq : m' = m := by
      by_contra hne
      have hy_in : (y m' s').1 ∈ Ψ_G_m m' '' {q : Euc 2 | |q 0| ≤ r_patch m' ∧ |q 1| ≤ 1 + r_patch m'} := by
        cases s'
        · exact ⟨WithLp.toLp 2 ![(0 : ℝ), -1], ⟨by simp [(hrpatch_pos m').le], by simp; linarith [hrpatch_pos m']⟩, hy_neg_m m'⟩
        · exact ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ⟨by simp [(hrpatch_pos m').le], by simp; linarith [hrpatch_pos m']⟩, hy_pos_m m'⟩
      exact Set.disjoint_left.mp (hpatch_disj_G m' m hne hYeq) hy_in (hb_eq ▸ hb_in_patch)
    subst m'
    cases s'
    · have h1 := hΨGm_inj m ((hy_neg_m m).trans (congrArg Subtype.val hb_eq))
      have h2 : (-1 : ℝ) = s := by simpa using congrArg (fun v : Euc 2 => v 1) h1
      linarith
    · have h1 := hΨGm_inj m ((hy_pos_m m).trans (congrArg Subtype.val hb_eq))
      have h2 : (1 : ℝ) = s := by simpa using congrArg (fun v : Euc 2 => v 1) h1
      linarith
  have hαF_int_avoid_allG : ∀ m (s : ℝ), -1 < s → s < 1 → ∀ j', α_F m s ∉ Set.range (G j').core := by
    rintro m s hs1 hs2 j' ⟨b, hbEq⟩
    let a : SphereS2 := ⟨Ψ_F_m m (WithLp.toLp 2 ![s, (0 : ℝ)]),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
    have ha_not_diag : perm (pairX m) = j' → (a, b) ≠ (θ_F (pairX m), θ_G (pairX m)) := by
      intro _ hab
      have ha_eq : a = θ_F (pairX m) := congrArg Prod.fst hab
      let u := stage3ArcAffine (yF (pairX m) (kX m)) false (WithLp.toLp 2 ![s, (0 : ℝ)])
      have hu0 : |u 0| ≤ 1 / 4 + δF (pairX m) := by
        change |s / 4| ≤ 1 / 4 + δF (pairX m)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [(abs_lt.mpr ⟨hs1, hs2⟩).le, (hF_spec (pairX m)).2.1]
      have hu1 : |u 1 - yF (pairX m) (kX m)| ≤ δF (pairX m) := by
        change |yF (pairX m) (kX m) + 0 - yF (pairX m) (kX m)| ≤ δF (pairX m)
        rw [add_zero, sub_self, abs_zero]
        exact (hF_spec (pairX m)).2.1.le
      exact (hF_spec (pairX m)).2.2.2.2.2.2.1 (kX m) u hu0 hu1 (Or.inl ha_eq)
    obtain ⟨m', s', hm'X, _⟩ := hcomplete (pairX m) j' a b hbEq.symm ha_not_diag
    have hXeq : pairX m' = pairX m := congrArg Prod.fst hm'X
    have ha_eq : x m' s' = a := congrArg Prod.snd hm'X
    have hm'_eq : m' = m := by
      by_contra hne
      have hpos' : 0 < min (δF (pairX m') / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m')).2.1) (by norm_num)
      have hpos : 0 < min (δF (pairX m) / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m)).2.1) (by norm_num)
      have hx_in : (x m' s').1 ∈ Ψ_F_m m' '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m') / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m') / 2) (1 / 8)} := by
        cases s'
        · exact ⟨WithLp.toLp 2 ![(-1 : ℝ), 0], ⟨by change |(-1 : ℝ)| ≤ _; rw [abs_neg, abs_one]; linarith,
            by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos'.le⟩, hx_neg_m m'⟩
        · exact ⟨WithLp.toLp 2 ![(1 : ℝ), 0], ⟨by change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith,
            by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos'.le⟩, hx_pos_m m'⟩
      have ha_in : a.1 ∈ Ψ_F_m m '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m) / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m) / 2) (1 / 8)} :=
        ⟨WithLp.toLp 2 ![s, (0 : ℝ)], ⟨by change |s| ≤ _; linarith [(abs_lt.mpr ⟨hs1, hs2⟩).le],
          by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos.le⟩, rfl⟩
      exact Set.disjoint_left.mp (hαF_disj_same m' m hne hXeq) hx_in (ha_eq ▸ ha_in)
    subst m'
    cases s'
    · have h1 := hΨFm_inj m ((hx_neg_m m).trans (congrArg Subtype.val ha_eq))
      have h2 : (-1 : ℝ) = s := by simpa using congrArg (fun v : Euc 2 => v 0) h1
      linarith
    · have h1 := hΨFm_inj m ((hx_pos_m m).trans (congrArg Subtype.val ha_eq))
      have h2 : (1 : ℝ) = s := by simpa using congrArg (fun v : Euc 2 => v 0) h1
      linarith
  let C_whit (m : χ) : Set M := (α_F m '' Set.Icc (-1) 1) ∪ (α_G m '' Set.Icc (-1) 1)
  have hC_cpt (m : χ) : IsCompact (C_whit m) :=
    (isCompact_Icc.image (hαF_cont m)).union (isCompact_Icc.image (hαG_cont m))
  have hC_ne (m : χ) : (C_whit m).Nonempty := ⟨α_F m 0, Or.inl ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hC_sub_FG (m : χ) : C_whit m ⊆ Set.range (F (pairX m)).core ∪ Set.range (G (pairY m)).core := by
    rintro _ (⟨s, _, rfl⟩ | ⟨s, _, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hC_lf : LocallyFinite C_whit := by
    have h1 : LocallyFinite (fun m : χ => Set.range (F (pairX m)).core) :=
      step3_locallyFinite_of_finite_incidence hF_lf pairX hfinX
    have h2 : LocallyFinite (fun m : χ => Set.range (G (pairY m)).core) :=
      step3_locallyFinite_of_finite_incidence hG_lf pairY hfinY
    intro z
    obtain ⟨U₁, hU₁, hf₁⟩ := h1 z
    obtain ⟨U₂, hU₂, hf₂⟩ := h2 z
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hf₁.union hf₂).subset ?_⟩
    rintro m ⟨w, hwC, hwU⟩
    rcases hC_sub_FG m hwC with hF | hG
    · exact Or.inl ⟨w, hF, hwU.1⟩
    · exact Or.inr ⟨w, hG, hwU.2⟩
  have hχ_cnt : Countable χ := countable_of_locallyFinite_nonempty_A7 hC_lf hC_ne
  have hC_pw : Pairwise (Disjoint on C_whit) := by
    intro m₁ m₂ hne
    change Disjoint (C_whit m₁) (C_whit m₂)
    rw [Set.disjoint_left]
    rintro w hw₁ hw₂
    have hFG_eq (m : χ) (s : ℝ) (_hs : s ∈ Set.Icc (-1 : ℝ) 1) :
        (s = -1 → α_F m s = (G (pairY m)).core (y m false) ∧ α_G m s = (F (pairX m)).core (x m false)) ∧
        (s = 1 → α_F m s = (G (pairY m)).core (y m true) ∧ α_G m s = (F (pairX m)).core (x m true)) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h; constructor
        · change (F (pairX m)).core _ = _; rw [show (⟨Ψ_F_m m _, _⟩ : SphereS2) = x m false from Subtype.ext (hx_neg_m m)]; exact hhit m false
        · change (G (pairY m)).core _ = _; rw [show (⟨Ψ_G_m m _, _⟩ : SphereS2) = y m false from Subtype.ext (hy_neg_m m)]; exact (hhit m false).symm
      · subst h; constructor
        · change (F (pairX m)).core _ = _; rw [show (⟨Ψ_F_m m _, _⟩ : SphereS2) = x m true from Subtype.ext (hx_pos_m m)]; exact hhit m true
        · change (G (pairY m)).core _ = _; rw [show (⟨Ψ_G_m m _, _⟩ : SphereS2) = y m true from Subtype.ext (hy_pos_m m)]; exact (hhit m true).symm
    have hF_inj_eq : ∀ {i₁ i₂ : ι}, i₁ = i₂ → ∀ {u v : SphereS2}, (F i₁).core u = (F i₂).core v → u = v :=
      fun hi _ _ h => by subst hi; exact hF_inj _ h
    have hG_inj_eq : ∀ {j₁ j₂ : κ}, j₁ = j₂ → ∀ {u v : SphereS2}, (G j₁).core u = (G j₂).core v → u = v :=
      fun hj _ _ h => by subst hj; exact hG_inj _ h
    rcases hw₁ with ⟨s₁, hs₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩ <;> rcases hw₂ with ⟨s₂, hs₂, hEq⟩ | ⟨s₂, hs₂, hEq⟩
    · have hXeq : pairX m₁ = pairX m₂ := by
        by_contra hneX
        exact Set.disjoint_left.mp (hF_disj hneX) ⟨_, rfl⟩ ⟨_, hEq⟩
      have hpos1 : 0 < min (δF (pairX m₁) / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m₁)).2.1) (by norm_num)
      have hpos2 : 0 < min (δF (pairX m₂) / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m₂)).2.1) (by norm_num)
      have hin1 : Ψ_F_m m₁ (WithLp.toLp 2 ![s₁, (0 : ℝ)]) ∈ Ψ_F_m m₁ '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m₁) / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m₁) / 2) (1 / 8)} :=
        ⟨WithLp.toLp 2 ![s₁, (0 : ℝ)], ⟨by change |s₁| ≤ _; linarith [abs_le.mpr hs₁], by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos1.le⟩, rfl⟩
      have hin2 : Ψ_F_m m₂ (WithLp.toLp 2 ![s₂, (0 : ℝ)]) ∈ Ψ_F_m m₂ '' {q : Euc 2 | |q 0| ≤ 1 + min (δF (pairX m₂) / 2) (1 / 8) ∧ |q 1| ≤ min (δF (pairX m₂) / 2) (1 / 8)} :=
        ⟨WithLp.toLp 2 ![s₂, (0 : ℝ)], ⟨by change |s₂| ≤ _; linarith [abs_le.mpr hs₂], by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos2.le⟩, rfl⟩
      have hpeq : Ψ_F_m m₁ (WithLp.toLp 2 ![s₁, (0 : ℝ)]) = Ψ_F_m m₂ (WithLp.toLp 2 ![s₂, (0 : ℝ)]) :=
        congrArg Subtype.val (hF_inj_eq hXeq hEq.symm)
      exact Set.disjoint_left.mp (hαF_disj_same m₁ m₂ hne hXeq) hin1 (hpeq ▸ hin2)
    · by_cases h1 : s₁ = -1 ∨ s₁ = 1
      · rcases h1 with rfl | rfl
        · have hYeq : pairY m₁ = pairY m₂ := by
            by_contra hneY
            exact Set.disjoint_left.mp (hG_disj hneY) ⟨y m₁ false, ((hFG_eq m₁ (-1) hs₁).1 rfl).1.symm⟩ ⟨_, hEq⟩
          have hyeq : (y m₁ false).1 = Ψ_G_m m₂ (WithLp.toLp 2 ![(0 : ℝ), s₂]) :=
            congrArg Subtype.val (hG_inj_eq hYeq (((hFG_eq m₁ (-1) hs₁).1 rfl).1.symm.trans hEq.symm))
          exact Set.disjoint_left.mp (hpatch_disj_G m₁ m₂ hne hYeq)
            ⟨WithLp.toLp 2 ![(0 : ℝ), -1], ⟨by simp [(hrpatch_pos m₁).le], by change |(-1 : ℝ)| ≤ _; rw [abs_neg, abs_one]; linarith [hrpatch_pos m₁]⟩, hy_neg_m m₁⟩
            ⟨WithLp.toLp 2 ![(0 : ℝ), s₂], ⟨by simp [(hrpatch_pos m₂).le], by change |s₂| ≤ _; linarith [abs_le.mpr hs₂, hrpatch_pos m₂]⟩, hyeq.symm⟩
        · have hYeq : pairY m₁ = pairY m₂ := by
            by_contra hneY
            exact Set.disjoint_left.mp (hG_disj hneY) ⟨y m₁ true, ((hFG_eq m₁ 1 hs₁).2 rfl).1.symm⟩ ⟨_, hEq⟩
          have hyeq : (y m₁ true).1 = Ψ_G_m m₂ (WithLp.toLp 2 ![(0 : ℝ), s₂]) :=
            congrArg Subtype.val (hG_inj_eq hYeq (((hFG_eq m₁ 1 hs₁).2 rfl).1.symm.trans hEq.symm))
          exact Set.disjoint_left.mp (hpatch_disj_G m₁ m₂ hne hYeq)
            ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ⟨by simp [(hrpatch_pos m₁).le], by change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith [hrpatch_pos m₁]⟩, hy_pos_m m₁⟩
            ⟨WithLp.toLp 2 ![(0 : ℝ), s₂], ⟨by simp [(hrpatch_pos m₂).le], by change |s₂| ≤ _; linarith [abs_le.mpr hs₂, hrpatch_pos m₂]⟩, hyeq.symm⟩
      · push Not at h1
        exact hαF_int_avoid_allG m₁ s₁ (lt_of_le_of_ne hs₁.1 (Ne.symm h1.1)) (lt_of_le_of_ne hs₁.2 h1.2)
          (pairY m₂) ⟨_, hEq⟩
    · by_cases h1 : s₁ = -1 ∨ s₁ = 1
      · rcases h1 with rfl | rfl
        · have hXeq : pairX m₁ = pairX m₂ := by
            by_contra hneX
            exact Set.disjoint_left.mp (hF_disj hneX) ⟨x m₁ false, ((hFG_eq m₁ (-1) hs₁).1 rfl).2.symm⟩ ⟨_, hEq⟩
          have hxeq : (x m₁ false).1 = Ψ_F_m m₂ (WithLp.toLp 2 ![s₂, (0 : ℝ)]) :=
            congrArg Subtype.val (hF_inj_eq hXeq (((hFG_eq m₁ (-1) hs₁).1 rfl).2.symm.trans hEq.symm))
          have hpos1 : 0 < min (δF (pairX m₁) / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m₁)).2.1) (by norm_num)
          have hpos2 : 0 < min (δF (pairX m₂) / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m₂)).2.1) (by norm_num)
          exact Set.disjoint_left.mp (hαF_disj_same m₁ m₂ hne hXeq)
            ⟨WithLp.toLp 2 ![(-1 : ℝ), 0], ⟨by change |(-1 : ℝ)| ≤ _; rw [abs_neg, abs_one]; linarith, by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos1.le⟩, hx_neg_m m₁⟩
            ⟨WithLp.toLp 2 ![s₂, (0 : ℝ)], ⟨by change |s₂| ≤ _; linarith [abs_le.mpr hs₂], by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos2.le⟩, hxeq.symm⟩
        · have hXeq : pairX m₁ = pairX m₂ := by
            by_contra hneX
            exact Set.disjoint_left.mp (hF_disj hneX) ⟨x m₁ true, ((hFG_eq m₁ 1 hs₁).2 rfl).2.symm⟩ ⟨_, hEq⟩
          have hxeq : (x m₁ true).1 = Ψ_F_m m₂ (WithLp.toLp 2 ![s₂, (0 : ℝ)]) :=
            congrArg Subtype.val (hF_inj_eq hXeq (((hFG_eq m₁ 1 hs₁).2 rfl).2.symm.trans hEq.symm))
          have hpos1 : 0 < min (δF (pairX m₁) / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m₁)).2.1) (by norm_num)
          have hpos2 : 0 < min (δF (pairX m₂) / 2) (1 / 8) := lt_min (half_pos (hF_spec (pairX m₂)).2.1) (by norm_num)
          exact Set.disjoint_left.mp (hαF_disj_same m₁ m₂ hne hXeq)
            ⟨WithLp.toLp 2 ![(1 : ℝ), 0], ⟨by change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith, by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos1.le⟩, hx_pos_m m₁⟩
            ⟨WithLp.toLp 2 ![s₂, (0 : ℝ)], ⟨by change |s₂| ≤ _; linarith [abs_le.mpr hs₂], by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hpos2.le⟩, hxeq.symm⟩
      · push Not at h1
        exact hαG_int_avoid_allF m₁ s₁ (lt_of_le_of_ne hs₁.1 (Ne.symm h1.1)) (lt_of_le_of_ne hs₁.2 h1.2)
          (pairX m₂) ⟨_, hEq⟩
    · have hYeq : pairY m₁ = pairY m₂ := by
        by_contra hneY
        exact Set.disjoint_left.mp (hG_disj hneY) ⟨_, rfl⟩ ⟨_, hEq⟩
      have hpeq : Ψ_G_m m₁ (WithLp.toLp 2 ![(0 : ℝ), s₁]) = Ψ_G_m m₂ (WithLp.toLp 2 ![(0 : ℝ), s₂]) :=
        congrArg Subtype.val (hG_inj_eq hYeq hEq.symm)
      exact Set.disjoint_left.mp (hpatch_disj_G m₁ m₂ hne hYeq)
        ⟨WithLp.toLp 2 ![(0 : ℝ), s₁], ⟨by simp [(hrpatch_pos m₁).le], by change |s₁| ≤ _; linarith [abs_le.mpr hs₁, hrpatch_pos m₁]⟩, rfl⟩
        ⟨WithLp.toLp 2 ![(0 : ℝ), s₂], ⟨by simp [(hrpatch_pos m₂).le], by change |s₂| ≤ _; linarith [abs_le.mpr hs₂, hrpatch_pos m₂]⟩, hpeq.symm⟩
  let OtherF (m : χ) : Set M := ⋃ i' : {i' : ι // i' ≠ pairX m}, Set.range (F i'.1).core
  let OtherG (m : χ) : Set M := ⋃ j' : {j' : κ // j' ≠ pairY m}, Set.range (G j'.1).core
  have hOtherF_cl (m : χ) : IsClosed (OtherF m) :=
    (hF_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun i' => (isCompact_annular_core_A7 (F i'.1)).isClosed
  have hOtherG_cl (m : χ) : IsClosed (OtherG m) :=
    (hG_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j' => (isCompact_annular_core_A7 (G j'.1)).isClosed
  let O (m : χ) : Set M :=
    {w : M | dist (r w) (r ((F (pairX m)).core (x m true))) < 2 * C_sph + 1} ∩
      Obs_avoidᶜ ∩ (OtherF m)ᶜ ∩ (OtherG m)ᶜ
  have hO_open (m : χ) : IsOpen (O m) :=
    (((isOpen_lt (hr_cont.dist continuous_const) continuous_const).inter hObs_cl.isOpen_compl).inter
      (hOtherF_cl m).isOpen_compl).inter (hOtherG_cl m).isOpen_compl
  have hC_sub_O (m : χ) : C_whit m ⊆ O m := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact (hF_diam (pairX m) _ _).trans_lt (by linarith)
      · let u := stage3ArcAffine (yF (pairX m) (kX m)) false (WithLp.toLp 2 ![s, (0 : ℝ)])
        have hu0 : |u 0| ≤ 1 / 4 + δF (pairX m) := by
          change |s / 4| ≤ 1 / 4 + δF (pairX m)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [abs_le.mpr hs, (hF_spec (pairX m)).2.1]
        have hu1 : |u 1 - yF (pairX m) (kX m)| ≤ δF (pairX m) := by
          change |yF (pairX m) (kX m) + 0 - yF (pairX m) (kX m)| ≤ δF (pairX m)
          rw [add_zero, sub_self, abs_zero]
          exact (hF_spec (pairX m)).2.1.le
        intro hmem
        exact (hF_spec (pairX m)).2.2.2.2.2.2.1 (kX m) u hu0 hu1 (Or.inr hmem)
      · intro hmem
        rcases mem_iUnion.mp hmem with ⟨⟨i', hi'⟩, hi'_mem⟩
        exact Set.disjoint_left.mp (hF_disj hi') hi'_mem ⟨_, rfl⟩
      · intro hmem
        rcases mem_iUnion.mp hmem with ⟨⟨j', hj'⟩, hj'_mem⟩
        by_cases h1 : s = -1 ∨ s = 1
        · rcases h1 with rfl | rfl
          · have hFneg : α_F m (-1) = (G (pairY m)).core (y m false) := by
              change (F (pairX m)).core _ = _
              rw [show (⟨Ψ_F_m m _, _⟩ : SphereS2) = x m false from Subtype.ext (hx_neg_m m)]
              exact hhit m false
            exact Set.disjoint_left.mp (hG_disj hj') hj'_mem ⟨y m false, hFneg.symm⟩
          · have hFpos : α_F m 1 = (G (pairY m)).core (y m true) := by
              change (F (pairX m)).core _ = _
              rw [show (⟨Ψ_F_m m _, _⟩ : SphereS2) = x m true from Subtype.ext (hx_pos_m m)]
              exact hhit m true
            exact Set.disjoint_left.mp (hG_disj hj') hj'_mem ⟨y m true, hFpos.symm⟩
        · push Not at h1
          exact hαF_int_avoid_allG m s (lt_of_le_of_ne hs.1 (Ne.symm h1.1)) (lt_of_le_of_ne hs.2 h1.2) j' hj'_mem
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have h1 := hG_diam (pairY m) ⟨Ψ_G_m m (WithLp.toLp 2 ![(0 : ℝ), s]),
            sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ (y m true)
        rw [← hhit m true] at h1
        exact h1.trans_lt (by linarith)
      · exact fun hmem => Set.disjoint_left.mp (hG_disj_obs (pairY m)) ⟨_, rfl⟩ hmem
      · intro hmem
        rcases mem_iUnion.mp hmem with ⟨⟨i', hi'⟩, hi'_mem⟩
        by_cases h1 : s = -1 ∨ s = 1
        · rcases h1 with rfl | rfl
          · have hGneg : α_G m (-1) = (F (pairX m)).core (x m false) := by
              change (G (pairY m)).core _ = _
              rw [show (⟨Ψ_G_m m _, _⟩ : SphereS2) = y m false from Subtype.ext (hy_neg_m m)]
              exact (hhit m false).symm
            exact Set.disjoint_left.mp (hF_disj hi') hi'_mem ⟨x m false, hGneg.symm⟩
          · have hGpos : α_G m 1 = (F (pairX m)).core (x m true) := by
              change (G (pairY m)).core _ = _
              rw [show (⟨Ψ_G_m m _, _⟩ : SphereS2) = y m true from Subtype.ext (hy_pos_m m)]
              exact (hhit m true).symm
            exact Set.disjoint_left.mp (hF_disj hi') hi'_mem ⟨x m true, hGpos.symm⟩
        · push Not at h1
          exact hαG_int_avoid_allF m s (lt_of_le_of_ne hs.1 (Ne.symm h1.1)) (lt_of_le_of_ne hs.2 h1.2) i' hi'_mem
      · intro hmem
        rcases mem_iUnion.mp hmem with ⟨⟨j', hj'⟩, hj'_mem⟩
        exact Set.disjoint_left.mp (hG_disj hj') hj'_mem ⟨_, rfl⟩
  obtain ⟨U_col, hU_open, hC_sub_U, hclU_sub_O, hU_cpt, hU_pw, hU_lf⟩ :=
    step3_exists_compact_disjoint_neighborhoods C_whit O hC_cpt hC_ne hC_pw hC_lf hO_open hC_sub_O
  have hcol_ex (m : χ) : ∃ (b_flip : Bool) (ρ_c : ℝ) (Φ_col : Euc4 → M),
      0 < ρ_c ∧ ρ_c < min (1 / 4) (r_patch m) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_col m ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          (F (pairX m)).extMap (sphereReflectTo (pF (pairX m)) (sphereS2HemispherePlus
            (φ_F m (flipEuc2 b_flip (WithLp.toLp 2 ![s, t])))), 0)) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          (G (pairY m)).extMap (sphereReflectTo (pG (pairY m)) (sphereS2HemispherePlus
            (φ_G m (WithLp.toLp 2 ![t, s]))), 0)) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D, Φ_col z ∈ Set.range (F (pairX m)).core →
        ∃ q : Euc 2, z = parabSheetF q) ∧
      Disjoint (Φ_col '' (parabLensInt4D ∩ Metric.thickening ρ_c parabLensBdry4D)) (Set.range (F (pairX m)).core) ∧
      Disjoint (Φ_col '' {z ∈ Metric.thickening ρ_c parabLensBdry4D | |z 1| < 1 / 2 ∧ 0 < z 2})
        (Set.range (F (pairX m)).core) :=
    exists_annular_whitney_collar_on_strips_A7 orient (hU_open m)
      (F (pairX m)) (G (pairY m))
      (hF_inj (pairX m)) (hF_bij (pairX m))
      (hG_inj (pairY m)) (hG_bij (pairY m))
      (pF (pairX m)) (hF_spec (pairX m)).1 (ΨF (pairX m))
      (hF_spec (pairX m)).2.2.1 (hF_spec (pairX m)).2.2.2.1 (yF (pairX m) (kX m))
      (pG (pairY m)) (hG_spec (pairY m)).1 (ΨG (pairY m))
      (hG_spec (pairY m)).2.2.1 (hG_spec (pairY m)).2.2.2.1 (yG (pairY m) (kY m))
      (hrpatch_pos m)
      (x m true) (x m false) (y m true) (y m false)
      (hx_pos_m m) (hx_neg_m m) (hy_pos_m m) (hy_neg_m m)
      (hhit m true) (hhit m false)
      (by simpa [signToInt] using hsign m true)
      (by simpa [signToInt] using hsign m false)
      (fun s hs1 hs2 => hαG_int_avoid_allF m s hs1 hs2 (pairX m))
      (fun s hs => hC_sub_U m (Or.inl ⟨s, hs, rfl⟩))
      (fun s hs => hC_sub_U m (Or.inr ⟨s, hs, rfl⟩))
  let b_flip (m : χ) := Classical.choose (hcol_ex m)
  let ρ_c (m : χ) := Classical.choose (Classical.choose_spec (hcol_ex m))
  let Φ_col (m : χ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcol_ex m)))
  have hcol_spec (m : χ) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcol_ex m)))
  refine ⟨{
    θ_F := θ_F
    θ_G := θ_G
    hθ_eq := hθ_eq
    hθ_sgn := hθ_sgn
    χ := χ
    hχ_cnt := hχ_cnt
    pairX := pairX
    pairY := pairY
    x := x
    y := y
    hhit := hhit
    hcomplete := hcomplete
    hfinX := hfinX
    hfinY := hfinY
    p_F := fun m => pF (pairX m)
    φ_F := φ_F
    b_flip := b_flip
    hφF_cd := fun m => stripChartDiffeo_A7_contDiff (hF_spec (pairX m)).1 (hF_spec (pairX m)).2.2.1 (yF (pairX m) (kX m)) false
    hφF_inv_cd := fun m => stripChartDiffeo_A7_symm_contDiff (hF_spec (pairX m)).1 (hF_spec (pairX m)).2.2.2.1 (yF (pairX m) (kX m)) false
    p_G := fun m => pG (pairY m)
    φ_G := φ_G
    hφG_cd := fun m => stripChartDiffeo_A7_contDiff (hG_spec (pairY m)).1 (hG_spec (pairY m)).2.2.1 (yG (pairY m) (kY m)) true
    hφG_inv_cd := fun m => stripChartDiffeo_A7_symm_contDiff (hG_spec (pairY m)).1 (hG_spec (pairY m)).2.2.2.1 (yG (pairY m) (kY m)) true
    r_patch := r_patch
    hrpatch := hrpatch_pos
    hy_pos_G := hy_pos_m
    hy_neg_G := hy_neg_m
    hpatch_disj_G := hpatch_disj_G
    hpatch_avoid_diag_G := hpatch_avoid_diag_G
    ρ_c := ρ_c
    Φ_col := Φ_col
    U_col := U_col
    hρc_pos := fun m => (hcol_spec m).1
    hρc_lt := fun m => lt_of_lt_of_le (hcol_spec m).2.1 (min_le_left _ _)
    hU_open := hU_open
    hU_cpt := hU_cpt
    hU_pw := hU_pw
    hU_lf := hU_lf
    hU_diam := fun m w hw => (hclU_sub_O m hw).1.1.1
    hU_disj_obs := fun m => Set.disjoint_left.mpr fun w hw hobs => (hclU_sub_O m hw).1.1.2 hobs
    hU_disj_otherF := fun m i' hi' => Set.disjoint_left.mpr fun w hw hF =>
      (hclU_sub_O m hw).1.2 (mem_iUnion.mpr ⟨⟨i', hi'⟩, hF⟩)
    hU_disj_otherG := fun m j' hj' => Set.disjoint_left.mpr fun w hw hG =>
      (hclU_sub_O m hw).2 (mem_iUnion.mpr ⟨⟨j', hj'⟩, hG⟩)
    hΦ_sm := fun m => (hcol_spec m).2.2.1
    hΦ_inj := fun m => (hcol_spec m).2.2.2.1
    hΦ_bij := fun m => (hcol_spec m).2.2.2.2.1
    hΦ_U := fun m => (hcol_spec m).2.2.2.2.2.1
    hΦ_F_eq := fun m => (hcol_spec m).2.2.2.2.2.2.1
    hΦ_F_in_F := fun m s t hs ht => by
      have hEq := (hcol_spec m).2.2.2.2.2.2.1 s t hs ht
      change Φ_col m (parabSheetF (WithLp.toLp 2 ![s, t])) = _ at hEq
      rw [hEq]
      refine ⟨⟨sphereReflectTo (pF (pairX m)) (sphereS2HemispherePlus
        (φ_F m (flipEuc2 (b_flip m) (WithLp.toLp 2 ![s, t])))),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩, ?_⟩
      exact ((F (pairX m)).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
    hΦ_G_match := fun m t s hs ht => by
      have hs' : |s| ≤ 1 + ρ_c m / 4 := hs.trans (by linarith [min_le_left (ρ_c m / 4) (r_patch m)])
      have ht' : |t| < ρ_c m / 4 := lt_of_lt_of_le ht (min_le_left _ _)
      have hEq := (hcol_spec m).2.2.2.2.2.2.2.1 t s hs' ht'
      change Φ_col m (parabSheetG (WithLp.toLp 2 ![t, s])) = _ at hEq
      rw [hEq]
      exact ((G (pairY m)).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
    hSbot_col := fun m => (hcol_spec m).2.2.2.2.2.2.2.2.1
    hΦ_int_disj := fun m => (hcol_spec m).2.2.2.2.2.2.2.2.2.1
    hΦ_top_disj := fun m => (hcol_spec m).2.2.2.2.2.2.2.2.2.2 }, ?_⟩
  intro m s hs1 hs2
  have hs_abs : |s| ≤ 1 + ρ_c m / 4 := by
    have hlt : |s| < 1 := abs_lt.mpr ⟨hs1, hs2⟩
    linarith [(hcol_spec m).1]
  have h0_abs : |(0 : ℝ)| < ρ_c m / 4 := by
    rw [abs_zero]; exact div_pos (hcol_spec m).1 (by norm_num)
  have hEq := (hcol_spec m).2.2.2.2.2.2.1 s 0 hs_abs h0_abs
  change Φ_col m (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) =
      (F (pairX m)).extMap (sphereReflectTo (pF (pairX m)) (sphereS2HemispherePlus
        (φ_F m (flipEuc2 (b_flip m) (WithLp.toLp 2 ![s, (0 : ℝ)])))), 0) at hEq
  have hflip : flipEuc2 (b_flip m) (WithLp.toLp 2 ![s, (0 : ℝ)]) = WithLp.toLp 2 ![s, (0 : ℝ)] := by
    cases b_flip m <;> (ext k; fin_cases k <;> simp [flipEuc2])
  change Φ_col m (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) ∉ Set.range (G (pairY m)).core
  rw [hEq, hflip]
  have hcore : (F (pairX m)).extMap (sphereReflectTo (pF (pairX m)) (sphereS2HemispherePlus
      (φ_F m (WithLp.toLp 2 ![s, (0 : ℝ)]))), 0) = α_F m s :=
    (F (pairX m)).extMap_eq ⟨Ψ_F_m m (WithLp.toLp 2 ![s, (0 : ℝ)]),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  rw [hcore]
  exact hαF_int_avoid_allG m s hs1 hs2 (pairY m)

/-- Constructs a complete globally separated `DualCollarSystem_A7` on any two Kronecker-dual
embedded sphere families `(F, G)` avoiding a closed obstacle `Obs_avoid`. -/
theorem exists_dual_collar_system_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι κ : Type} (perm : ι ≃ κ)
    (F : ι → AnnularCInfFramedSphere M ∅) (G : κ → AnnularCInfFramedSphere M ∅)
    (hF_inj : ∀ i, Function.Injective (F i).core)
    (hF_bij : ∀ i (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F i).framing (u, v)) ∘ annularSphereLocalFramedMap4D (F i) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))))
    (hG_inj : ∀ j, Function.Injective (G j).core)
    (hG_bij : ∀ j (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G j).framing (u, v)) ∘ annularSphereLocalFramedMap4D (G j) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))))
    (hF_disj : Pairwise (Disjoint on fun i => Set.range (F i).core))
    (hG_disj : Pairwise (Disjoint on fun j => Set.range (G j).core))
    (hF_lf : LocallyFinite (fun i => Set.range (F i).core))
    (hG_lf : LocallyFinite (fun j => Set.range (G j).core))
    (hfin : ∀ i j, {p : SphereS2 × SphereS2 | (F i).core p.1 = (G j).core p.2}.Finite)
    (htrans : ∀ i j (p : SphereS2 × SphereS2), (F i).core p.1 = (G j).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (F i) p.1) (annularSphereLocalCoreMap4D (G j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0)
    (hkronecker : ∀ i j, annularAlgInter orient (F i) (G j) (hfin i j) = if perm i = j then 1 else 0)
    {Obs_avoid : Set M} (hObs_cl : IsClosed Obs_avoid)
    (hG_disj_obs : ∀ j, Disjoint (Set.range (G j).core) Obs_avoid)
    (hF_obs_fin : ∀ i, {u : SphereS2 | (F i).core u ∈ Obs_avoid}.Finite)
    {r : M → HalfLine} (hr_cont : Continuous r)
    {C_sph : ℝ} (hCsph_nn : 0 ≤ C_sph)
    (hF_diam : ∀ i u₁ u₂, dist (r ((F i).core u₁)) (r ((F i).core u₂)) ≤ C_sph)
    (hG_diam : ∀ j v₁ v₂, dist (r ((G j).core v₁)) (r ((G j).core v₂)) ≤ C_sph) :
    Nonempty (DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph) :=
  let ⟨CS, _⟩ := exists_dual_collar_system_with_avoid_A7 orient perm F G hF_inj hF_bij hG_inj hG_bij
    hF_disj hG_disj hF_lf hG_lf hfin htrans hkronecker hObs_cl hG_disj_obs hF_obs_fin
    hr_cont hCsph_nn hF_diam hG_diam
  ⟨CS⟩

end DualCollarSystem

/-! ## Part 4 — Assemble Framed Immersed Dual Spheres from Clean Whitney Discs -/

section AssembleDualSpheres

/-- Given a `DualCollarSystem_A7` on `(F, G)` and a family of clean Whitney discs `W m` (on shrunk
collar radii `ρ_c' m ≤ ρ_c m`) whose interiors avoid ALL `F_all` and whose full images avoid a
closed obstacle `Obs_disj` (disjoint from `G_all`) with uniform `r`-diameter `≤ C_W`, executes
`exists_dual_whitney_move_finite_patches_A7` on every `G (perm i)` to obtain framed immersed
geometric duals `dual i` for `F i` with locally finite framings! -/
theorem exists_dual_spheres_from_clean_whitney_discs_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M}
    {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (hG_bij : ∀ j (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G j).framing (u, v)) ∘ annularSphereLocalFramedMap4D (G j) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))))
    (hG_framing_lf : LocallyFinite (fun j => Set.range (G j).framing))
    (hF_lf : LocallyFinite (fun i => Set.range (F i).core))
    (hr_prop : IsProperMap r)
    (hCsph_nn : 0 ≤ C_sph)
    (hG_framing_diam : ∀ j (q₁ q₂ : SphereS2 × ClosedD2),
      dist (r ((G j).framing q₁)) (r ((G j).framing q₂)) ≤ C_sph)
    {Obs_disj : Set M} (hObs_disj_cl : IsClosed Obs_disj)
    (hG_disj_obs : ∀ j, Disjoint (Set.range (G j).core) Obs_disj)
    (ρ_c' : CS.χ → ℝ) (hρc'_pos : ∀ m, 0 < ρ_c' m) (hρc'_le : ∀ m, ρ_c' m ≤ CS.ρ_c m)
    (W : ∀ m : CS.χ, WhitneyDiscCore_A7 (ρ_c' m) (CS.Φ_col m))
    (hW_int_disj_F : ∀ m i, Disjoint ((W m).wCore '' parabLensInt2D) (Set.range (F i).core))
    (hW_disj_obs : ∀ m, Disjoint ((W m).wCore '' parabLens2D) Obs_disj)
    {C_W : ℝ} (hCW_nn : 0 ≤ C_W)
    (hW_diam : ∀ m, ∀ z ∈ (W m).Ψ_W '' Metric.thickening (W m).r_W parabLens4D,
      dist (r z) (r ((F (CS.pairX m)).core (CS.x m true))) ≤ C_W) :
    ∃ dual : ι → AnnularCInfFramedSphere M ∅,
      (∀ i, (F i).core (CS.θ_F i) = (dual i).core (CS.θ_G i)) ∧
      (∀ i (u : SphereS2),
        (dual i).core u ∈ (⋃ i', Set.range (F i').core) ∪ Obs_disj → u = CS.θ_G i) ∧
      (∀ i, IsManifoldTransverseAt 4
        (fun u : Euc 2 => (F i).extMap (sphereReflectTo (CS.θ_F i) (sphereS2HemispherePlus u), 0))
        (fun v : Euc 2 => (dual i).extMap (sphereReflectTo (CS.θ_G i) (sphereS2HemispherePlus v), 0))
        0 0) ∧
      (∀ i, ∀ w ∈ Set.range (dual i).framing,
        dist (r w) (r ((G (perm i)).core (CS.θ_G i))) ≤ C_sph + C_W) ∧
      LocallyFinite (fun i => Set.range (dual i).framing) ∧
      (∀ i (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (dual i) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) := by
  have hsingle (i : ι) : ∃ dual_i : AnnularCInfFramedSphere M ∅,
      (F i).core (CS.θ_F i) = dual_i.core (CS.θ_G i) ∧
      (∀ u : SphereS2, dual_i.core u ∈ (⋃ i', Set.range (F i').core) ∪ Obs_disj → u = CS.θ_G i) ∧
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => (F i).extMap (sphereReflectTo (CS.θ_F i) (sphereS2HemispherePlus u), 0))
        (fun v : Euc 2 => dual_i.extMap (sphereReflectTo (CS.θ_G i) (sphereS2HemispherePlus v), 0)) 0 0 ∧
      (∀ w ∈ Set.range dual_i.framing, dist (r w) (r ((G (perm i)).core (CS.θ_G i))) ≤ C_sph + C_W) ∧
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (dual_i.framing (w, v)) ∘ annularSphereLocalFramedMap4D dual_i w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) := by
    let j := perm i
    let fib := {m : CS.χ // CS.pairY m = j}
    let : Fintype fib := (CS.hfinY j).fintype
    let n : ℕ := Fintype.card fib
    let e : Fin n ≃ fib := (Fintype.equivFin fib).symm
    let idx (k : Fin n) : CS.χ := (e k).1
    have hidx_Y (k : Fin n) : CS.pairY (idx k) = j := (e k).2
    have hidx_inj : Function.Injective idx := fun k₁ k₂ h => e.injective (Subtype.ext h)
    let K_other (k : Fin n) : Set M :=
      Obs_disj ∪ ⋃ i' : {i' : ι // i' ≠ CS.pairX (idx k)}, Set.range (F i'.1).core
    let S_bot (k : Fin n) : Set M := Set.range (F (CS.pairX (idx k))).core
    have hKother_cl (k : Fin n) : IsClosed (K_other k) :=
      hObs_disj_cl.union ((hF_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun i' => (isCompact_annular_core_A7 (F i'.1)).isClosed)
    have hSbot_cl (k : Fin n) : IsClosed (S_bot k) := (isCompact_annular_core_A7 _).isClosed
    have hKother_disj_W (k : Fin n) : Disjoint ((W (idx k)).wCore '' parabLens2D) (K_other k) := by
      rw [Set.disjoint_left]
      rintro w ⟨p, hpL, rfl⟩ (hobs | hother)
      · exact Set.disjoint_left.mp (hW_disj_obs (idx k)) ⟨p, hpL, rfl⟩ hobs
      · rcases mem_iUnion.mp hother with ⟨⟨i', hi'⟩, hi'_mem⟩
        by_cases hpInt : p ∈ parabLensInt2D
        · exact Set.disjoint_left.mp (hW_int_disj_F (idx k) i') ⟨p, hpInt, rfl⟩ hi'_mem
        · have hz_bdry : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ parabLensBdry4D := by
            refine ⟨rfl, rfl, hpL.1, ?_⟩
            by_contra hnot
            push Not at hnot
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hnot
            have h1 : |p 0| < 1 := by
              rcases lt_or_eq_of_le hpL.1 with hlt | heq
              · exact hlt
              · exfalso
                have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
                have : p 1 = 0 := by linarith [hpL.2.1, hpL.2.2]
                exact hnot.1 (by linarith)
            exact hpInt ⟨h1, lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hpL.2.2 hnot.2⟩
          have hw_eq : (W (idx k)).wCore p = CS.Φ_col (idx k) (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
            change (W (idx k)).Ψ_W _ = _
            rw [(W (idx k)).eq_topTwist_near_bdry _ (Metric.self_subset_thickening (W (idx k)).hrtop_pos _ hz_bdry),
              topTwistDiffeo_fixes_parabLensBdry4D (W (idx k)).m hz_bdry]
          have hw_U : (W (idx k)).wCore p ∈ closure (CS.U_col (idx k)) := subset_closure <| by
            rw [hw_eq]
            exact CS.hΦ_U (idx k) ⟨_, Metric.self_subset_thickening (CS.hρc_pos (idx k)) _ hz_bdry, rfl⟩
          exact Set.disjoint_left.mp (CS.hU_disj_otherF (idx k) i' hi') hw_U hi'_mem
    have hth_sub (k : Fin n) : Metric.thickening (ρ_c' (idx k)) parabLensBdry4D ⊆
        Metric.thickening (CS.ρ_c (idx k)) parabLensBdry4D := Metric.thickening_mono (hρc'_le (idx k)) _
    obtain ⟨t_0, s_0, dual_i, hbd, hdual_i_bij, havoid, hout, hrng, hgerm⟩ :=
      exists_dual_whitney_move_finite_patches_A7 (G j) (hG_bij j)
        (fun k => ρ_c' (idx k)) (fun k => CS.Φ_col (idx k))
        (fun k => hρc'_pos (idx k)) (fun k => lt_of_le_of_lt (hρc'_le (idx k)) (CS.hρc_lt (idx k)))
        (fun k => (CS.hΦ_sm (idx k)).mono (hth_sub k))
        (fun k => (CS.hΦ_inj (idx k)).mono (hth_sub k))
        (fun k z hz => CS.hΦ_bij (idx k) z (hth_sub k hz))
        (fun k => W (idx k))
        (fun k => CS.p_G (idx k)) (fun k => CS.φ_G (idx k))
        (fun k => CS.hφG_cd (idx k)) (fun k => CS.hφG_inv_cd (idx k))
        (fun k => CS.r_patch (idx k)) (fun k => CS.hrpatch (idx k))
        (fun k t s hs ht => by
          have hs' : |s| ≤ 1 + min (CS.ρ_c (idx k) / 4) (CS.r_patch (idx k)) :=
            hs.trans (by linarith [min_le_min_right (CS.r_patch (idx k)) (div_le_div_of_nonneg_right (hρc'_le (idx k)) (by norm_num : (0 : ℝ) ≤ 4))])
          have ht' : |t| < min (CS.ρ_c (idx k) / 4) (CS.r_patch (idx k)) :=
            lt_of_lt_of_le ht (min_le_min_right _ (div_le_div_of_nonneg_right (hρc'_le (idx k)) (by norm_num : (0 : ℝ) ≤ 4)))
          simpa only [hidx_Y k] using CS.hΦ_G_match (idx k) t s hs' ht')
        (fun k₁ k₂ hne => CS.hpatch_disj_G (idx k₁) (idx k₂) (fun h => hne (hidx_inj h)) ((hidx_Y k₁).trans (hidx_Y k₂).symm))
        K_other S_bot hKother_cl hSbot_cl hKother_disj_W
        (fun k => hW_int_disj_F (idx k) (CS.pairX (idx k)))
        (fun k z hz => CS.hSbot_col (idx k) z (hth_sub k hz))
        (fun k s t hs ht => CS.hΦ_F_in_F (idx k) s t (hs.trans (by linarith [hρc'_le (idx k)])) (lt_of_lt_of_le ht (by linarith [hρc'_le (idx k)])))
    let Ψ_S (k : Fin n) (p : Euc 2) : Euc 3 :=
      sphereReflectTo (CS.p_G (idx k)) (sphereS2HemispherePlus (CS.φ_G (idx k) p))
    have hdiag_out : ∀ k : Fin n, (CS.θ_G i).1 ∉ Ψ_S k '' {p : Euc 2 | |p 0| ≤ t_0 k ∧ |p 1| ≤ s_0 k} := by
      rintro k ⟨p, hp, hEq⟩
      have hsub : (CS.θ_G i).1 ∈ Ψ_S k '' {p : Euc 2 | |p 0| ≤ CS.r_patch (idx k) ∧ |p 1| ≤ 1 + CS.r_patch (idx k)} :=
        ⟨p, ⟨hp.1.trans (hbd k).2.1.le, hp.2.trans (by linarith [(hbd k).2.2.2])⟩, hEq⟩
      have hsym : perm.symm (CS.pairY (idx k)) = i := by rw [hidx_Y k]; exact perm.symm_apply_apply i
      exact CS.hpatch_avoid_diag_G (idx k) (hsym.symm ▸ hsub)
    refine ⟨dual_i, ?_, ?_, ?_, ?_, hdual_i_bij⟩
    · rw [hout (CS.θ_G i) hdiag_out]; exact CS.hθ_eq i
    · intro u hu
      by_cases hin : ∃ k : Fin n, u.1 ∈ Ψ_S k '' {p : Euc 2 | |p 0| ≤ t_0 k ∧ |p 1| ≤ s_0 k}
      · exfalso
        rcases hin with ⟨k, p, hp, hpEq⟩
        have hu_eq : u = ⟨Ψ_S k p, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ :=
          Subtype.ext hpEq.symm
        rw [hu_eq] at hu
        apply havoid k p hp.1 hp.2
        rcases hu with hF_all | hobs
        · rcases mem_iUnion.mp hF_all with ⟨i', hi'⟩
          by_cases hix : i' = CS.pairX (idx k)
          · exact Or.inr (by dsimp only [S_bot]; rwa [← hix])
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i', hix⟩, hi'⟩))
        · exact Or.inl (Or.inl hobs)
      · push Not at hin
        rw [hout u hin] at hu
        rcases hu with hF_all | hobs
        · rcases mem_iUnion.mp hF_all with ⟨i', a, haEq⟩
          by_contra hu_ne
          have hnot_diag : perm i' = j → (a, u) ≠ (CS.θ_F i', CS.θ_G i') := by
            intro hij hab
            have hi'_eq : i' = i := perm.injective hij
            subst hi'_eq
            exact hu_ne (congrArg Prod.snd hab)
          obtain ⟨m, s, _, hmY⟩ := CS.hcomplete i' j a u haEq hnot_diag
          have hm_Y : CS.pairY m = j := congrArg Prod.fst hmY
          have hm_u : CS.y m s = u := congrArg Prod.snd hmY
          let k : Fin n := e.symm ⟨m, hm_Y⟩
          have hidx_k : idx k = m := congrArg Subtype.val (e.apply_symm_apply ⟨m, hm_Y⟩)
          apply hin k
          cases s
          · refine ⟨WithLp.toLp 2 ![(0 : ℝ), -1], ⟨by simp [(hbd k).1.le], by change |(-1 : ℝ)| ≤ _; rw [abs_neg, abs_one]; linarith [(hbd k).2.2.1]⟩, ?_⟩
            dsimp only [Ψ_S]; rw [hidx_k, CS.hy_neg_G m, hm_u]
          · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ⟨by simp [(hbd k).1.le], by change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith [(hbd k).2.2.1]⟩, ?_⟩
            dsimp only [Ψ_S]; rw [hidx_k, CS.hy_pos_G m, hm_u]
        · exact (Set.disjoint_left.mp (hG_disj_obs j) ⟨u, rfl⟩ hobs).elim
    · have hsgn_new : manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (F i) (CS.θ_F i))
          (annularSphereLocalCoreMap4D dual_i (CS.θ_G i))
          (sphereLocalCoord4D (CS.θ_F i)) (sphereLocalCoord4D (CS.θ_G i)) ≠ 0 := by
        have hloc := hgerm (CS.θ_G i) hdiag_out
        have hEq_sgn : manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (F i) (CS.θ_F i))
            (annularSphereLocalCoreMap4D dual_i (CS.θ_G i))
            (sphereLocalCoord4D (CS.θ_F i)) (sphereLocalCoord4D (CS.θ_G i)) =
          manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (F i) (CS.θ_F i))
            (annularSphereLocalCoreMap4D (G j) (CS.θ_G i))
            (sphereLocalCoord4D (CS.θ_F i)) (sphereLocalCoord4D (CS.θ_G i)) := by
          unfold manifoldTransverseSign4D
          dsimp only
          congr 1
          unfold transverseSign transverseDiffMap
          rw [(hloc.fun_comp (chartAt Euc4 _)).fderiv_eq]
        rw [hEq_sgn, CS.hθ_sgn i]; decide
      exact isManifoldTransverseAt_stereo_of_sign_ne_zero_A7 orient (F i) dual_i (CS.θ_F i) (CS.θ_G i)
        (by rw [hout (CS.θ_G i) hdiag_out]; exact CS.hθ_eq i) hsgn_new
    · intro w hw
      rcases hrng hw with hwG | hwW
      · rcases hwG with ⟨q, rfl⟩
        exact (hG_framing_diam j q (CS.θ_G i, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (by linarith)
      · rcases mem_iUnion.mp hwW with ⟨k, hk⟩
        have h1 := hW_diam (idx k) w hk
        have h2 : dist (r ((F (CS.pairX (idx k))).core (CS.x (idx k) true)))
            (r ((G j).core (CS.θ_G i))) ≤ C_sph := by
          rw [CS.hhit (idx k) true, hidx_Y k]
          exact hG_framing_diam j (CS.y (idx k) true, ⟨0, mem_closedBall_self zero_le_one⟩)
            (CS.θ_G i, ⟨0, mem_closedBall_self zero_le_one⟩)
        linarith [dist_triangle (r w) (r ((F (CS.pairX (idx k))).core (CS.x (idx k) true))) (r ((G j).core (CS.θ_G i)))]
  let dual (i : ι) := Classical.choose (hsingle i)
  have hdual_spec (i : ι) := Classical.choose_spec (hsingle i)
  have hdual_lf : LocallyFinite (fun i => Set.range (dual i).framing) :=
    locallyFinite_of_proper_bound_A7 hr_prop
      (hG_framing_lf.comp_injective perm.injective) (add_nonneg hCsph_nn hCW_nn)
      fun i w hw => ⟨(G (perm i)).core (CS.θ_G i), ⟨(CS.θ_G i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        (hdual_spec i).2.2.2.1 w hw⟩
  exact ⟨dual, fun i => (hdual_spec i).1, fun i => (hdual_spec i).2.1,
    fun i => (hdual_spec i).2.2.1, fun i => (hdual_spec i).2.2.2.1, hdual_lf,
    fun i => (hdual_spec i).2.2.2.2⟩

end AssembleDualSpheres

#print axioms countable_of_locallyFinite_nonempty_A7
#print axioms locallyFinite_of_proper_bound_A7
#print axioms isManifoldTransverseAt_of_sign_ne_zero_A7
#print axioms isManifoldTransverseAt_stereo_of_sign_ne_zero_A7
#print axioms exists_excess_partition_for_two_families_A7
#print axioms exists_dual_collar_system_with_avoid_A7
#print axioms exists_dual_collar_system_A7
#print axioms exists_dual_spheres_from_clean_whitney_discs_A7

end Poincare4DModern.Outer
