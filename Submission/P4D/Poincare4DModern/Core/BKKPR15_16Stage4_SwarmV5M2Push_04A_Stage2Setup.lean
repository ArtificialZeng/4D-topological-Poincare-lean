import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_03B_FixedCompactTransverse

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 4A): Stage 2 Induction Setup (`SwarmV5M2Stage2State`)

Defines the fixed-compact Stage 2 induction state `SwarmV5M2Stage2State`, the closed fixed sets
`swarmV5M2Stage2KFix`, the closed obstacle sets `swarmV5M2Stage2ClosedAvoid`, the `Fin.addCases`
disc concatenation helpers (`swarmV5M2AppendDisc`), the base state (`n = 0`), and the global
foreign-body/sym-sphere clearance lemmas extracted from any Stage 2 state.

All declarations use strictly `[propext, Classical.choice, Quot.sound]` with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FinalM2Aux

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
theorem swarmV5M2_isManifoldTransverseAt_symm {f g : Euc 2 → M} {x y : Euc 2}
    (h : IsManifoldTransverseAt 4 f g x y) :
    IsManifoldTransverseAt 4 g f y x := by
  intro hEq
  have h1 := h hEq.symm
  dsimp only [IsManifoldTransverseAt] at h1 ⊢
  rw [hEq, sup_comm]
  exact h1

omit [SecondCountableTopology M] in
theorem swarmV5M2_transverseSign_ne_zero_symm (orient : SmoothOrientation4D M)
    {f g : Euc 2 → M} {x y : Euc 2} (hEq : f x = g y)
    (h : manifoldTransverseSign4D orient f g x y ≠ 0) :
    manifoldTransverseSign4D orient g f y x ≠ 0 := by
  rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq.symm]
  exact swarmV5M2_isManifoldTransverseAt_symm
    ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp h)

abbrev swarmV5M2EraseBdy {K' : Set M} {b : FramedDiskBoundary M K'}
    (_D : CInfFramedDisc b) : FramedDiskBoundary M (∅ : Set M) :=
  swarmV5M2WeakenBdy (Set.empty_subset K') b

abbrev swarmV5M2EraseDisc {K' : Set M} {b : FramedDiskBoundary M K'}
    (D : CInfFramedDisc b) : CInfFramedDisc (swarmV5M2EraseBdy D) :=
  swarmV5M2WeakenDisc (Set.empty_subset K') D

abbrev swarmV5M2AppendBdy {n₁ n₂ : ℕ}
    (b₁ : Fin n₁ → FramedDiskBoundary M (∅ : Set M))
    (b₂ : Fin n₂ → FramedDiskBoundary M (∅ : Set M)) (j : Fin (n₁ + n₂)) :
    FramedDiskBoundary M (∅ : Set M) :=
  if h : j.1 < n₁ then b₁ ⟨j.1, h⟩ else b₂ ⟨j.1 - n₁, by omega⟩

abbrev swarmV5M2RebdyDisc {b₁ b₂ : FramedDiskBoundary M (∅ : Set M)}
    (h : b₁.map = b₂.map) (D : CInfFramedDisc b₁) : CInfFramedDisc b₂ where
  framing := D.framing
  agrees_boundary := fun p => (D.agrees_boundary p).trans (congrFun h p)
  disjoint_K := D.disjoint_K
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

def swarmV5M2AppendDisc {n₁ n₂ : ℕ}
    {b₁ : Fin n₁ → FramedDiskBoundary M (∅ : Set M)}
    {b₂ : Fin n₂ → FramedDiskBoundary M (∅ : Set M)}
    (E₁ : ∀ i, CInfFramedDisc (b₁ i)) (E₂ : ∀ i, CInfFramedDisc (b₂ i))
    (j : Fin (n₁ + n₂)) : CInfFramedDisc (swarmV5M2AppendBdy b₁ b₂ j) :=
  if h : j.1 < n₁ then
    swarmV5M2RebdyDisc (by simp only [swarmV5M2AppendBdy, h, ↓reduceDIte]) (E₁ ⟨j.1, h⟩)
  else
    swarmV5M2RebdyDisc (by simp only [swarmV5M2AppendBdy, h, ↓reduceDIte]) (E₂ ⟨j.1 - n₁, by omega⟩)

omit [SecondCountableTopology M] in
theorem swarmV5M2AppendDisc_core_left {n₁ n₂ : ℕ}
    {b₁ : Fin n₁ → FramedDiskBoundary M (∅ : Set M)}
    {b₂ : Fin n₂ → FramedDiskBoundary M (∅ : Set M)}
    (E₁ : ∀ i, CInfFramedDisc (b₁ i)) (E₂ : ∀ i, CInfFramedDisc (b₂ i)) (i : Fin n₁) :
    (swarmV5M2AppendDisc E₁ E₂ (Fin.castAdd n₂ i)).core = (E₁ i).core := by
  have hlt : (Fin.castAdd n₂ i).1 < n₁ := i.2
  ext x
  change (swarmV5M2AppendDisc E₁ E₂ (Fin.castAdd n₂ i)).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  simp only [swarmV5M2AppendDisc, hlt, ↓reduceDIte]; rfl

omit [SecondCountableTopology M] in
theorem swarmV5M2AppendDisc_core_right {n₁ n₂ : ℕ}
    {b₁ : Fin n₁ → FramedDiskBoundary M (∅ : Set M)}
    {b₂ : Fin n₂ → FramedDiskBoundary M (∅ : Set M)}
    (E₁ : ∀ i, CInfFramedDisc (b₁ i)) (E₂ : ∀ i, CInfFramedDisc (b₂ i)) (i : Fin n₂) :
    (swarmV5M2AppendDisc E₁ E₂ (Fin.natAdd n₁ i)).core = (E₂ i).core := by
  have hnot : ¬ (Fin.natAdd n₁ i).1 < n₁ := by simp [Fin.natAdd]
  have hi : (⟨(Fin.natAdd n₁ i).1 - n₁, by omega⟩ : Fin n₂) = i := Fin.ext (by simp [Fin.natAdd])
  ext x
  change (swarmV5M2AppendDisc E₁ E₂ (Fin.natAdd n₁ i)).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  simp only [swarmV5M2AppendDisc, hnot, ↓reduceDIte]
  have hEq : ∀ j₁ j₂ : Fin n₂, j₁ = j₂ → (E₂ j₁).core x = (E₂ j₂).core x := fun _ _ h => by subst h; rfl
  exact hEq _ _ hi

omit [SecondCountableTopology M] in
theorem swarmV5M2AppendDisc_map_left {n₁ n₂ : ℕ}
    {b₁ : Fin n₁ → FramedDiskBoundary M (∅ : Set M)}
    {b₂ : Fin n₂ → FramedDiskBoundary M (∅ : Set M)}
    (E₁ : ∀ i, CInfFramedDisc (b₁ i)) (E₂ : ∀ i, CInfFramedDisc (b₂ i)) (i : Fin n₁) :
    discCoreMap4D (swarmV5M2AppendDisc E₁ E₂ (Fin.castAdd n₂ i)) = discCoreMap4D (E₁ i) := by
  have hlt : (Fin.castAdd n₂ i).1 < n₁ := i.2
  funext u
  change (swarmV5M2AppendDisc E₁ E₂ (Fin.castAdd n₂ i)).extMap (euc2ProdToEuc4 (u, 0)) = _
  simp only [swarmV5M2AppendDisc, hlt, ↓reduceDIte]; rfl

omit [SecondCountableTopology M] in
theorem swarmV5M2AppendDisc_map_right {n₁ n₂ : ℕ}
    {b₁ : Fin n₁ → FramedDiskBoundary M (∅ : Set M)}
    {b₂ : Fin n₂ → FramedDiskBoundary M (∅ : Set M)}
    (E₁ : ∀ i, CInfFramedDisc (b₁ i)) (E₂ : ∀ i, CInfFramedDisc (b₂ i)) (i : Fin n₂) :
    discCoreMap4D (swarmV5M2AppendDisc E₁ E₂ (Fin.natAdd n₁ i)) = discCoreMap4D (E₂ i) := by
  have hnot : ¬ (Fin.natAdd n₁ i).1 < n₁ := by simp [Fin.natAdd]
  have hi : (⟨(Fin.natAdd n₁ i).1 - n₁, by omega⟩ : Fin n₂) = i := Fin.ext (by simp [Fin.natAdd])
  funext u
  change (swarmV5M2AppendDisc E₁ E₂ (Fin.natAdd n₁ i)).extMap (euc2ProdToEuc4 (u, 0)) = _
  simp only [swarmV5M2AppendDisc, hnot, ↓reduceDIte]
  have hEq : ∀ j₁ j₂ : Fin n₂, j₁ = j₂ → discCoreMap4D (E₂ j₁) u = discCoreMap4D (E₂ j₂) u := fun _ _ h => by subst h; rfl
  exact hEq _ _ hi

theorem swarmV5M2_fin_add_cases {n₁ n₂ : ℕ} (j : Fin (n₁ + n₂)) :
    (∃ i : Fin n₁, j = Fin.castAdd n₂ i) ∨ (∃ i : Fin n₂, j = Fin.natAdd n₁ i) := by
  by_cases h : j.1 < n₁
  · exact Or.inl ⟨⟨j.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j.1 - n₁, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩

end FinalM2Aux

section Stage2Setup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

abbrev swarmV5M2Stage2BodySet
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (l : base.B.S3.S.κ) : Set M :=
  (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
    Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing

abbrev swarmV5M2Stage2KFix
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st : SwarmV5M2Stage1Push base pre) (l : base.B.S3.S.κ) : Set (Euc 2) :=
  (Subtype.val '' {x : ClosedD2 | (st.W₁ l).core x ∈ swarmV5M2Stage2BodySet base l}) ∪
    {(pre.x_sym l).1}

abbrev swarmV5M2Stage2ClosedAvoid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st : SwarmV5M2Stage1Push base pre) (l : base.B.S3.S.κ) : Set M :=
  ((base.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf) ∪
  (⋃ m ∈ {m : base.B.S3.S.κ | m ≠ l}, Set.range (base.B.S3.S.outerCollar m).collarMap) ∪
  (⋃ m : base.B.S3.S.κ, swarmV5M2Stage2BodySet base m) ∪
  (⋃ m : base.B.S3.S.κ, ⋃ b : Bool, base.B.S3.pkg.rawMeridianFraming m b ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
  ((base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}) ∪
  (⋃ m ∈ {m : base.B.S3.S.κ | m ≠ l}, (base.B.S3.S.whitney m).core ''
    {x : ClosedD2 | base.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) ∪
  (⋃ k : base.B.S3.S.κ, Set.range (st.sym₀ k).sphere.core)

/-- Inductive Stage 2 state at step `n : ℕ` (updating one disc `l` with `enum l = n`). -/
structure SwarmV5M2Stage2State
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (st : SwarmV5M2Stage1Push base pre)
    (enum : base.B.S3.S.κ → ℕ) (n : ℕ) where
  D : ∀ l, CInfFramedDisc (base.B.S3.S.b_W l)
  V_fix : base.B.S3.S.κ → Set (Euc 2)
  hVf_open : ∀ l, IsOpen (V_fix l)
  hKf_sub : ∀ l, swarmV5M2Stage2KFix st l ⊆ V_fix l
  hVf_map : ∀ l, ∀ u ∈ V_fix l, discCoreMap4D (D l) u = discCoreMap4D (st.W₁ l) u
  hVf_core : ∀ l (x : ClosedD2), x.1 ∈ V_fix l → (D l).core x = (st.W₁ l).core x
  sub : ∀ l, Set.range (D l).framing ⊆ Set.range (st.W₁ l).framing
  band_eq : ∀ l (p : StandardHandle), base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (D l).framing p = (st.W₁ l).framing p
  bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D l).extMap (handleToEuc4 p)) ∘ (D l).extMap) (handleToEuc4 p))
  self_central : ∀ l (x y : ClosedD2), x ≠ y → (D l).core x = (D l).core y →
    ‖x.1‖ < base.B.S3.bandStart l ∧ ‖y.1‖ < base.B.S3.bandStart l ∧
      x.1 ∉ swarmV5M2Stage2KFix st l ∧ y.1 ∉ swarmV5M2Stage2KFix st l
  cl_avoid : ∀ l (x : ClosedD2), ‖x.1‖ < base.B.S3.bandStart l →
    x.1 ∉ swarmV5M2Stage2KFix st l → (D l).core x ∉ swarmV5M2Stage2ClosedAvoid st l
  self_tr : ∀ l, enum l < n → ∀ x y : ClosedD2, x ≠ y → (D l).core x = (D l).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D l)) (discCoreMap4D (D l)) x.1 y.1 ≠ 0
  pair_tr : ∀ k l, enum k < n → enum l < n → k ≠ l → ∀ x y : ClosedD2,
    (D k).core x = (D l).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k)) (discCoreMap4D (D l)) x.1 y.1 ≠ 0
  no_triple : ∀ k l m (x y z : ClosedD2),
    enum k < n → enum l < n → enum m < n →
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (D k).core x = (D l).core y → (D k).core x ≠ (D m).core z
  cap_tr : ∀ l, enum l < n → ∀ (k : base.B.S3.S.κ) (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k))
      (discCoreMap4D (D l)) x.1 y.1
  init_ge : ∀ l, n ≤ enum l → D l = st.W₁ l ∧ V_fix l = Set.univ

theorem swarmV5M2_stage2_KFix_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st : SwarmV5M2Stage1Push base pre) (l : base.B.S3.S.κ) :
    IsClosed (swarmV5M2Stage2KFix st l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have hB_cpt : IsCompact (swarmV5M2Stage2BodySet base l) :=
    (base.B.S3.pkg.lift l).model.toThickened.isCompact_thickening.union
      (isCompact_range (base.B.S3.pkg.lift l).punctureCap.disc.framing.continuous)
  exact ((hB_cpt.isClosed.preimage (st.W₁ l).core.continuous).isCompact.image
    continuous_subtype_val).isClosed.union isClosed_singleton

theorem swarmV5M2_stage2_ClosedAvoid_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st : SwarmV5M2Stage1Push base pre) (l : base.B.S3.S.κ) :
    IsClosed (swarmV5M2Stage2ClosedAvoid st l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := base.B.S3.S.κ
  have h1 : IsClosed ((base.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf) :=
    (isCompact_outerCollarClosedHalf.image (base.B.S3.S.outerCollar l).isEmbedding.continuous).isClosed
  have h2 : IsClosed (⋃ m ∈ {m : κ | m ≠ l}, Set.range (base.B.S3.S.outerCollar m).collarMap) := by
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    have hEq : (⋃ m ∈ {m : κ | m ≠ l}, Set.range (base.B.S3.S.outerCollar m).collarMap) =
        ⋃ m : {m : κ // m ≠ l}, Set.range (base.B.S3.S.outerCollar m.1).collarMap := by ext x; simp
    rw [hEq]
    exact (base.B.S3.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (isCompact_range (base.B.S3.S.outerCollar m.1).isEmbedding.continuous).isClosed
  have h3 : IsClosed (⋃ m : κ, swarmV5M2Stage2BodySet base m) :=
    (base.B.S3.pkg.CC.locally_finite.subset fun m => base.B.S3.pkg.body_and_puncture_subset_imgBall m).isClosed_iUnion
      fun m => ((base.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (base.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have h4 : IsClosed (⋃ m : κ, ⋃ b : Bool, base.B.S3.pkg.rawMeridianFraming m b ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool, base.B.S3.pkg.rawMeridianFraming m b ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
      refine base.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => ?_
      rintro _ ⟨p, hp, rfl⟩
      cases b
      · left; right; exact ⟨p, base.U.meridianA_tubed_outer_eq m p hp⟩
      · right; exact ⟨p, base.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun b => by
      have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
      cases b
      · exact (hdom.image (base.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
      · exact (hdom.image (base.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have h5 : IsClosed ((base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}) :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (base.B.S3.S.whitney l).framing.continuous).isClosed
  have h6 : IsClosed (⋃ m ∈ {m : κ | m ≠ l}, (base.B.S3.S.whitney m).core ''
      {x : ClosedD2 | base.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) := by
    have hEq : (⋃ m ∈ {m : κ | m ≠ l}, (base.B.S3.S.whitney m).core ''
        {x : ClosedD2 | base.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) =
        ⋃ m : {m : κ // m ≠ l}, (base.B.S3.S.whitney m.1).core ''
          {x : ClosedD2 | base.B.S3.bandStart m.1 ≤ ‖(x : Euc 2)‖} := by ext x; simp
    rw [hEq]
    have hlf : LocallyFinite (fun m : {m : κ // m ≠ l} =>
        (base.B.S3.S.whitney m.1).core '' {x : ClosedD2 | base.B.S3.bandStart m.1 ≤ ‖(x : Euc 2)‖}) :=
      (base.B.S3.S.whitney_lf.comp_injective Subtype.val_injective).subset fun m => by
        rintro _ ⟨x, _, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    exact hlf.isClosed_iUnion fun m =>
      ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (base.B.S3.S.whitney m.1).core.continuous).isClosed
  have h7 : IsClosed (⋃ k : κ, Set.range (st.sym₀ k).sphere.core) := by
    have hlf : LocallyFinite (fun k : κ => Set.range (st.sym₀ k).sphere.core) :=
      pre.env_lf.subset fun k =>
        (Set.range_subset_iff.mpr fun q =>
          (st.sym₀ k).framing_subset ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).trans
          (Set.union_subset_union_right _ (Set.image_mono Metric.ball_subset_closedBall))
    exact hlf.isClosed_iUnion fun k => (isCompact_range (st.sym₀ k).sphere.core.continuous).isClosed
  exact (((((h1.union h2).union h3).union h4).union h5).union h6).union h7

theorem swarmV5M2_stage2_W1_clAv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st : SwarmV5M2Stage1Push base pre) (l : base.B.S3.S.κ) (x : ClosedD2)
    (hx_lt : ‖x.1‖ < base.B.S3.bandStart l) (hx_notK : x.1 ∉ swarmV5M2Stage2KFix st l) :
    (st.W₁ l).core x ∉ swarmV5M2Stage2ClosedAvoid st l := by
  intro hMem
  rcases hMem with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact st.hW₁_central_collar l x (hx_lt.trans ((base.B.S3.bandStart_lt_half l).trans (by norm_num))) h1
  · obtain ⟨m, hmne, hm⟩ := Set.mem_iUnion₂.mp h2
    exact Set.disjoint_left.mp (st.hW₁_foreign_collar l m (Ne.symm hmne)) ⟨x, rfl⟩ hm
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h3
    by_cases hml : m = l
    · subst hml; exact hx_notK (Or.inl ⟨x, hm, rfl⟩)
    · exact Set.disjoint_left.mp (st.hW₁_foreign_bodyPunc m l hml) ⟨x, rfl⟩ hm
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h4; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
    exact Set.disjoint_left.mp (st.hW₁_outer_meridian_disj m l b) ⟨x, rfl⟩ hb
  · exact st.hW₁_band_self_avoid l x hx_lt h5
  · obtain ⟨m, hmne, y, hy, hyEq⟩ := Set.mem_iUnion₂.mp h6
    have hy1 : (st.W₁ m).core y = (base.B.S3.S.whitney m).core y :=
      st.hW₁_band_eq m (y, ⟨0, mem_closedBall_self zero_le_one⟩) hy
    exact Set.disjoint_left.mp (st.hW₁_outer_clear m l hmne) ⟨y, hy, hy1.trans hyEq⟩
      ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  · obtain ⟨k, u, huEq⟩ := Set.mem_iUnion.mp h7
    have huniq := st.hW₁_sym_clear l k x u huEq
    exact hx_notK (Or.inr (by rw [huniq.1, huniq.2.1]; rfl))

theorem swarmV5M2_stage2_W1_self_central
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st : SwarmV5M2Stage1Push base pre) (l : base.B.S3.S.κ) (x y : ClosedD2)
    (hne : x ≠ y) (hEq : (st.W₁ l).core x = (st.W₁ l).core y) :
    ‖x.1‖ < base.B.S3.bandStart l ∧ ‖y.1‖ < base.B.S3.bandStart l ∧
      x.1 ∉ swarmV5M2Stage2KFix st l ∧ y.1 ∉ swarmV5M2Stage2KFix st l := by
  have hc := st.hW₁_self_central l x y hne hEq
  refine ⟨hc.1, hc.2, ?_, ?_⟩
  · rintro (⟨x', hx'B, hx'Eq⟩ | hxSym)
    · have hxB : (st.W₁ l).core x ∈ swarmV5M2Stage2BodySet base l := by
        rwa [← (Subtype.ext hx'Eq : x' = x)]
      exact hne (st.hW₁_own_body_no_dp l x y hxB hEq.symm).symm
    · have hxs : x = pre.x_sym l := Subtype.ext hxSym
      have hsy : (st.sym₀ l).sphere.core symHitPole = (st.W₁ l).core y :=
        (st.sym₀ l).hit_eq.trans ((st.hW₁_sym_hit l).symm.trans (hxs ▸ hEq))
      exact hne (hxs.trans (st.hW₁_sym_clear l l y symHitPole hsy).2.1.symm)
  · rintro (⟨y', hy'B, hy'Eq⟩ | hySym)
    · have hyB : (st.W₁ l).core y ∈ swarmV5M2Stage2BodySet base l := by
        rwa [← (Subtype.ext hy'Eq : y' = y)]
      exact hne (st.hW₁_own_body_no_dp l y x hyB hEq)
    · have hys : y = pre.x_sym l := Subtype.ext hySym
      have hsx : (st.sym₀ l).sphere.core symHitPole = (st.W₁ l).core x :=
        (st.sym₀ l).hit_eq.trans ((st.hW₁_sym_hit l).symm.trans (hys ▸ hEq.symm))
      exact hne ((st.hW₁_sym_clear l l x symHitPole hsx).2.1.trans hys.symm)

def swarmV5M2_stage2_initState
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (st : SwarmV5M2Stage1Push base pre) (enum : base.B.S3.S.κ → ℕ) :
    SwarmV5M2Stage2State base pre st enum 0 where
  D := st.W₁
  V_fix := fun _ => Set.univ
  hVf_open := fun _ => isOpen_univ
  hKf_sub := fun _ => Set.subset_univ _
  hVf_map := fun _ _ _ => rfl
  hVf_core := fun _ _ _ => rfl
  sub := fun _ => Set.Subset.rfl
  band_eq := fun _ _ _ => rfl
  bij := st.hW₁_bij
  self_central := swarmV5M2_stage2_W1_self_central st
  cl_avoid := swarmV5M2_stage2_W1_clAv st
  self_tr := fun _ h => (Nat.not_lt_zero _ h).elim
  pair_tr := fun _ _ h => (Nat.not_lt_zero _ h).elim
  no_triple := fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  cap_tr := fun _ h => (Nat.not_lt_zero _ h).elim
  init_ge := fun _ _ => ⟨rfl, rfl⟩

theorem swarmV5M2_stage2_state_foreign_B
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    {st : SwarmV5M2Stage1Push base pre} {enum : base.B.S3.S.κ → ℕ} {n : ℕ}
    (S : SwarmV5M2Stage2State base pre st enum n)
    (m l : base.B.S3.S.κ) (hml : m ≠ l) :
    Disjoint (Set.range (S.D m).core) (swarmV5M2Stage2BodySet base l) := by
  rw [Set.disjoint_left]; rintro _ ⟨y, rfl⟩ hyB
  by_cases hyb : base.B.S3.bandStart m ≤ ‖y.1‖
  · have h1 : (S.D m).core y = (st.W₁ m).core y := S.band_eq m (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
    rw [h1] at hyB; exact Set.disjoint_left.mp (st.hW₁_foreign_bodyPunc l m (Ne.symm hml)) ⟨y, rfl⟩ hyB
  · push Not at hyb
    by_cases hyK : y.1 ∈ swarmV5M2Stage2KFix st m
    · rw [S.hVf_core m y (S.hKf_sub m hyK)] at hyB
      exact Set.disjoint_left.mp (st.hW₁_foreign_bodyPunc l m (Ne.symm hml)) ⟨y, rfl⟩ hyB
    · exact S.cl_avoid m y hyb hyK (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hyB⟩))))))

theorem swarmV5M2_stage2_state_sym_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    {st : SwarmV5M2Stage1Push base pre} {enum : base.B.S3.S.κ → ℕ} {n : ℕ}
    (S : SwarmV5M2Stage2State base pre st enum n)
    (l k : base.B.S3.S.κ) (x : ClosedD2) (u : SphereS2)
    (hEq : (st.sym₀ k).sphere.core u = (S.D l).core x) :
    l = k ∧ x = pre.x_sym k ∧ u = symHitPole := by
  by_cases hxb : base.B.S3.bandStart l ≤ ‖x.1‖
  · have h1 : (S.D l).core x = (st.W₁ l).core x := S.band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
    exact st.hW₁_sym_clear l k x u (hEq.trans h1)
  · push Not at hxb
    by_cases hxK : x.1 ∈ swarmV5M2Stage2KFix st l
    · exact st.hW₁_sym_clear l k x u (hEq.trans (S.hVf_core l x (S.hKf_sub l hxK)))
    · exact False.elim (S.cl_avoid l x hxb hxK (Or.inr (Set.mem_iUnion.mpr ⟨k, u, hEq⟩)))

end Stage2Setup

end Poincare4DModern.Core
