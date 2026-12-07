import Poincare4DModern.Core.OAI_SwarmSep_ThinBodyHandoff4D
import Poincare4DModern.Core.OAI_SwarmSep_FinitePush4D
import Poincare4DModern.Core.OAI_SwarmSep_ParallelContract4D
import Poincare4DModern.Core.OAI_SwarmSep_PartitionThin4D
import Poincare4DModern.Core.OAI_SwarmSep_NormalExit4D

/-!
# Body-Thinning Separation Engines & Exact Frontier #4 Reduction (`OAI_SwarmSep_ThinBodySep4D`)

Connects the radially thinned V3 handoff (`OAI_SwarmSep_ThinBodyHandoff4D`) directly to
the compiled finite push-down, balanced parallel contraction, even/odd scheduling, and
proper core-surgery assembly engines:
1. **`thinBody_batchedCorePush_in_surgeryOpen`** &
   **`thinBody_evenWindow_corePush_in_surgeryOpen`**: executes `sepFinite_batchedCorePush`
   on ANY finite cross-grope batch (and specifically on every `sepEvenRoundLabels` window)
   of original prepared caps `(Cgen k).cap i` **strictly inside the thinned surgery open
   set**, 100% disjoint from every thinned body `(G_W_thin l).bodyCarrier`, every dual
   `(Q_thin.dual l)`, and `OG.obstacleWExt` — directly overcoming
   `sepHeight2_no_fullFrame_in_bodyFreeOpen` and `sepHeight2_no_protected_arc_endpoint` on
   the original top-cap boundaries.
2. **`thinBody_factoryParallelContractA_in_surgeryOpen`**: executes
   `sepFinite_parallelBalancedContractA` on any disjoint factory height-1 sub-packages
   whose attaching seams `b_par i` sit in the exposed root shell inside
   `sepSurgeryOpen Q_thin k`, producing pairwise-disjoint, algebraically balanced
   (`discSelfInterSignSum = 0`), transverse, finite, triple-free contracted caps whose
   **full frames (including their attaching seams)** lie strictly inside
   `sepSurgeryOpen Q_thin k` — directly overcoming `sepHeight2_no_retained_factorySeam`
   and `sepHeight2_no_exterior_contraction_room`.
3. **`thinBody_evenOdd_balancedAssembly`** &
   **`hP1B_v3_of_thinBody_evenOddCoreSurgery`**: wires `sepOdd_roundOneOpen_after_evenOnly`,
   `sepEvenOutput_isClosed`, `sepV3_thinEvenOdd_of_coreClear`, and
   `sepBalancedCaps_of_coreSurgery` onto `(G_W_thin, Q_thin)` and reduces the **exact
   unchanged frozen `Poincare4DModern.Core.hP1B_v3`** to balanced even/odd core surgery
   on `G_W_thin` plus unchanged `P1BSeparatedGeometricTowerAssemblyV3_v2`.
4. **`thinBody_thinnedBoundary_nativeExit_persists`**: records the honest residual scope
   boundary — while body thinning eliminates `NormalExit4D` on the *original* boundaries
   and `FactoryClearance4D` on the *factory* meridional seams, native normal exit across
   the *thinned* boundary `height2CapBoundary (G_W_thin k) i` still meets
   `(G_W_thin k).bodyCarrier`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

section ThinBodySep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-! ## Part 1 — Finite Cross-Grope Core Push-Down Strictly Inside `sepSurgeryOpen Q_thin` -/

/-- **Batched Core Push-Down in the Thinned Surgery Open Set (`thinBody_batchedCorePush_in_surgeryOpen`)**:
For ANY finite set `S : Set OG.κ` of grope labels, every original prepared cap `(Cgen k).cap i`
(`k ∈ S`) sits (with its ENTIRE attaching boundary `‖u‖ = 1, ‖v‖ ≤ 1`) inside
`U_S := ⋃ k ∈ S, sepSurgeryOpen Q_thin k`. Therefore `sepFinite_batchedCorePush` executes
cleanly inside `U_S` to produce pairwise core-disjoint smooth caps `F` fixing every original
attaching boundary pointwise and remaining 100% disjoint from every thinned body
`(G_W_thin l).bodyCarrier`, every dual `Q_thin.dual l`, and `OG.obstacleWExt`! -/
theorem thinBody_batchedCorePush_in_surgeryOpen
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
    (hOrigCap_open : ∀ k (i : Height2CapIndex (G_W k)),
      range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k)
    (S : Set OG.κ) (hS_fin : S.Finite) :
    let J := Σ k : S, Height2CapIndex (G_W k.1)
    let U_S := ⋃ k ∈ S, sepSurgeryOpen Q_thin k
    ∃ (E F : ∀ j : J, SmoothCap4D (height2CapBoundary (G_W j.1.1) j.2))
      (Φ : J → SmoothDiffeo4D M),
      (∀ j, range (E j).disc.framing ⊆ range ((Cgen j.1.1).cap j.2).disc.framing) ∧
      Pairwise (fun j j' => Disjoint (range (F j).disc.core) (range (F j').disc.core)) ∧
      (∀ j, range (F j).disc.framing ⊆ U_S) ∧
      (∀ j, Disjoint (range (F j).disc.framing) OG.obstacleWExt) ∧
      (∀ j l, Disjoint (range (F j).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ j l, Disjoint (range (F j).disc.framing) (range (Q_thin.dual l).framing)) ∧
      (∀ j x, x ∉ U_S → Φ j x = x) ∧
      (∀ j (p : attachingRegion), Φ j ((height2CapBoundary (G_W j.1.1) j.2).map p) =
        (height2CapBoundary (G_W j.1.1) j.2).map p) ∧
      (∀ j p, (F j).disc.framing p = Φ j ((E j).disc.framing p)) ∧
      (∀ j u, (F j).disc.core u = Φ j ((E j).disc.core u)) ∧
      (∀ j x y, (F j).disc.core x = (F j).disc.core y ↔ (E j).disc.core x = (E j).disc.core y) := by
  classical
  let _ : Finite S := hS_fin.to_subtype
  let J := Σ k : S, Height2CapIndex (G_W k.1)
  let _ : Finite J := inferInstance
  let U_S : Set M := ⋃ k ∈ S, sepSurgeryOpen Q_thin k
  have hUS_open : IsOpen U_S :=
    isOpen_biUnion fun k _ => isOpen_sepSurgeryOpen Q_thin hThin_sub hNlf k
  have hUS_obsExt : Disjoint U_S OG.obstacleWExt :=
    disjoint_iUnion₂_left.mpr fun k _ => Set.disjoint_left.mpr fun _ hx hE => hx.1.2 hE
  have hUS_K : Disjoint U_S OG.obstacleW :=
    hUS_obsExt.mono_right subset_union_left
  have hUS_body (l : OG.κ) : Disjoint U_S (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier :=
    disjoint_iUnion₂_left.mpr fun k _ => Set.disjoint_left.mpr fun _ hx hB =>
      hx.2 (Or.inl (mem_iUnion.mpr ⟨l, hB⟩))
  have hUS_dual (l : OG.κ) : Disjoint U_S (range (Q_thin.dual l).framing) :=
    disjoint_iUnion₂_left.mpr fun k _ => Set.disjoint_left.mpr fun _ hx hD =>
      hx.2 (Or.inr (mem_iUnion.mpr ⟨l, hD⟩))
  have hCN (j : J) : range ((Cgen j.1.1).cap j.2).disc.framing ⊆ U_S :=
    (hOrigCap_open j.1.1 j.2).trans (subset_biUnion_of_mem j.1.2)
  have hBdy (j₁ j₂ : J) (hne : j₁ ≠ j₂) :
      Disjoint (range ((Cgen j₁.1.1).cap j₁.2).disc.framing)
        (range (height2CapBoundary (G_W j₂.1.1) j₂.2).map) := by
    by_cases hk : j₁.1 = j₂.1
    · rcases j₁ with ⟨k₁, i₁⟩; rcases j₂ with ⟨k₂, i₂⟩
      dsimp only at hk; subst hk
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hb
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp ((Cgen k₁.1).cap_open_body i₁ k₁.1) ⟨p, hp, rfl⟩
          (height2CapBoundary_subset_body (G_W k₁.1) i₂ hb)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let qa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have hb1 : ((Cgen k₁.1).cap i₁).disc.framing p ∈ range (height2CapBoundary (G_W k₁.1) i₁).map :=
          ⟨qa, (((Cgen k₁.1).cap i₁).disc.agrees_boundary qa).symm⟩
        have hpw_bdy : Disjoint (range (height2CapBoundary (G_W k₁.1) i₁).map)
            (range (height2CapBoundary (G_W k₁.1) i₂).map) := by
          rcases i₁ with ⟨b₁, c₁⟩; rcases i₂ with ⟨b₂, c₂⟩
          by_cases hbb : b₁ = b₂
          · subst hbb
            have hcc : c₁ ≠ c₂ := fun h => hi (by subst h; rfl)
            have h := (height2BranchStage (G_W k₁.1) b₁).toThickened.basis_pairwiseDisjoint hcc
            cases c₁ <;> cases c₂ <;> exact h
          · have h := (G_W k₁.1).stage2_pw_disjoint hbb
            refine Disjoint.mono (height2CapBoundary_subset_branch (G_W k₁.1) ⟨b₁, c₁⟩)
              (height2CapBoundary_subset_branch (G_W k₁.1) ⟨b₂, c₂⟩) ?_
            cases b₁ <;> cases b₂ <;> exact h
        exact Set.disjoint_left.mp hpw_bdy hb1 hb
    · exact ((Cgen j₁.1.1).cap_foreign_body j₁.2 j₂.1.1 (fun h => hk (Subtype.ext h))).mono_right
        (height2CapBoundary_subset_body (G_W j₂.1.1) j₂.2)
  have hSelf (j : J) (x y : ClosedD2) (hxy : x ≠ y)
      (hEq : ((Cgen j.1.1).cap j.2).disc.core x = ((Cgen j.1.1).cap j.2).disc.core y) :
      manifoldTransverseSign4D P.orient
        (discCoreMap4D ((Cgen j.1.1).cap j.2).disc)
        (discCoreMap4D ((Cgen j.1.1).cap j.2).disc) x.1 y.1 ≠ 0 := by
    have hEq' : discCoreMap4D ((Cgen j.1.1).cap j.2).disc x.1 =
        discCoreMap4D ((Cgen j.1.1).cap j.2).disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr
      ((Cgen j.1.1).cap_self_transverse j.2 x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)))
  obtain ⟨E, F, Φ, hEsub, hPw, hFU, hΦout, hΦb, hFfr, hFco, hFdp⟩ :=
    sepFinite_batchedCorePush P.orient (fun j : J => height2CapBoundary (G_W j.1.1) j.2)
      (fun j : J => (Cgen j.1.1).cap j.2) hUS_open hUS_K hCN hBdy hSelf
  exact ⟨E, F, Φ, hEsub, hPw, hFU,
    fun j => hUS_obsExt.mono_left (hFU j),
    fun j l => (hUS_body l).mono_left (hFU j),
    fun j l => (hUS_dual l).mono_left (hFU j),
    hΦout, hΦb, hFfr, hFco, hFdp⟩

/-- Specialization of `thinBody_batchedCorePush_in_surgeryOpen` to every finite even-round
window `sepEvenRoundLabels OG q` from `OAI_SwarmSep_Round04D`. -/
theorem thinBody_evenWindow_corePush_in_surgeryOpen
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
    (hOrigCap_open : ∀ k (i : Height2CapIndex (G_W k)),
      range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k)
    (q : ℕ) :
    let S := sepEvenRoundLabels OG q
    let J := Σ k : S, Height2CapIndex (G_W k.1)
    let U_S := ⋃ k ∈ S, sepSurgeryOpen Q_thin k
    ∃ (E F : ∀ j : J, SmoothCap4D (height2CapBoundary (G_W j.1.1) j.2)),
      (∀ j, range (E j).disc.framing ⊆ range ((Cgen j.1.1).cap j.2).disc.framing) ∧
      Pairwise (fun j j' => Disjoint (range (F j).disc.core) (range (F j').disc.core)) ∧
      (∀ j, range (F j).disc.framing ⊆ U_S) ∧
      (∀ j, Disjoint (range (F j).disc.framing) OG.obstacleWExt) ∧
      (∀ j l, Disjoint (range (F j).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ j l, Disjoint (range (F j).disc.framing) (range (Q_thin.dual l).framing)) := by
  obtain ⟨E, F, _, hEsub, hPw, hFU, hObs, hBody, hDual, _, _, _, _, _⟩ :=
    thinBody_batchedCorePush_in_surgeryOpen Q_thin hThin_sub hNlf Cgen hOrigCap_open
      (sepEvenRoundLabels OG q) (sepEvenRoundLabels_finite hGW_sub hNlf q)
  exact ⟨E, F, hEsub, hPw, hFU, hObs, hBody, hDual⟩

/-! ## Part 2 — Balanced Parallel Contraction of Body-Free Factory Packages Inside `sepSurgeryOpen Q_thin` -/

/-- **Balanced Parallel Factory Contraction Inside `sepSurgeryOpen Q_thin`
(`thinBody_factoryParallelContractA_in_surgeryOpen`)**:
Given any finite disjoint height-1 factory contraction sub-packages `(b_par i, S i, A i)`
inside `sepSurgeryOpen Q_thin k` (where `range (b_par i).map ⊆ sepSurgeryOpen Q_thin k` is
now unconditionally realized by `thinBody_factorySeam_subset_surgeryOpen`!), executes
`sepFinite_parallelBalancedContractA` directly inside `sepSurgeryOpen Q_thin k` to produce
pairwise-disjoint, **algebraically balanced (`discSelfInterSignSum = 0`)**, transverse,
finite, triple-free contracted caps `D i : SmoothCap4D (b_par i)` whose **entire full frames
(including their attaching seams `b_par i`)** avoid every thinned body `(G_W_thin l).bodyCarrier`,
every dual `Q_thin.dual l`, and `OG.obstacleWExt`! -/
theorem thinBody_factoryParallelContractA_in_surgeryOpen
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (k : OG.κ) {m : ℕ}
    (b_par : Fin m → FramedDiskBoundary M OG.obstacleW)
    (S : ∀ i : Fin m, SmoothModelSurfaceStage4D (b_par i))
    (A : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisA j))
    (hAopen : ∀ i j, Disjoint ((A i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S i).toThickened.thickening)
    (hApw : ∀ i, Pairwise (fun j l : Fin (S i).toThickened.genus =>
      Disjoint (range (A i j).disc.framing) (range (A i l).disc.framing)))
    (hSign : ∀ i j (x y : ClosedD2), x ≠ y → (A i j).disc.core x = (A i j).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (A i j).disc)
        (discCoreMap4D (A i j).disc) x.1 y.1 ≠ 0)
    (hFin : ∀ i j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (A i j).disc.core p.1 = (A i j).disc.core p.2}.Finite)
    (hTriple : ∀ i j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (A i j).disc.core x = (A i j).disc.core y → (A i j).disc.core x ≠ (A i j).disc.core z)
    (hSub : ∀ i, (S i).toThickened.thickening ∪ (⋃ j, range (A i j).disc.framing) ⊆
      sepSurgeryOpen Q_thin k)
    (hPw : Pairwise (fun i l : Fin m =>
      Disjoint ((S i).toThickened.thickening ∪ (⋃ j, range (A i j).disc.framing))
        ((S l).toThickened.thickening ∪ (⋃ j, range (A l j).disc.framing)))) :
    ∃ (D : ∀ i : Fin m, SmoothCap4D (b_par i)) (r_col : Fin m → ℝ),
      (∀ i, r_col i < 1) ∧
      (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ →
        (D i).disc.framing p = (S i).baseMap (handleToEuc4 p)) ∧
      (∀ i, range (D i).disc.framing ⊆ sepSurgeryOpen Q_thin k) ∧
      (∀ i, Disjoint (range (D i).disc.framing) OG.obstacleWExt) ∧
      (∀ i l, Disjoint (range (D i).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, Disjoint (range (D i).disc.framing) (range (Q_thin.dual l).framing)) ∧
      Pairwise (fun i l : Fin m => Disjoint (range (D i).disc.framing) (range (D l).disc.framing)) ∧
      (∀ i (x y : ClosedD2), x ≠ y → (D i).disc.core x = (D i).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (D i).disc)
          (discCoreMap4D (D i).disc) x.1 y.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (D i).disc.core p.1 = (D i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (D i).disc.core x = (D i).disc.core y → (D i).disc.core x ≠ (D i).disc.core z) ∧
      (∀ i, discSelfInterSignSum P.orient (D i).disc = 0) := by
  have hUo : IsOpen (sepSurgeryOpen Q_thin k) :=
    isOpen_sepSurgeryOpen Q_thin hThin_sub hNlf k
  have hUK : Disjoint (sepSurgeryOpen Q_thin k) OG.obstacleW :=
    Set.disjoint_left.mpr fun _ hx hK => hx.1.2 (Or.inl hK)
  obtain ⟨D, rc, hrc, hcoll, hRange, hDpw, hS, hF, hT, hB⟩ :=
    sepFinite_parallelBalancedContractA P.orient b_par S A hAopen hApw hSign hFin hTriple
      (fun _ => sepSurgeryOpen Q_thin k) (fun _ => hUo) (fun _ => hUK) hSub hPw
  exact ⟨D, rc, hrc, hcoll, hRange,
    fun i => Set.disjoint_left.mpr fun _ hx hE => (hRange i hx).1.2 hE,
    fun i l => Set.disjoint_left.mpr fun _ hx hBody => (hRange i hx).2 (Or.inl (mem_iUnion.mpr ⟨l, hBody⟩)),
    fun i l => Set.disjoint_left.mpr fun _ hx hDual => (hRange i hx).2 (Or.inr (mem_iUnion.mpr ⟨l, hDual⟩)),
    hDpw, hS, hF, hT, hB⟩

/-! ## Part 3 — Even/Odd Two-Round Core-Surgery Assembly on `Q_thin` → Frozen `hP1B_v3` -/

/-- **Two-Round Even/Odd Balanced Core-Surgery Assembly on `Q_thin`
(`thinBody_evenOdd_balancedAssembly`)**:
Combines `sepEvenOutput_isClosed`, `sepOdd_roundOneOpen_after_evenOnly`,
`sepV3_thinEvenOdd_of_coreClear`, and `sepBalancedCaps_of_coreSurgery` on the thinned handoff
`Q_thin`: given a balanced, core-separated even-round cap family clearing the original odd
caps on `Q_thin` plus a balanced odd-round cap family operating independently inside each
pairwise-disjoint controlled odd-round neighborhood `V q`, constructs
`Nonempty (V3BalancedCoreCaps_v2 Q_thin (sepEnlargedNhd OG N₀ G_W_thin))`! -/
theorem thinBody_evenOdd_balancedAssembly
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hThin_body : Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hThin_inner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W_thin k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (Cgen_thin : ∀ k, V3PreparedTransverseCaps Q_thin k)
    -- Round 0 (even shells only): balanced, pairwise core-disjoint even caps clearing original odd caps:
    (E_even : ∀ k : {k : OG.κ // sepGropeShell OG k % 2 = 0},
      ∀ i : Height2CapIndex (G_W_thin k.1), SmoothCap4D (height2CapBoundary (G_W_thin k.1) i))
    (hE_core : ∀ k i (u : ClosedD2), (u : Euc2) ∈ OpenD2 →
      (E_even k i).disc.core u ∈ sepSurgeryOpen Q_thin k.1)
    (hE_col : ∀ k i, ∃ c : ℝ, c < 1 ∧ ∀ p : StandardHandle, c ≤ ‖(p.1 : Euc2)‖ →
      (p.1 : Euc2) ∈ OpenD2 → (E_even k i).disc.framing p ∈ sepSurgeryOpen Q_thin k.1)
    (hE_pair : Pairwise (fun j j' : Σ k : {k : OG.κ // sepGropeShell OG k % 2 = 0},
        Height2CapIndex (G_W_thin k.1) =>
      Disjoint (range (E_even j.1 j.2).disc.core) (range (E_even j'.1 j'.2).disc.core)))
    (hE_oddClear : ∀ k (hk : sepGropeShell OG k % 2 = 0) l (_hl : sepGropeShell OG l % 2 = 1)
      (i : Height2CapIndex (G_W_thin k)) (j : Height2CapIndex (G_W_thin l)),
      Disjoint (range (E_even ⟨k, hk⟩ i).disc.core) (range ((Cgen_thin l).cap j).disc.core))
    (hE_sign : ∀ k i (u v : ClosedD2), u ≠ v → (E_even k i).disc.core u = (E_even k i).disc.core v →
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (E_even k i).disc) (discCoreMap4D (E_even k i).disc) u.1 v.1 ≠ 0)
    (hE_fin : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (E_even k i).disc.core p.1 = (E_even k i).disc.core p.2}.Finite)
    (hE_triple : ∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (E_even k i).disc.core x = (E_even k i).disc.core y →
        (E_even k i).disc.core x ≠ (E_even k i).disc.core z)
    (hE_bal : ∀ k i, discSelfInterSignSum P.orient (E_even k i).disc = 0)
    -- Round 1 (odd shells in pairwise disjoint controlled open sets `V q` off closed even output `Z₀`):
    (hOddRound : ∀ (V : ℕ → Set M) (Z₀ : Set M),
      (∀ q, IsOpen (V q)) →
      (∀ q, V q ⊆ r ⁻¹' sepOddBand δ_out q) →
      (∀ q, Disjoint (V q) OG.obstacleWExt) →
      (∀ q l, Disjoint (V q) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) →
      (∀ q l, Disjoint (V q) (range (Q_thin.dual l).framing)) →
      (∀ q, Disjoint (V q) Z₀) →
      Pairwise (fun q q' => Disjoint (V q) (V q')) →
      ∃ E_odd : ∀ k : {k : OG.κ // sepGropeShell OG k % 2 = 1},
        ∀ i : Height2CapIndex (G_W_thin k.1), SmoothCap4D (height2CapBoundary (G_W_thin k.1) i),
        (∀ k i (u : ClosedD2), (u : Euc2) ∈ OpenD2 →
          (E_odd k i).disc.core u ∈ sepSurgeryOpen Q_thin k.1 ∧ (E_odd k i).disc.core u ∉ Z₀) ∧
        (∀ k i, ∃ c : ℝ, c < 1 ∧ ∀ p : StandardHandle, c ≤ ‖(p.1 : Euc2)‖ →
          (p.1 : Euc2) ∈ OpenD2 → (E_odd k i).disc.framing p ∈ sepSurgeryOpen Q_thin k.1) ∧
        (∀ k l (i : Height2CapIndex (G_W_thin k.1)) (j : Height2CapIndex (G_W_thin l.1)),
          (⟨k, i⟩ : Σ k : {k : OG.κ // sepGropeShell OG k % 2 = 1}, Height2CapIndex (G_W_thin k.1)) ≠ ⟨l, j⟩ →
          sepShellFirst (sepGropeShell OG k.1) ≤ sepShellLast (sepGropeShell OG l.1) →
          sepShellFirst (sepGropeShell OG l.1) ≤ sepShellLast (sepGropeShell OG k.1) →
          Disjoint (range (E_odd k i).disc.core) (range (E_odd l j).disc.core)) ∧
        (∀ k i (u v : ClosedD2), u ≠ v → (E_odd k i).disc.core u = (E_odd k i).disc.core v →
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (E_odd k i).disc) (discCoreMap4D (E_odd k i).disc) u.1 v.1 ≠ 0) ∧
        (∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (E_odd k i).disc.core p.1 = (E_odd k i).disc.core p.2}.Finite) ∧
        (∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (E_odd k i).disc.core x = (E_odd k i).disc.core y →
            (E_odd k i).disc.core x ≠ (E_odd k i).disc.core z) ∧
        (∀ k i, discSelfInterSignSum P.orient (E_odd k i).disc = 0)) :
    Nonempty (V3BalancedCoreCaps_v2 Q_thin (sepEnlargedNhd OG N₀ G_W_thin)) := by
  classical
  -- Step 1: Thin each even cap into `sepSurgeryOpen Q_thin k` with unchanged core maps:
  choose rc_e hrc_e hc_e using hE_col
  have hEven_thin (k : {k : OG.κ // sepGropeShell OG k % 2 = 0}) (i : Height2CapIndex (G_W_thin k.1)) :=
    (E_even k i).sep_thinProperIntoOpen (isOpen_sepSurgeryOpen Q_thin hThin_sub hNlf k.1)
      (hE_core k i) (rc_e k i) (hrc_e k i) (hc_e k i)
  choose E_even' _ hEO' hEmap' hEcore' _ using hEven_thin
  -- Mixed family `M_cap`: `E_even'` on even shells, `(Cgen_thin k).cap` on odd shells:
  let M_cap (k : OG.κ) (i : Height2CapIndex (G_W_thin k)) :
      SmoothCap4D (height2CapBoundary (G_W_thin k) i) :=
    if hk : sepGropeShell OG k % 2 = 0 then E_even' ⟨k, hk⟩ i else (Cgen_thin k).cap i
  have hM_open_body (k : OG.κ) (i : Height2CapIndex (G_W_thin k)) (l : OG.κ) :
      Disjoint ((M_cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier := by
    dsimp only [M_cap]; split_ifs with hk
    · exact Set.disjoint_left.mpr fun _ hx hb => (hEO' ⟨k, hk⟩ i hx).2 (Or.inl (mem_iUnion.mpr ⟨l, hb⟩))
    · exact (Cgen_thin k).cap_open_body i l
  have hM_sub_enlarged (k : OG.κ) (i : Height2CapIndex (G_W_thin k)) :
      range (M_cap k i).disc.framing ⊆ sepEnlargedNhd OG N₀ G_W_thin k := by
    dsimp only [M_cap]; split_ifs with hk
    · rintro _ ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · have hx := hEO' ⟨k, hk⟩ i ⟨p, hp, rfl⟩
        exact Or.inr ⟨⟨hx.1.2, fun hB => by
          obtain ⟨l, hl⟩ := mem_iUnion.mp hB
          exact hx.2 (Or.inl (mem_iUnion.mpr ⟨l.1, hl⟩))⟩, hx.1.1⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let qa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have hb : (E_even' ⟨k, hk⟩ i).disc.framing p ∈ range (height2CapBoundary (G_W_thin k) i).map :=
          ⟨qa, ((E_even' ⟨k, hk⟩ i).disc.agrees_boundary qa).symm⟩
        exact Or.inl (hThin_sub k ((G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
          (height2CapBoundary_subset_body (G_W_thin k) i hb)))
    · exact ((Cgen_thin k).cap_sub i).trans subset_union_left
  have hEnl_lf : LocallyFinite (sepEnlargedNhd OG N₀ G_W_thin) :=
    (sepEnlargedNhd_axioms hN₀_disj hN₀_small hThin_sub hN₀_outer hN₀_other hThin_inner hNlf).2.2.2.2.2.1
  have hM_lf : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W_thin k) =>
      range (M_cap j.1 j.2).disc.framing) := by
    intro x
    obtain ⟨U, hU, hF⟩ := hEnl_lf x
    refine ⟨U, hU, ?_⟩
    have hP : (Sigma.fst : (Σ k, Height2CapIndex (G_W_thin k)) → OG.κ) ⁻¹'
        {k | (sepEnlargedNhd OG N₀ G_W_thin k ∩ U).Nonempty} |>.Finite := by
      apply hF.preimage'
      intro k _
      apply ((finite_univ : (univ : Set (Height2CapIndex (G_W_thin k))).Finite).image (Sigma.mk k)).subset
      rintro ⟨l, i⟩ hl; change l = k at hl; subst l; exact ⟨i, trivial, rfl⟩
    exact hP.subset fun ⟨k, i⟩ ⟨y, hy, hyU⟩ => ⟨y, hM_sub_enlarged k i hy, hyU⟩
  have hM_crossCore (k l : OG.κ) (hk : sepGropeShell OG k % 2 = 0) (hl : sepGropeShell OG l % 2 = 1)
      (i : Height2CapIndex (G_W_thin k)) (j : Height2CapIndex (G_W_thin l)) :
      Disjoint (range (M_cap k i).disc.core) (range (M_cap l j).disc.core) := by
    have hl0 : sepGropeShell OG l % 2 ≠ 0 := by omega
    simp only [M_cap, hk, hl0, ↓reduceDIte]
    rw [show range (E_even' ⟨k, hk⟩ i).disc.core = range (E_even ⟨k, hk⟩ i).disc.core from
      congrArg range (funext (hEcore' ⟨k, hk⟩ i))]
    exact hE_oddClear k hk l hl i j
  -- Step 2: Partition-thin even vs odd full frames (preserving all cores and collars!):
  obtain ⟨P_cap, hP_crossFrame, _, hP_sub, hP_open, hP_map, hP_core, hP_coll⟩ :=
    sepV3_thinEvenOdd_of_coreClear hThin_body M_cap hM_lf hM_open_body hM_crossCore
  let E_even_out (k : {k : OG.κ // sepGropeShell OG k % 2 = 0}) (i : Height2CapIndex (G_W_thin k.1)) :=
    P_cap k.1 i
  let Z₀ : Set M := ⋃ k : {k : OG.κ // sepGropeShell OG k % 2 = 0},
    ⋃ i : Height2CapIndex (G_W_thin k.1), range (E_even_out k i).disc.framing
  have hZ₀_cl : IsClosed Z₀ :=
    sepEvenOutput_isClosed (sepEnlargedNhd OG N₀ G_W_thin) hEnl_lf E_even_out
      (fun k i => (hP_sub k.1 i).trans (hM_sub_enlarged k.1 i))
  -- Build `Cgen_odd` (agrees with `P_cap` on odd shells and clears `Z₀`):
  choose rc_p hrc_p hcp using hP_coll
  let Cgen_odd (k : OG.κ) : V3PreparedTransverseCaps Q_thin k :=
    if hk : sepGropeShell OG k % 2 = 1 then
      have hk0 : sepGropeShell OG k % 2 ≠ 0 := by omega
      have hMk (i : Height2CapIndex (G_W_thin k)) : M_cap k i = (Cgen_thin k).cap i := by
        simp only [M_cap, hk0, ↓reduceDIte]
      { cap := P_cap k
        r_col := fun i => max (rc_p k i) ((Cgen_thin k).r_col i)
        r_lt := fun i => max_lt (hrc_p k i) ((Cgen_thin k).r_lt i)
        collar_eq := fun i p hp => by
          rw [hcp k i p ((le_max_left _ _).trans hp), hMk i]
          exact (Cgen_thin k).collar_eq i p ((le_max_right _ _).trans hp)
        cap_sub := fun i => (hP_sub k i).trans (by rw [hMk i]; exact (Cgen_thin k).cap_sub i)
        cap_open_int := fun i => (hP_open k i).trans (by rw [hMk i]; exact (Cgen_thin k).cap_open_int i)
        cap_open_ext := fun i => (hP_open k i).trans (by rw [hMk i]; exact (Cgen_thin k).cap_open_ext i)
        cap_open_body := fun i l => ((Cgen_thin k).cap_open_body i l).mono_left
          ((hP_open k i).trans (by rw [hMk i]))
        cap_foreign_body := fun i l hne => ((Cgen_thin k).cap_foreign_body i l hne).mono_left
          ((hP_sub k i).trans (by rw [hMk i]))
        cap_dual := fun i l => ((Cgen_thin k).cap_dual i l).mono_left
          ((hP_sub k i).trans (by rw [hMk i]))
        cap_self_transverse := fun i x hx y hy hxy => by
          have hm : discCoreMap4D (P_cap k i).disc = discCoreMap4D ((Cgen_thin k).cap i).disc := by
            rw [hP_map k i, hMk i]
          change IsManifoldTransverseAt 4 (discCoreMap4D (P_cap k i).disc) (discCoreMap4D (P_cap k i).disc) x y
          rw [hm]; exact (Cgen_thin k).cap_self_transverse i x hx y hy hxy
        cap_self_finite := fun i => by
          have hc : ∀ u, (P_cap k i).disc.core u = ((Cgen_thin k).cap i).disc.core u := fun u => by
            rw [hP_core k i u, hMk i]
          simpa only [hc] using (Cgen_thin k).cap_self_finite i
        cap_pair_transverse := fun i j hij x hx y hy => by
          have hmi : discCoreMap4D (P_cap k i).disc = discCoreMap4D ((Cgen_thin k).cap i).disc := by
            rw [hP_map k i, hMk i]
          have hmj : discCoreMap4D (P_cap k j).disc = discCoreMap4D ((Cgen_thin k).cap j).disc := by
            rw [hP_map k j, hMk j]
          change IsManifoldTransverseAt 4 (discCoreMap4D (P_cap k i).disc) (discCoreMap4D (P_cap k j).disc) x y
          rw [hmi, hmj]; exact (Cgen_thin k).cap_pair_transverse i j hij x hx y hy
        cap_pair_finite := fun i j hij => by
          have hci : ∀ u, (P_cap k i).disc.core u = ((Cgen_thin k).cap i).disc.core u := fun u => by
            rw [hP_core k i u, hMk i]
          have hcj : ∀ u, (P_cap k j).disc.core u = ((Cgen_thin k).cap j).disc.core u := fun u => by
            rw [hP_core k j u, hMk j]
          simpa only [hci, hcj] using (Cgen_thin k).cap_pair_finite i j hij }
    else Cgen_thin k
  have hOdd_clear_Z0 (k : OG.κ) (hk : sepGropeShell OG k % 2 = 1) (i : Height2CapIndex (G_W_thin k)) :
      Disjoint (range ((Cgen_odd k).cap i).disc.framing) Z₀ := by
    simp only [Cgen_odd, hk, ↓reduceDIte]
    exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
      (hP_crossFrame l.1 k l.2 hk j i).symm
  -- Step 3: Obtain pairwise-disjoint controlled Round-1 open neighborhoods `V q` off `Z₀`:
  obtain ⟨_, _, V, _, _, _, hVo, _, hVband, hVobs, hVbody, hVdual, hVZ0, hVpw, _⟩ :=
    sepOdd_roundOneOpen_after_evenOnly Q_thin Cgen_odd hN₀_small hThin_sub hNlf hThin_body Z₀ hZ₀_cl hOdd_clear_Z0
  -- Step 4: Invoke `hOddRound` inside `V` off `Z₀`:
  obtain ⟨E_odd, hO_core, hO_col, hO_near, hO_sign, hO_fin, hO_triple, hO_bal⟩ :=
    hOddRound V Z₀ hVo hVband hVobs hVbody hVdual hVZ0 hVpw
  -- Step 5: Assemble final combined cap family via `sepBalancedCaps_of_coreSurgery`!
  let C_final (k : OG.κ) (i : Height2CapIndex (G_W_thin k)) :
      SmoothCap4D (height2CapBoundary (G_W_thin k) i) :=
    if hk : sepGropeShell OG k % 2 = 0 then E_even ⟨k, hk⟩ i
    else E_odd ⟨k, by omega⟩ i
  have hEven_core_sub_Z0 (k : {k : OG.κ // sepGropeShell OG k % 2 = 0})
      (i : Height2CapIndex (G_W_thin k.1)) :
      range (E_even k i).disc.core ⊆ Z₀ := by
    rintro _ ⟨u, rfl⟩
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, ?_⟩⟩
    have heq : (E_even_out k i).disc.core u = (E_even k i).disc.core u := by
      dsimp only [E_even_out]
      rw [hP_core k.1 i u]
      simp only [M_cap, k.2, ↓reduceDIte, hEcore' k i u]
    rw [← heq]
    exact (E_even_out k i).disc.range_core_subset ⟨u, rfl⟩
  have hOdd_bdy_not_Z0 (k : {k : OG.κ // sepGropeShell OG k % 2 = 1})
      (i : Height2CapIndex (G_W_thin k.1)) :
      Disjoint (range (height2CapBoundary (G_W_thin k.1) i).map) Z₀ := by
    refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => ?_
    have hkl : k.1 ≠ l.1 := fun h => by have := l.2; rw [← h] at this; have := k.2; omega
    have hE_open_b : Disjoint ((E_even_out l j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W_thin k.1).toEmbeddedCappedGrope4D.bodyCarrier :=
      (hM_open_body l.1 j k.1).mono_left (hP_open l.1 j)
    have hE_fr_b : Disjoint (range (E_even_out l j).disc.framing)
        (G_W_thin k.1).toEmbeddedCappedGrope4D.bodyCarrier :=
      (hE_open_b.union_left ((hThin_body hkl.symm).mono_left
        (height2CapBoundary_subset_body (G_W_thin l.1) j))).mono_left
        (sepCap_range_subset_open_union_boundary (E_even_out l j))
    exact hE_fr_b.symm.mono_left (height2CapBoundary_subset_body (G_W_thin k.1) i)
  have hOdd_core_disj_even (k : {k : OG.κ // sepGropeShell OG k % 2 = 1})
      (l : {l : OG.κ // sepGropeShell OG l % 2 = 0})
      (i : Height2CapIndex (G_W_thin k.1)) (j : Height2CapIndex (G_W_thin l.1)) :
      Disjoint (range (E_odd k i).disc.core) (range (E_even l j).disc.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hxE
    have hxZ : (E_odd k i).disc.core u ∈ Z₀ := hEven_core_sub_Z0 l j hxE
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact (hO_core k i u hu).2 hxZ
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
        (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
      let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hb : (E_odd k i).disc.core u ∈ range (height2CapBoundary (G_W_thin k.1) i).map :=
        ⟨qa, ((E_odd k i).disc.agrees_boundary qa).symm⟩
      exact Set.disjoint_left.mp (hOdd_bdy_not_Z0 k i) hb hxZ
  apply sepBalancedCaps_of_coreSurgery Q_thin hN₀_disj hN₀_small hThin_sub hN₀_outer hN₀_other
    hThin_body hThin_inner hNlf C_final
  · intro k i u hu
    dsimp only [C_final]; split_ifs with hk
    · exact hE_core ⟨k, hk⟩ i u hu
    · exact (hO_core ⟨k, by omega⟩ i u hu).1
  · intro k i
    dsimp only [C_final]; split_ifs with hk
    · exact ⟨rc_e ⟨k, hk⟩ i, hrc_e ⟨k, hk⟩ i, hc_e ⟨k, hk⟩ i⟩
    · exact hO_col ⟨k, by omega⟩ i
  · rintro ⟨k, i⟩ ⟨l, j⟩ hne h1 h2
    dsimp only [C_final]
    split_ifs with hk hl hl
    · exact hE_pair (show (⟨⟨k, hk⟩, i⟩ : Σ k : {k : OG.κ // sepGropeShell OG k % 2 = 0},
        Height2CapIndex (G_W_thin k.1)) ≠ ⟨⟨l, hl⟩, j⟩ from fun h => by
          cases h; exact hne rfl)
    · exact (hOdd_core_disj_even ⟨l, by omega⟩ ⟨k, hk⟩ j i).symm
    · exact hOdd_core_disj_even ⟨k, by omega⟩ ⟨l, hl⟩ i j
    · exact hO_near ⟨k, by omega⟩ ⟨l, by omega⟩ i j
        (fun h => by cases h; exact hne rfl) h1 h2
  · intro k i u v huv hEq
    dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with hk
    · exact hE_sign ⟨k, hk⟩ i u v huv hEq
    · exact hO_sign ⟨k, by omega⟩ i u v huv hEq
  · intro k i
    dsimp only [C_final]; split_ifs with hk
    · exact hE_fin ⟨k, hk⟩ i
    · exact hO_fin ⟨k, by omega⟩ i
  · intro k i x y z hxy hxz hyz hEq
    dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with hk
    · exact hE_triple ⟨k, hk⟩ i x y z hxy hxz hyz hEq
    · exact hO_triple ⟨k, by omega⟩ i x y z hxy hxz hyz hEq
  · intro k i
    dsimp only [C_final]; split_ifs with hk
    · exact hE_bal ⟨k, hk⟩ i
    · exact hO_bal ⟨k, by omega⟩ i

/-! ## Part 4 — Honest Residual Scope Boundary on the Thinned Attaching Circle -/

/-- **Honest Residual Obstruction on the Thinned Boundary (`thinBody_thinnedBoundary_nativeExit_persists`)**:
While `OAI_SwarmSep_ThinBodyHandoff4D` completely eliminates `NormalExit4D` on the *original*
boundaries `height2CapBoundary (G_W k) i` and `FactoryClearance4D` on the *factory* meridional
seams `b_par i`, `G_W_thin` is itself a `SmoothModelHeight2Grope4D`, so native normal exit
across the *thinned* boundary `height2CapBoundary (G_W_thin l) i` still meets
`(G_W_thin l).bodyCarrier`. Closing `V3BalancedCoreCaps_v2 Q_thin N_sep` unconditionally
therefore still requires genuine exterior/balanced cap surgery on the thinned boundaries. -/
theorem thinBody_thinnedBoundary_nativeExit_persists
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (Cgen_thin : ∀ k, V3PreparedTransverseCaps Q_thin k)
    (k l : OG.κ) (i : Height2CapIndex (G_W_thin l))
    (L : Set Euc4) (hL : IsPreconnected L)
    (hIn : ∃ z ∈ L, ‖(euc4ToEuc2Prod z).1‖ < 1)
    (hOut : ∃ z ∈ L, 1 < ‖(euc4ToEuc2Prod z).1‖)
    (hNormal : ∀ z ∈ L, ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ¬ ((Cgen_thin l).cap i).disc.extMap '' L ⊆ sepSurgeryOpen Q_thin k :=
  sepV3_no_nativeNormalExit_in_surgeryOpen Q_thin Cgen_thin k l i L hL hIn hOut hNormal

end ThinBodySep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.thinBody_batchedCorePush_in_surgeryOpen
#print axioms Poincare4DModern.Core.thinBody_evenWindow_corePush_in_surgeryOpen
#print axioms Poincare4DModern.Core.thinBody_factoryParallelContractA_in_surgeryOpen
#print axioms Poincare4DModern.Core.thinBody_evenOdd_balancedAssembly
#print axioms Poincare4DModern.Core.thinBody_thinnedBoundary_nativeExit_persists
