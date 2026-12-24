import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIPreparedGeometricTowerAssemblyV3_4D
import Submission.P4D.Poincare4DModern.Core.OAIV3BalancedCapSeparation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Repaired Pillar B V3 internal split (`V3BalancedCoreCaps_v2`,
`P1BHeight2CoreCapSeparationV3_v2`, `P1BSeparatedGeometricTowerAssemblyV3_v2`)
targeting the **unchanged frozen `Poincare4DModern.Core.hP1B_v3`**.

The original `V3BalancedCoreCaps` (`Core/OAIV3BalancedCapSeparation4D.lean`)
confined each separated cap family to the un-enlarged original neighborhood
`N₀ k` while requiring cross-index `k ≠ k'` core disjointness (`coreBoundary_pair`).
That statement is unconditionally false (`Core/OAI_SwarmSep_Refutation4D.lean`)
by a 4D Brouwer linking obstruction on two crossing height-2 gropes.

This repaired split allows the separated balanced caps to live in an existentially
produced, locally finite, `δ_out`-controlled neighborhood family `N_sep : OG.κ → Set M`
enlarging `N₀` (respecting `gropeHeightRaisingRadius δ_out ≪ δ_out ≪ η₀ ≪ ε_int`
and preserving all obstacle/collar clearances, body/dual clearances, pairwise core
disjointness, triple-freeness, and algebraic balance `discSelfInterSignSum = 0`). -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open scoped Manifold ContDiff
open OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section BalancedCapsV2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Repaired first-layer balanced separated core-cap package. Identical to
`V3BalancedCoreCaps Q` except that each grope's separated caps live in an
enlarged, locally finite, `δ_out`-controlled neighborhood `N_sep k ⊇ N₀ k`
preserving every obstacle and collar exclusion. -/
structure V3BalancedCoreCaps_v2 (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (N_sep : OG.κ → Set M) where
  N_sep_sup : ∀ k, N₀ k ⊆ N_sep k
  N_sep_disj : ∀ k, Disjoint (N_sep k) OG.obstacleW
  N_sep_outer : ∀ k l, Disjoint (N_sep k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf)
  N_sep_other : ∀ k l, k ≠ l → Disjoint (N_sep k) (range (OG.outerCollar l).collarMap)
  N_sep_small : ∀ k, HasControlDiameter r δ_out (N_sep k)
  N_sep_lf : LocallyFinite N_sep
  cap : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i)
  cap_sub : ∀ k i, range (cap k i).disc.framing ⊆ N_sep k
  cap_open_int : ∀ k i,
    (cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N_sep k)
  cap_open_ext : ∀ k i,
    (cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ
  cap_open_body : ∀ k i l, Disjoint
    ((cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_foreign_body : ∀ k i l, k ≠ l →
    Disjoint (range (cap k i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_dual : ∀ k i l, Disjoint (range (cap k i).disc.framing) (range (Q.dual l).framing)
  coreBoundary_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
    Disjoint (range (cap j.1 j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map)
      (range (cap j'.1 j'.2).disc.core ∪ range (height2CapBoundary (G_W j'.1) j'.2).map))
  cap_sign : ∀ k i (u v : ClosedD2), u ≠ v → (cap k i).disc.core u = (cap k i).disc.core v →
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (cap k i).disc) (discCoreMap4D (cap k i).disc) u.1 v.1 ≠ 0
  cap_finite : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
    (cap k i).disc.core p.1 = (cap k i).disc.core p.2}.Finite
  cap_no_triple : ∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (cap k i).disc.core x = (cap k i).disc.core y → (cap k i).disc.core x ≠ (cap k i).disc.core z
  cap_balance : ∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0

/-- Every enlarged neighborhood `N_sep k` automatically satisfies `N_sep k ⊆ N₀ k ∪ OG.obstacleWExtᶜ`
whenever `(G_W k).carrier ⊆ N₀ k`. -/
theorem V3BalancedCoreCaps_v2.N_sep_subset_N₀_union_ext
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {N_sep : OG.κ → Set M}
    (B : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) (k : OG.κ) :
    N_sep k ⊆ N₀ k ∪ OG.obstacleWExtᶜ := by
  intro x hx
  by_cases hExt : x ∈ OG.obstacleWExt
  · left
    rcases hExt with hObs | hCol
    · exact absurd hObs (Set.disjoint_left.mp (B.N_sep_disj k) hx)
    · rcases mem_iUnion.mp hCol with ⟨l, p, hp, rfl⟩
      by_cases hkl : k = l
      · subst hkl
        have hge : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := hp
        have heq : ‖(p.1.1 : Euc2)‖ = 1 / 2 := by
          by_contra hne
          exact Set.disjoint_left.mp (B.N_sep_outer k k) hx
            ⟨p, lt_of_le_of_ne hge (Ne.symm hne), rfl⟩
        have h2 : ‖(2 : ℝ) • (p.1.1 : Euc2)‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), heq]
          norm_num
        let q : attachingRegion :=
          ⟨(⟨(2 : ℝ) • (p.1.1 : Euc2), mem_closedBall_zero_iff.mpr h2.le⟩, p.1.2),
            mem_sphere_zero_iff_norm.mpr h2⟩
        have hpq : (⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩, q.1.2), by
            change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc2)‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩ : outerCollarAnnulus) = p := by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            change (1 / 2 : ℝ) • ((2 : ℝ) • (p.1.1 : Euc2)) = (p.1.1 : Euc2)
            rw [smul_smul]; norm_num
          · rfl
        have hbdy : (OG.outerCollar k).collarMap p = (OG.b_W k).map q := by
          rw [← hpq]; exact (OG.outerCollar k).seam_eq q
        rw [hbdy]
        exact hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
          (Or.inl (Or.inl ((G_W k).stage1.toThickened.bdry_subset ⟨q, rfl⟩))))
      · exact absurd ⟨p, rfl⟩ (Set.disjoint_left.mp (B.N_sep_other k l hkl) hx)
  · exact Or.inr hExt

/-- Geometric normal thinning on `V3BalancedCoreCaps_v2`: upgrades disjoint core+boundary sets
to pairwise disjoint locally finite full cap frames inside `N_sep`, preserving every core map,
attaching region, body/dual clearance, and algebraic balance. -/
theorem V3BalancedCoreCaps_v2.exists_separatedFrames
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {N_sep : OG.κ → Set M}
    (B : V3BalancedCoreCaps_v2 Q N_sep) :
    ∃ E : V3BalancedCoreCaps_v2 Q N_sep,
      Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)) ∧
      LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (E.cap j.1 j.2).disc.framing) ∧
      (∀ k i, discCoreMap4D (E.cap k i).disc = discCoreMap4D (B.cap k i).disc) := by
  classical
  let J := Σ k, Height2CapIndex (G_W k)
  let b (j : J) := height2CapBoundary (G_W j.1) j.2
  let C (j : J) : SmoothCap4D (b j) := B.cap j.1 j.2
  have hC : LocallyFinite (fun j : J => range (C j).disc.framing) := by
    intro x
    obtain ⟨V, hV, hF⟩ := B.N_sep_lf x
    refine ⟨V, hV, ?_⟩
    have hP : (Sigma.fst : J → OG.κ) ⁻¹' {k | (N_sep k ∩ V).Nonempty} |>.Finite := by
      apply hF.preimage'
      intro k _
      apply ((finite_univ : (univ : Set (Height2CapIndex (G_W k))).Finite).image
        (Sigma.mk k)).subset
      rintro ⟨l, i⟩ hl
      change l = k at hl
      subst l
      exact ⟨i, trivial, rfl⟩
    apply hP.subset
    rintro ⟨k, i⟩ ⟨y, hy, hV'⟩
    exact ⟨y, B.cap_sub k i hy, hV'⟩
  obtain ⟨D, hPw, hDlf, hDsub, hDopen, hDmap, hDcore⟩ :=
    exists_separated_caps_of_coreBoundary_disjoint b C hC B.coreBoundary_pair
  let E : V3BalancedCoreCaps_v2 Q N_sep :=
    { N_sep_sup := B.N_sep_sup
      N_sep_disj := B.N_sep_disj
      N_sep_outer := B.N_sep_outer
      N_sep_other := B.N_sep_other
      N_sep_small := B.N_sep_small
      N_sep_lf := B.N_sep_lf
      cap := fun k i => D ⟨k, i⟩
      cap_sub := fun k i => (hDsub ⟨k, i⟩).trans (B.cap_sub k i)
      cap_open_int := fun k i => (hDopen ⟨k, i⟩).trans (B.cap_open_int k i)
      cap_open_ext := fun k i => (hDopen ⟨k, i⟩).trans (B.cap_open_ext k i)
      cap_open_body := fun k i l => (B.cap_open_body k i l).mono_left (hDopen ⟨k, i⟩)
      cap_foreign_body := fun k i l h => (B.cap_foreign_body k i l h).mono_left (hDsub ⟨k, i⟩)
      cap_dual := fun k i l => (B.cap_dual k i l).mono_left (hDsub ⟨k, i⟩)
      coreBoundary_pair := by
        intro j j' hj
        change Disjoint (range (D j).disc.core ∪ range (b j).map)
          (range (D j').disc.core ∪ range (b j').map)
        rw [show (⇑(D j).disc.core) = (⇑(C j).disc.core) from funext (hDcore j),
          show (⇑(D j').disc.core) = (⇑(C j').disc.core) from funext (hDcore j')]
        exact B.coreBoundary_pair hj
      cap_sign := by
        intro k i u v huv heq
        change manifoldTransverseSign4D P.orient (discCoreMap4D (D ⟨k, i⟩).disc)
          (discCoreMap4D (D ⟨k, i⟩).disc) u.1 v.1 ≠ 0
        rw [hDmap ⟨k, i⟩]
        rw [hDcore ⟨k, i⟩ u, hDcore ⟨k, i⟩ v] at heq
        exact B.cap_sign k i u v huv heq
      cap_finite := by
        intro k i
        change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (D ⟨k, i⟩).disc.core p.1 = (D ⟨k, i⟩).disc.core p.2}.Finite
        simp only [hDcore]
        exact B.cap_finite k i
      cap_no_triple := by
        intro k i u v w huv huw hvw heq
        change (D ⟨k, i⟩).disc.core u = (D ⟨k, i⟩).disc.core v at heq
        change (D ⟨k, i⟩).disc.core u ≠ (D ⟨k, i⟩).disc.core w
        simp only [hDcore] at heq ⊢
        exact B.cap_no_triple k i u v w huv huw hvw heq
      cap_balance := by
        intro k i
        have he : (fun u : Euc2 => (D ⟨k, i⟩).disc.extMap (euc2ProdToEuc4 (u, 0))) =
            fun u : Euc2 => (C ⟨k, i⟩).disc.extMap (euc2ProdToEuc4 (u, 0)) := hDmap ⟨k, i⟩
        change discSelfInterSignSum P.orient (D ⟨k, i⟩).disc = 0
        unfold discSelfInterSignSum selfInterSignSum4D
        rw [he]
        exact B.cap_balance k i }
  exact ⟨E, hPw, hDlf, fun k i => hDmap ⟨k, i⟩⟩

end BalancedCapsV2

/-- Repaired Frontier #4: first-layer balanced core cap separation producing an
enlarged, locally finite, `δ_out`-controlled neighborhood family `N_sep ⊇ N₀`. -/
def P1BHeight2CoreCapSeparationV3_v2 : Prop :=
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
      (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
      (_Ctf : ∀ k, V3PreparedTripleFreeCaps (Cgen k))
      (Ncopy : OG.κ → Set M)
      (_hNcopy_sub : ∀ k, Ncopy k ⊆ N₀ k)
      (_hNcopy_foreign : ∀ k l, k ≠ l → Disjoint (Ncopy k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hFactory : ∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (Ncopy k)),
      ∃ N_sep : OG.κ → Set M, Nonempty (V3BalancedCoreCaps_v2 Q N_sep)

/-- Repaired Frontier #5 consumer (Route (b) target for `@pillar-b-tower`):
identical to `P1BSeparatedGeometricTowerAssemblyV3` except receiving the repaired
`V3BalancedCoreCaps_v2 Q N_sep` instead of the uninhabitable `V3BalancedCoreCaps Q`. -/
def P1BSeparatedGeometricTowerAssemblyV3_v2 : Prop :=
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (H : OG.κ → C(ClosedD2 × ClosedD2, M))
          (_hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
            H k (boundaryS1ToD2 z, v) =
              (G_W k).stage1.baseMap
                (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
          (_hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k))
          (_hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt)
          (_hH_body : ∀ k (v : ClosedD2),
            range (fun u : ClosedD2 => H k (u, v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
              range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z, v)))
          (_hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening)
          (_hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening)
          (_hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap))
          (W : OG.κ → Set Euc4) (inv : OG.κ → M → Euc4)
          (_hW_open : ∀ k, IsOpen (W k))
          (_hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k)
          (_hW_sub : ∀ k, W k ⊆ Q.collarDomain k)
          (_hW_inj : ∀ k, InjOn (Q.collarExt k) (W k))
          (_hW_image : ∀ k, IsOpen (Q.collarExt k '' W k))
          (_hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k))
          (_hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z)
          (_hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y)
          (_hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1)
          (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
          (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
          (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
          (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
          (_hCA_disj : ∀ k j, Disjoint
            ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCB_disj : ∀ k j, Disjoint
            ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hNlf : LocallyFinite N₀)
          (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
            ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map))
          (D : ∀ k : OG.κ, ClosedD2 → C(ClosedD2, M))
          (_hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D k v (boundaryS1ToD2 z) =
            (G_W k).stage1.baseMap
              (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
          (_hD_sub : ∀ k v, range (D k v) ⊆ interior (N₀ k))
          (_hD_obs : ∀ k v, Disjoint (range (D k v)) OG.obstacleWExt)
          (_hD_proper : ∀ k v, Disjoint ((D k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
            (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D k v))
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_caps : ∀ k v l, Disjoint (range (D k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hD_col : ∀ k v, Disjoint (range (D k v)) (range (OG.outerCollar k).collarMap))
          (N_sep : OG.κ → Set M)
          (E : V3BalancedCoreCaps_v2 Q N_sep)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (_hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
            range (E.cap j.1 j.2).disc.framing)),
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            ∃ C : OG.κ → OAIInwardTowerChart M,
              (∀ k, (C k).V ⊆ A k) ∧
              (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
                ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)))

/-- The repaired Pillar B split implies `P1BPreparedGeometricTowerAssemblyV3`. -/
theorem P1BPreparedGeometricTowerAssemblyV3_of_separated_v2
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) :
    P1BPreparedGeometricTowerAssemblyV3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol Cgen
    Ncopy hNsub hNforeign hFactory
  let Ctf k := Classical.choice (Cgen k).exists_preparedTripleFreeCaps
  obtain ⟨N_sep, ⟨B⟩⟩ := hSep OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW Q hlf Cgen Ctf
    Ncopy hNsub hNforeign hFactory
  obtain ⟨E, hPair, hFrameLF, _⟩ := B.exists_separatedFrames
  exact hAssembly ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
    hBody_pw hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF

/-- **Exact bridge to the unchanged frozen `hP1B_v3`**: combining the repaired
Frontier #4 (`P1BHeight2CoreCapSeparationV3_v2`) and Frontier #5
(`P1BSeparatedGeometricTowerAssemblyV3_v2`) proves the exact frozen
`Poincare4DModern.Core.hP1B_v3`. -/
theorem hP1B_v3_of_separatedGeometricTowerAssembly_v2
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_preparedGeometricTowerAssembly
    (P1BPreparedGeometricTowerAssemblyV3_of_separated_v2 hSep hAssembly)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.V3BalancedCoreCaps_v2.N_sep_subset_N₀_union_ext
#print axioms Poincare4DModern.Core.V3BalancedCoreCaps_v2.exists_separatedFrames
#print axioms Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3_of_separated_v2
#print axioms Poincare4DModern.Core.hP1B_v3_of_separatedGeometricTowerAssembly_v2
