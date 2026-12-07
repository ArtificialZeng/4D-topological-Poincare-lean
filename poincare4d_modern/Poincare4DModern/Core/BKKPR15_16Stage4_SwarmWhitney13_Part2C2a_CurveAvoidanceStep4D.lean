import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C2a1_LipschitzCurveAvoid4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2B2a_CutoffCrossGenericEngine4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c2_SymPairBuilders4D

/-!
# Swarm Whitney 13 — Part 2C2a: Single-Disc Finite 1D Segment Avoidance Step

Post-processes the output `D` of `swarmW13_cutoff_singleDisc_step` via localized `collarShearDisc`
bumps around the finitely many points where `D.core` meets a finite list of straight 1D segments
in `{E j}` (`swarmV5FinalUSegSet` via `Part2C2a1.swarmW13_part2C_finite_USegList`).

Because `hD_nt2` ensures no segment hit occurs at a self-double point of `D`, each localized bump
leaves the self-double-point locus **literally unchanged**, preserving every output invariant of
`swarmW13_cutoff_singleDisc_step` while strictly decreasing `BadX(D).card` to `0`.

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section CurveAvoidStep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
private lemma collar_stability_disc_local
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (E : CInfFramedDisc b₂)
    (hint : ∀ (x y : ClosedD2), D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∀ (x y : ClosedD2), D'.core x = E.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D E) x.1 y.1 ≠ 0 := by
  let b₁e : FramedDiskBoundary M (∅ : Set M) :=
    { map := b₁.map, isEmbedding := b₁.isEmbedding, disjoint_obstacle := disjoint_empty _ }
  let b₂e : FramedDiskBoundary M (∅ : Set M) :=
    { map := b₂.map, isEmbedding := b₂.isEmbedding, disjoint_obstacle := disjoint_empty _ }
  let De : CInfFramedDisc b₁e :=
    { framing := D.framing, agrees_boundary := D.agrees_boundary, disjoint_K := disjoint_empty _,
      locally_injective := D.locally_injective, extMap := D.extMap,
      contMDiff_extMap := D.contMDiff_extMap, extMap_eq := D.extMap_eq }
  let Ee : CInfFramedDisc b₂e :=
    { framing := E.framing, agrees_boundary := E.agrees_boundary, disjoint_K := disjoint_empty _,
      locally_injective := E.locally_injective, extMap := E.extMap,
      contMDiff_extMap := E.contMDiff_extMap, extMap_eq := E.extMap_eq }
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant De hD_bij Ee hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  let Dns := normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hD_bij
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hcore_eq : D'.core = Dns.core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]
  have hmap_eq : discCoreMap4D D' = discCoreMap4D Dns := by
    funext u; rw [collarShearDisc_discCoreMap4D_eq]
    simp [Dns, discCoreMap4D, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
      normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, De]
  dsimp only; intro x y hEq
  have hEq' : Dns.core x = Ee.core y := (congrArg (fun f : C(ClosedD2, M) => f x) hcore_eq).symm.trans hEq
  let q : {p : ClosedD2 × ClosedD2 | Dns.core p.1 = Ee.core p.2} := ⟨(x, y), hEq'⟩
  have h0 := he (e.symm q)
  have hq : e (e.symm q) = q := Equiv.apply_symm_apply e q
  have hx1 : (e (e.symm q)).1.1 = x := congrArg (fun z => z.1.1) hq
  have hy1 : (e (e.symm q)).1.2 = y := congrArg (fun z => z.1.2) hq
  change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D Ee) x.1 y.1 ≠ 0
  rw [hmap_eq, ← hx1, ← hy1, h0]
  exact htransv _ _ (e.symm q).2

set_option maxHeartbeats 1600000 in
omit [SecondCountableTopology M] in
/-- **Single-Disc Finite 1D Segment Avoidance (`swarmW13_part2C_cutoff_avoid_finite_1D_segs`)**:
Preserves ALL output fields of `swarmW13_cutoff_singleDisc_step` while eliminating every hit of
`D'.core` with the finitely many straight 1D segments `(E (jOf i)).core ∘ closedD2SegPath (aOf i) (bOf i)`. -/
theorem swarmW13_part2C_cutoff_avoid_finite_1D_segs
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {mE : ℕ} {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {mS : ℕ} (jOf : Fin mS → Fin mE) (aOf bOf : Fin mS → ClosedD2)
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (W₀ D : CInfFramedDisc b)
    {R : ℝ} (_hR_pos : 0 < R) (hR_le : R ≤ 1)
    {ClosedAvoidAll ClosedAvoidInt ClosedAvoidOut : Set M}
    (hClAll_cl : IsClosed ClosedAvoidAll)
    (hClInt_cl : IsClosed ClosedAvoidInt)
    (hClOut_cl : IsClosed ClosedAvoidOut)
    {K_prot U_fix : Set (Euc 2)} (hKprot_cpt : IsCompact K_prot)
    (hUfix_open : IsOpen U_fix) (hKU : K_prot ⊆ U_fix)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_band_avoid : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖})
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_core_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.core) (Set.range (bE j).map))
    (hD_self_tr : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hD_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0)
    (hD_Z : Disjoint (Set.range D.core) Z_avoid)
    (hD_all : ∀ x : ClosedD2, D.core x ∉ ClosedAvoidAll)
    (hD_int : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoidInt)
    (hD_clOut_prot : ∀ x : ClosedD2, D.core x ∈ ClosedAvoidOut → x.1 ∈ K_prot)
    (hD_nt1 : ∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      D.core x₁ = D.core x₂ → D.core x₁ ≠ D.core x₃)
    (hD_nt2 : ∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
      D.core x₁ = D.core x₂ → D.core x₁ ≠ (E j).core y)
    (hKprot_av_E : ∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_prot → D.core x ≠ (E j).core y)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ (U_fix' : Set (Euc 2)) (D' : CInfFramedDisc b),
      IsOpen U_fix' ∧ K_prot ⊆ U_fix' ∧ U_fix' ⊆ U_fix ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
      (∀ u ∈ U_fix', discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, D'.core x ∈ ClosedAvoidOut → x.1 ∈ U_fix' ∧ D'.core x = D.core x) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) ∧
      (∀ (i : Fin mS) (t : Set.Icc (0 : ℝ) 1),
        (E (jOf i)).core (closedD2SegPath (aOf i) (bOf i) t) ∉ Set.range D'.core) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  let γ : Fin mS → ℝ → M := fun i t =>
    (E (jOf i)).extMap (euc2ProdToEuc4 ((1 - t) • (aOf i).1 + t • (bOf i).1, 0))
  have hγ_sm : ∀ i : Fin mS, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (γ i) := fun i =>
    (E (jOf i)).contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp
        ((((contDiff_const.sub contDiff_id).smul contDiff_const).add
          (contDiff_id.smul contDiff_const)).prodMk contDiff_const)).contMDiff
  have hγ_eq : ∀ (i : Fin mS) (t : Set.Icc (0 : ℝ) 1),
      γ i t.1 = (E (jOf i)).core (closedD2SegPath (aOf i) (bOf i) t) := fun i t =>
    (E (jOf i)).extMap_eq (closedD2SegPath (aOf i) (bOf i) t, ⟨0, mem_closedBall_self zero_le_one⟩)
  let SegImg : Set M := ⋃ i : Fin mS, γ i '' Set.Icc (0 : ℝ) 1
  have hSegImg_cl : IsClosed SegImg :=
    isClosed_iUnion_of_finite fun i => (isCompact_Icc.image (hγ_sm i).continuous).isClosed
  have hW0Band_cl : IsClosed (W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) :=
    (((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
      (Set.subset_univ _)).image W₀.framing.continuous).isClosed
  have hBdyE_cl : ∀ j : Fin mE, IsClosed (Set.range (bE j).map) := fun j =>
    (isCompact_range (bE j).isEmbedding.continuous).isClosed
  let BadX : CInfFramedDisc b → Set ClosedD2 := fun Dc => {x : ClosedD2 | Dc.core x ∈ SegImg}
  have hmain : ∀ (n : ℕ) (Dc : CInfFramedDisc b) (Uc : Set (Euc 2)) (ε_d : ℝ),
      0 < ε_d → IsOpen Uc → K_prot ⊆ Uc →
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Dc.extMap (handleToEuc4 p)) ∘ Dc.extMap) (handleToEuc4 p))) →
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        Dc.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) →
      (∀ j : Fin mE, Disjoint (Set.range Dc.core) (Set.range (bE j).map)) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) →
      Disjoint (Set.range Dc.core) Z_avoid →
      (∀ x : ClosedD2, Dc.core x ∉ ClosedAvoidAll) →
      (∀ x : ClosedD2, ‖x.1‖ < R → Dc.core x ∉ ClosedAvoidInt) →
      (∀ x : ClosedD2, Dc.core x ∈ ClosedAvoidOut → x.1 ∈ K_prot) →
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        Dc.core x₁ = Dc.core x₂ → Dc.core x₁ ≠ Dc.core x₃) →
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        Dc.core x₁ = Dc.core x₂ → Dc.core x₁ ≠ (E j).core y) →
      (∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_prot → Dc.core x ≠ (E j).core y) →
      ∀ (hbf : (BadX Dc).Finite), hbf.toFinset.card ≤ n →
      ∃ (U' : Set (Euc 2)) (D' : CInfFramedDisc b),
        IsOpen U' ∧ K_prot ⊆ U' ∧ U' ⊆ Uc ∧
        Set.range D'.framing ⊆ Set.range Dc.framing ∧
        (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = Dc.framing p) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
          D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
        (∀ u ∈ U', discCoreMap4D D' u = discCoreMap4D Dc u) ∧
        (∀ x : ClosedD2, D'.core x ∈ ClosedAvoidOut → x.1 ∈ U' ∧ D'.core x = Dc.core x) ∧
        (∀ x : ClosedD2, dist (D'.core x) (Dc.core x) < ε_d) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) ∧
        Disjoint (Set.range D'.core) Z_avoid ∧
        (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
        (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
        (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
        (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) ∧
        BadX D' = ∅ := by
    intro n; induction n with
    | zero =>
      intro Dc Uc ε_d hεd hUo hKUc hbij hbav hsc hEc hbdy hstr hEtr hZ hall hint hclO hnt1 hnt2 hKE hbf hcard
      have hemp : BadX Dc = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        exact Finset.notMem_empty x (this ▸ hbf.mem_toFinset.mpr hx)
      exact ⟨Uc, Dc, hUo, hKUc, subset_rfl, subset_rfl, fun _ _ => rfl, hbav, fun _ _ => rfl,
        fun x hx => ⟨hKUc (hclO x hx), rfl⟩, fun x => by simpa using hεd,
        hbij, hsc, hEc, hstr, hEtr, hZ, hall, hint, hnt1, hnt2, hemp⟩
    | succ n ih =>
      intro Dc Uc ε_d hεd hUo hKUc hbij hbav hsc hEc hbdy hstr hEtr hZ hall hint hclO hnt1 hnt2 hKE hbf hcard
      by_cases hemp : hbf.toFinset = ∅
      · exact ⟨Uc, Dc, hUo, hKUc, subset_rfl, subset_rfl, fun _ _ => rfl, hbav, fun _ _ => rfl,
          fun x hx => ⟨hKUc (hclO x hx), rfl⟩, fun x => by simpa using hεd,
          hbij, hsc, hEc, hstr, hEtr, hZ, hall, hint, hnt1, hnt2,
          Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
            Finset.notMem_empty x (hemp ▸ hbf.mem_toFinset.mpr hx)⟩
      obtain ⟨x₀, hx₀F⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨i₀, t₀, ht₀, hγ₀⟩ := Set.mem_iUnion.mp (hbf.mem_toFinset.mp hx₀F)
      have hx₀_hitE : Dc.core x₀ = (E (jOf i₀)).core (closedD2SegPath (aOf i₀) (bOf i₀) ⟨t₀, ht₀⟩) :=
        hγ₀.symm.trans (hγ_eq i₀ ⟨t₀, ht₀⟩)
      have hx₀_ltR : ‖x₀.1‖ < R := (hEc (jOf i₀) x₀ _ hx₀_hitE).1
      have hDP_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2}.Finite :=
        (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant Dc hbij
          (fun x y hne hEq => ⟨(hsc x y hne hEq).1.trans_le hR_le, (hsc x y hne hEq).2.trans_le hR_le⟩)
          hstr).1
      let AvoidDom : Set (Euc 2) := K_prot ∪
        ((fun x : ClosedD2 => x.1) '' (BadX Dc \ {x₀})) ∪
        ((fun p : ClosedD2 × ClosedD2 => p.1.1) ''
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2})
      have hAvDom_cl : IsClosed AvoidDom :=
        (hKprot_cpt.isClosed.union (hbf.sdiff.image _).isClosed).union (hDP_fin.image _).isClosed
      have hx₀_notAv : x₀.1 ∉ AvoidDom := fun hm => by
        rcases hm with (hK | ⟨y, ⟨_, hne⟩, hy⟩) | ⟨p, ⟨hne, hEq⟩, hp⟩
        · exact hKE (jOf i₀) x₀ _ hK hx₀_hitE
        · exact hne (Subtype.ext hy)
        · exact hnt2 (jOf i₀) p.1 p.2 _ hne hEq ((congrArg Dc.core (Subtype.ext hp)).trans hx₀_hitE)
      obtain ⟨r_av, hrav_pos, hrav_sub⟩ := Metric.isOpen_iff.mp hAvDom_cl.isOpen_compl x₀.1 hx₀_notAv
      obtain ⟨r, hr_pos, hr_le_r0, hinj, hshift⟩ :=
        swarmW13_part2C_exists_normal_shift_avoid_curves Dc hbij x₀
          (lt_min (show (0 : ℝ) < (R - ‖x₀.1‖) / 2 by linarith) (half_pos hrav_pos)) γ hγ_sm
      have hr_lt_av : r < r_av := hr_le_r0.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrav_pos))
      have hr_lt_R : ‖x₀.1‖ + r < R := by linarith [hr_le_r0.trans (min_le_left _ _)]
      let r₀_supp : ℝ := ‖x₀.1‖ + 3 / 4 * r
      have hr₀s_pos : 0 < r₀_supp := by dsimp only [r₀_supp]; linarith [norm_nonneg x₀.1]
      have hr₀s_lt : r₀_supp < R := by dsimp only [r₀_supp]; linarith
      have hF_cont : Continuous fun p : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (p.1.1, p.2)) :=
        Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      have hSubAvoid : ∀ {S : Set ClosedD2} (_ : IsCompact S) {C : Set M} (_ : IsClosed C),
          (∀ x ∈ S, Dc.core x ∉ C) →
          ∃ ε > 0, ∀ x ∈ S, ∀ v : Euc 2, ‖v‖ < ε → Dc.extMap (euc2ProdToEuc4 (x.1, v)) ∉ C := by
        intro S hS C hC hdisj
        let : CompactSpace S := isCompact_iff_compactSpace.mp hS
        have hFS : Continuous (fun p : S × Euc 2 => Dc.extMap (euc2ProdToEuc4 (p.1.1.1, p.2))) :=
          hF_cont.comp (continuous_subtype_val.prodMap continuous_id)
        obtain ⟨ε, hε, hsp⟩ := swarmW13_c0_avoid_closed hFS hC fun x hx => by
          rw [swarmW13_disc_extMap_core Dc x.1] at hx; exact hdisj x.1 x.2 hx
        exact ⟨ε, hε, fun x hx v hv => hsp ⟨x, hx⟩ v hv⟩
      let S_supp : Set ClosedD2 := {x : ClosedD2 | ‖x.1 - x₀.1‖ ≤ 3 / 4 * r}
      let S_ann : Set ClosedD2 := {x : ClosedD2 | r / 2 ≤ ‖x.1 - x₀.1‖ ∧ ‖x.1 - x₀.1‖ ≤ 3 / 4 * r}
      let S_ext : Set ClosedD2 := {x : ClosedD2 | r ≤ ‖x.1 - x₀.1‖}
      have hSsupp_cpt : IsCompact S_supp :=
        isCompact_univ.of_isClosed_subset
          (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const) (Set.subset_univ _)
      have hSann_cpt : IsCompact S_ann :=
        isCompact_univ.of_isClosed_subset
          ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
            (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)) (Set.subset_univ _)
      have hSext_cl : IsClosed (Dc.core '' S_ext) :=
        ((isCompact_univ.of_isClosed_subset
          (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm)
          (Set.subset_univ _)).image Dc.core.continuous).isClosed
      have hSsupp_ltR : ∀ x ∈ S_supp, ‖x.1‖ < R := fun x hx => by
        have htr := norm_add_le (x.1 - x₀.1) x₀.1; rw [sub_add_cancel] at htr
        linarith [show ‖x.1 - x₀.1‖ ≤ 3 / 4 * r from hx]
      have hSsupp_av : ∀ x ∈ S_supp, x.1 ∉ AvoidDom := fun x hx =>
        hrav_sub (by rw [Metric.mem_ball, dist_eq_norm]; linarith [show ‖x.1 - x₀.1‖ ≤ 3 / 4 * r from hx])
      obtain ⟨ε_ann, hεann_pos, hεann⟩ := hSubAvoid hSann_cpt hSegImg_cl fun x hx hm =>
        hSsupp_av x hx.2 (Or.inl (Or.inr ⟨x, ⟨hm, fun he => by
          have h1 : r / 2 ≤ ‖x.1 - x₀.1‖ := hx.1; rw [congrArg Subtype.val he, sub_self, norm_zero] at h1; linarith⟩, rfl⟩))
      obtain ⟨ε_dp, hεdp_pos, hεdp⟩ := hSubAvoid hSsupp_cpt hSext_cl fun x hx ⟨y, hy, hyEq⟩ =>
        hSsupp_av x hx (Or.inr ⟨(x, y), ⟨fun he => by
          have hxy : x.1 = y.1 := congrArg Subtype.val he
          have hx' : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r := hx
          rw [hxy] at hx'; linarith [show r ≤ ‖y.1 - x₀.1‖ from hy],
          hyEq.symm⟩, rfl⟩)
      obtain ⟨ε_out, hεout_pos, hεout⟩ := hSubAvoid hSsupp_cpt hClOut_cl fun x hx hm =>
        hSsupp_av x hx (Or.inl (Or.inl (hclO x hm)))
      obtain ⟨ε_all, hεall_pos, hεall⟩ := hSubAvoid hSsupp_cpt hClAll_cl fun x _ => hall x
      obtain ⟨ε_int, hεint_pos, hεint⟩ := hSubAvoid hSsupp_cpt hClInt_cl fun x hx => hint x (hSsupp_ltR x hx)
      obtain ⟨ε_Z, hεZ_pos, hεZ⟩ := hSubAvoid hSsupp_cpt hZ_fin.isClosed fun x _ hm =>
        Set.disjoint_left.mp hZ ⟨x, rfl⟩ hm
      obtain ⟨ε_band, hεband_pos, hεband⟩ := hSubAvoid hSsupp_cpt hW0Band_cl fun x hx => hbav x (hSsupp_ltR x hx)
      obtain ⟨ε_dst, hεdst_pos, hεdst⟩ := swarmW13_c0_dist_small Dc (half_pos hεd)
      choose ε_bdy hεbdy_pos hεbdy using fun j : Fin mE =>
        hSubAvoid hSsupp_cpt (hBdyE_cl j) fun x _ hm => Set.disjoint_left.mp (hbdy j) ⟨x, rfl⟩ hm
      have hFbdy := swarmW13_part2C_fold_min (Finset.univ : Finset (Fin mE)) 1 ε_bdy zero_lt_one hεbdy_pos
      choose ε_Etr hεEtr_pos hεEtr using fun j : Fin mE =>
        (collar_stability_disc_local orient Dc hbij (E j)
          (fun x y hEq => ⟨(hEc j x y hEq).1.trans_le hR_le, (hEc j x y hEq).2⟩) (hEtr j)).2
      have hFEtr := swarmW13_part2C_fold_min (Finset.univ : Finset (Fin mE)) 1 ε_Etr zero_lt_one hεEtr_pos
      let ε_all_t : ℝ := min
        (min (min ε_ann ε_dp) (min ε_out ε_all))
        (min (min (min ε_int ε_Z) (min ε_band ε_dst))
          (min (min (Finset.univ.fold min 1 ε_bdy) (Finset.univ.fold min 1 ε_Etr)) (min (1 / 4) (r / 2))))
      have hεt_pos : 0 < ε_all_t :=
        lt_min (lt_min (lt_min hεann_pos hεdp_pos) (lt_min hεout_pos hεall_pos))
          (lt_min (lt_min (lt_min hεint_pos hεZ_pos) (lt_min hεband_pos hεdst_pos))
            (lt_min (lt_min hFbdy.1 hFEtr.1) (lt_min (by norm_num) (half_pos hr_pos))))
      obtain ⟨B_bump, hB_pos, hB_le⟩ := radialBump2D_fderiv_bounded x₀.1 hr_pos
      let η' : ℝ := min ε_all_t (ε_all_t / (B_bump + 1))
      have hη'_pos : 0 < η' := lt_min hεt_pos (div_pos hεt_pos (by linarith))
      have hη'_le : η' ≤ r / 2 := (min_le_left _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      obtain ⟨cv, hcv_lt, hcv_av⟩ := hshift hη'_pos hη'_le
      let φ : Euc 2 → Euc 2 := fun u => radialBump2D x₀.1 r u • cv
      have hφ_cd : ContDiff ℝ ∞ φ := (radialBump2D_contDiff x₀.1 r).smul contDiff_const
      have hφ_zero_out : ∀ u : Euc 2, 3 / 4 * r ≤ ‖u - x₀.1‖ → φ u = 0 := fun u hu => by
        dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hu, zero_smul]
      have hφ_supp : ∀ u : Euc 2, r₀_supp < ‖u‖ → φ u = 0 := fun u hu =>
        hφ_zero_out u (by have := norm_add_le (u - x₀.1) x₀.1; rw [sub_add_cancel] at this; dsimp only [r₀_supp] at hu; linarith)
      have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all_t := fun u => by
        have hI := radialBump2D_mem_Icc x₀.1 r u
        rw [norm_smul, Real.norm_of_nonneg hI.1]
        nlinarith [lt_of_lt_of_le hcv_lt (min_le_left _ _), norm_nonneg cv]
      have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all_t := fun u => by
        have h1 := swarmW13_fderiv_smul_const_norm_le (radialBump2D_contDiff x₀.1 r) cv u
        have hc2 := lt_of_lt_of_le hcv_lt (min_le_right _ _)
        have hB1 : 0 < B_bump + 1 := by linarith
        calc ‖fderiv ℝ φ u‖ ≤ B_bump * ‖cv‖ := h1.trans (mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg _))
          _ ≤ (B_bump + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (B_bump + 1) * (ε_all_t / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
          _ = ε_all_t := mul_div_cancel₀ _ hB1.ne'
      have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u => (hφ_norm u).le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      let D₁ := collarShearDisc Dc hr₀s_pos hr₀s_lt hR_le φ hφ_cd hφ_supp hφ_bd hbij
      have hD₁_core := collarShearDisc_core_eq Dc hr₀s_pos hr₀s_lt hR_le φ hφ_cd hφ_supp hφ_bd hbij
      have hD₁_map := collarShearDisc_discCoreMap4D_eq Dc hr₀s_pos hr₀s_lt hR_le φ hφ_cd hφ_supp hφ_bd hbij
      have hD₁_core_out : ∀ x : ClosedD2, 3 / 4 * r ≤ ‖x.1 - x₀.1‖ → D₁.core x = Dc.core x := fun x hx => by
        rw [hD₁_core x, hφ_zero_out x.1 hx, swarmW13_disc_extMap_core Dc x]
      have hD₁_ev_out : ∀ u : Euc 2, 3 / 4 * r < ‖u - x₀.1‖ → discCoreMap4D D₁ =ᶠ[𝓝 u] discCoreMap4D Dc :=
        fun u hu => by
          have ho : IsOpen {w : Euc 2 | 3 / 4 * r < ‖w - x₀.1‖} :=
            isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
          filter_upwards [ho.mem_nhds hu] with w hw
          rw [hD₁_map]; dsimp only; rw [hφ_zero_out w hw.le]; rfl
      have hD₁_dp_out : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          3 / 4 * r < ‖x.1 - x₀.1‖ ∧ 3 / 4 * r < ‖y.1 - x₀.1‖ ∧ Dc.core x = Dc.core y := by
        intro x y hxy hEq
        have hlt_both : ¬ (‖x.1 - x₀.1‖ < r ∧ ‖y.1 - x₀.1‖ < r) := fun ⟨hx, hy⟩ => by
          rw [hD₁_core x, hD₁_core y] at hEq
          have hr2 : ∀ u, ‖φ u‖ < r := fun u => (hφ_norm u).trans_le
            (((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _)))).trans (by linarith))
          have hz := hinj ⟨(x.1, φ x.1), ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hx,
              by simpa [Metric.mem_ball] using hr2 x.1⟩, rfl⟩
            ⟨(y.1, φ y.1), ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hy,
              by simpa [Metric.mem_ball] using hr2 y.1⟩, rfl⟩ hEq
          refine hxy (Subtype.ext ?_); ext q; fin_cases q
          · exact congrArg (fun z : Euc4 => z 0) hz
          · exact congrArg (fun z : Euc4 => z 1) hz
        have hx_gt : 3 / 4 * r < ‖x.1 - x₀.1‖ := by
          by_contra hx; push Not at hx
          have hy_ge : r ≤ ‖y.1 - x₀.1‖ := by by_contra hy; push Not at hy; exact hlt_both ⟨by linarith, hy⟩
          rw [hD₁_core x, hD₁_core_out y (by linarith)] at hEq
          exact hεdp x hx (φ x.1) ((hφ_norm x.1).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            ⟨y, hy_ge, hEq.symm⟩
        have hy_gt : 3 / 4 * r < ‖y.1 - x₀.1‖ := by
          by_contra hy; push Not at hy
          have hx_ge : r ≤ ‖x.1 - x₀.1‖ := by by_contra hx; push Not at hx; exact hlt_both ⟨hx, by linarith⟩
          rw [hD₁_core y, hD₁_core_out x (by linarith)] at hEq
          exact hεdp y hy (φ y.1) ((hφ_norm y.1).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            ⟨x, hx_ge, hEq⟩
        exact ⟨hx_gt, hy_gt, by rwa [hD₁_core_out x hx_gt.le, hD₁_core_out y hy_gt.le] at hEq⟩
      have hBad1_sub : BadX D₁ ⊆ BadX Dc \ {x₀} := fun x hx => by
        by_cases h1 : ‖x.1 - x₀.1‖ ≤ r / 2
        · exfalso; obtain ⟨i, t, ht, hEq⟩ := Set.mem_iUnion.mp hx
          rw [hD₁_core x] at hEq
          have hφ1 : φ x.1 = cv := by dsimp only [φ]; rw [radialBump2D_one_of_le hr_pos h1, one_smul]
          rw [hφ1] at hEq; exact hcv_av x.1 h1 i t ht hEq.symm
        · by_cases h2 : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
          · exfalso
            exact hεann x ⟨le_of_not_ge h1, h2⟩ (φ x.1)
              ((hφ_norm x.1).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
              (by rwa [← hD₁_core x])
          · have hxc : D₁.core x = Dc.core x := hD₁_core_out x (le_of_not_ge h2)
            exact ⟨by change Dc.core x ∈ SegImg; rwa [← hxc],
              fun he => h2 (by rw [congrArg Subtype.val he, sub_self, norm_zero]; linarith)⟩
      have hbf1 : (BadX D₁).Finite := hbf.subset (hBad1_sub.trans Set.sdiff_subset)
      have hcard1 : hbf1.toFinset.card ≤ n := by
        have hss : hbf1.toFinset ⊂ hbf.toFinset := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz => hbf.mem_toFinset.mpr (hBad1_sub (hbf1.mem_toFinset.mp hz)).1,
           fun hEq => (hBad1_sub (hbf1.mem_toFinset.mp (hEq ▸ hx₀F))).2 rfl⟩
        have := Finset.card_lt_card hss; omega
      let U₁ : Set (Euc 2) := Uc ∩ (Metric.closedBall x₀.1 (3 / 4 * r))ᶜ
      have hU1_open : IsOpen U₁ := hUo.inter Metric.isClosed_closedBall.isOpen_compl
      have hKU1 : K_prot ⊆ U₁ := fun u hu => ⟨hKUc hu, fun hm =>
        hrav_sub (by rw [Metric.mem_ball, dist_eq_norm]; rw [Metric.mem_closedBall, dist_eq_norm] at hm; linarith)
          (Or.inl (Or.inl hu))⟩
      have hD₁_U1 : ∀ u ∈ U₁, discCoreMap4D D₁ u = discCoreMap4D Dc u := fun u hu => by
        have hgt : 3 / 4 * r < ‖u - x₀.1‖ := by
          have := hu.2; rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at this; exact this
        rw [hD₁_map]; dsimp only; rw [hφ_zero_out u hgt.le]; rfl
      have hD₁_bdy : ∀ j : Fin mE, Disjoint (Set.range D₁.core) (Set.range (bE j).map) := fun j =>
        Set.disjoint_left.mpr (by
          rintro _ ⟨x, rfl⟩ hm
          by_cases hx : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
          · rw [hD₁_core x] at hm
            exact hεbdy j x hx (φ x.1) ((hφ_norm x.1).trans_le
              (((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_left _ _).trans (min_le_left _ _)))).trans (hFbdy.2.2 j (Finset.mem_univ _)))) hm
          · rw [hD₁_core_out x (le_of_not_ge hx)] at hm
            exact Set.disjoint_left.mp (hbdy j) ⟨x, rfl⟩ hm)
      have hD₁_clO : ∀ x : ClosedD2, D₁.core x ∈ ClosedAvoidOut → x.1 ∈ K_prot := fun x hm => by
        by_cases hx : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
        · exfalso; rw [hD₁_core x] at hm
          exact hεout x hx (φ x.1) ((hφ_norm x.1).trans_le
            ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hm
        · exact hclO x (hD₁_core_out x (le_of_not_ge hx) ▸ hm)
      obtain ⟨U', D', hU'o, hKU', hU'sub, hsub', hcol', hbav', hU'eq, hclO', hdst', hbij',
          hsc', hEc', hstr', hEtr', hZ', hall', hint', hnt1', hnt2', hemp'⟩ :=
        ih D₁ U₁ (ε_d / 2) (half_pos hεd) hU1_open hKU1
          (collarShearDisc_bijective_fderiv Dc hr₀s_pos hr₀s_lt hR_le φ hφ_cd hφ_supp hφ_bd hbij)
          (fun x hx hm => by
            by_cases hxs : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
            · rw [hD₁_core x] at hm
              exact hεband x hxs (φ x.1) ((hφ_norm x.1).trans_le
                ((min_le_right _ _).trans ((min_le_left _ _).trans
                  ((min_le_right _ _).trans (min_le_left _ _))))) hm
            · exact hbav x hx (hD₁_core_out x (le_of_not_ge hxs) ▸ hm))
          (fun x y hxy hEq => hsc x y hxy (hD₁_dp_out x y hxy hEq).2.2)
          (fun j x y hEq => by
            by_cases hxs : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
            · refine ⟨hSsupp_ltR x hxs, lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_⟩
              exact Set.disjoint_left.mp (hD₁_bdy j) ⟨x, hEq⟩
                ⟨⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩,
                  ((E j).agrees_boundary _).symm⟩
            · exact hEc j x y (hD₁_core_out x (le_of_not_ge hxs) ▸ hEq))
          hD₁_bdy
          (fun x y hxy hEq => by
            obtain ⟨hxg, hyg, h0⟩ := hD₁_dp_out x y hxy hEq
            have hfx := hD₁_ev_out x.1 hxg; have hfy := hD₁_ev_out y.1 hyg
            have h1 : discCoreMap4D D₁ x.1 = discCoreMap4D D₁ y.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
            have h2 : discCoreMap4D Dc x.1 = discCoreMap4D Dc y.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h0
            rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient h1]
            intro _
            have ht0 := (manifoldTransverseSign4D_ne_zero_iff_transverse orient h2).mp (hstr x y hxy h0) h2
            have hec : chartAt Euc4 (discCoreMap4D D₁ x.1) = chartAt Euc4 (discCoreMap4D Dc x.1) := by
              rw [hfx.self_of_nhds]
            dsimp only at ht0 ⊢
            rw [hec, (hfx.fun_comp _).fderiv_eq, (hfy.fun_comp _).fderiv_eq]; exact ht0)
          (fun j => hεEtr j hr₀s_pos hr₀s_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
            have hle : ε_all_t ≤ ε_Etr j :=
              ((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_left _ _).trans (min_le_right _ _)))).trans (hFEtr.2.2 j (Finset.mem_univ _))
            ⟨(hφ_norm u).trans_le hle, (hφ_fd u).trans_le hle⟩)
          (Set.disjoint_left.mpr (by
            rintro _ ⟨x, rfl⟩ hm
            by_cases hxs : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
            · rw [hD₁_core x] at hm
              exact hεZ x hxs (φ x.1) ((hφ_norm x.1).trans_le
                ((min_le_right _ _).trans ((min_le_left _ _).trans
                  ((min_le_left _ _).trans (min_le_right _ _))))) hm
            · exact Set.disjoint_left.mp hZ ⟨x, (hD₁_core_out x (le_of_not_ge hxs)).symm⟩ hm))
          (fun x hm => by
            by_cases hxs : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
            · rw [hD₁_core x] at hm
              exact hεall x hxs (φ x.1) ((hφ_norm x.1).trans_le
                ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hm
            · exact hall x (hD₁_core_out x (le_of_not_ge hxs) ▸ hm))
          (fun x hx hm => by
            by_cases hxs : ‖x.1 - x₀.1‖ ≤ 3 / 4 * r
            · rw [hD₁_core x] at hm
              exact hεint x hxs (φ x.1) ((hφ_norm x.1).trans_le
                ((min_le_right _ _).trans ((min_le_left _ _).trans
                  ((min_le_left _ _).trans (min_le_left _ _))))) hm
            · exact hint x hx (hD₁_core_out x (le_of_not_ge hxs) ▸ hm))
          hD₁_clO
          (fun x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 =>
            hnt1 x₁ x₂ x₃ h12 h13 h23 (hD₁_dp_out x₁ x₂ h12 hEq12).2.2 (hD₁_dp_out x₁ x₃ h13 hEq13).2.2)
          (fun j x₁ x₂ y h12 hEq12 => by
            obtain ⟨hx1, _, h0⟩ := hD₁_dp_out x₁ x₂ h12 hEq12
            rw [hD₁_core_out x₁ hx1.le]; exact hnt2 j x₁ x₂ y h12 h0)
          (fun j x y hxK => by
            have h1 := hD₁_U1 x.1 (hKU1 hxK)
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h1
            rw [h1]; exact hKE j x y hxK)
          hbf1 hcard1
      refine ⟨U', D', hU'o, hKU', hU'sub.trans Set.inter_subset_left,
        hsub'.trans (collarShearDisc_range_subset Dc hr₀s_pos hr₀s_lt hR_le φ hφ_cd hφ_supp hφ_bd hbij),
        fun p hp => (hcol' p hp).trans (collarShearDisc_framing_eq_of_norm_ge Dc hr₀s_pos hr₀s_lt hR_le φ hφ_cd hφ_supp hφ_bd hbij hp),
        hbav', fun u hu => (hU'eq u hu).trans (hD₁_U1 u (hU'sub hu)),
        fun x hx => by
          obtain ⟨hxu, hxeq⟩ := hclO' x hx
          have h1 := hD₁_U1 x.1 (hU'sub hxu); rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h1
          exact ⟨hxu, hxeq.trans h1⟩,
        fun x => (dist_triangle (D'.core x) (D₁.core x) (Dc.core x)).trans_lt (by
          have h1 : dist (D₁.core x) (Dc.core x) < ε_d / 2 := by
            rw [hD₁_core x]
            exact hεdst x (φ x.1) ((hφ_norm x.1).trans_le
              ((min_le_right _ _).trans ((min_le_left _ _).trans
                ((min_le_right _ _).trans (min_le_right _ _)))))
          linarith [hdst' x]),
        hbij', hsc', hEc', hstr', hEtr', hZ', hall', hint', hnt1', hnt2', hemp'⟩
  have hbad_fin : (BadX D).Finite := by
    have hE_fin : ∀ j : Fin mE, {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2}.Finite := fun j =>
      (collar_stability_disc_local orient D hD_bij (E j)
        (fun x y hEq => ⟨(hD_E_central j x y hEq).1.trans_le hR_le, (hD_E_central j x y hEq).2⟩)
        (hD_E_tr j)).1
    exact (Set.finite_iUnion fun j => (hE_fin j).image Prod.fst).subset fun x hx => by
      obtain ⟨i, t, ht, hEq⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨jOf i, (x, closedD2SegPath (aOf i) (bOf i) ⟨t, ht⟩),
        hEq.symm.trans (hγ_eq i ⟨t, ht⟩), rfl⟩
  obtain ⟨U', D', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hemp⟩ :=
    hmain hbad_fin.toFinset.card D U_fix ε_dist hε_dist hUfix_open hKU hD_bij hD_band_avoid hD_self_central
      hD_E_central hD_core_bdy_E hD_self_tr hD_E_tr hD_Z hD_all hD_int hD_clOut_prot hD_nt1 hD_nt2
      hKprot_av_E hbad_fin le_rfl
  exact ⟨U', D', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    fun i t ⟨x, hx⟩ => Set.eq_empty_iff_forall_notMem.mp hemp x
      (Set.mem_iUnion.mpr ⟨i, t.1, t.2, (hγ_eq i t).trans hx.symm⟩)⟩

end CurveAvoidStep

end Poincare4DModern.Core
