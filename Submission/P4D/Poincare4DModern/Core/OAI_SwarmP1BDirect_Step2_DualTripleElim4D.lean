import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1PatchTube4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_DualPatchRoom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2b1: Relative Sphere Triple-Point Elimination & Double Collar-Shear Lift (`OAI_SwarmP1BDirect_Step2_DualTripleElim4D`)

Provides the two core smooth-sphere perturbation engines used by `Stage1DualGen4D`:
1. `p1bStep2_sphere_eliminate_bad_self_dp_rel_cap`: localized `sphereBump` induction removing all
   triple points `G ∩ G ∩ G` and `G ∩ G ∩ D l` while fixing a closed protected cap `K_cap` up to
   positive normal scaling `s_sc • v` (`s_sc ∈ (0, 1]`) and keeping `U_capᶜ` disjoint from a closed
   obstacle `ClosedAvoid`.
2. `p1bStep2_hemisphereMinus_eq_plus_inv` & `p1bStep2_hemisphereMinus_inv_on_S2`: exact
   stereographic inversion identities on `S²`.
3. `p1bStep2_sphere_lift_doubleCollarShear`: lifts a pair of `R = 1/2` collar shears `(r₁, φ₁)` and
   `(r₂, φ₂)` on the complementary latitude disc `D_lat` of a framed sphere `G` back to a global
   smooth framed sphere `G₂` (`range G₂.framing ⊆ range G.framing`, full `bijective_fderiv`),
   agreeing identically with `G` on the northern cap `{c_half ≤ (sphereReflectTo u₀ y) 2}` and
   locally diffeomorphically with `D₂` on `{z₂ < c_half}`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators

open private compact_compl_disjoint_of_c0_small compact_avoid_closed_of_c0_small
  sphere_local_chart_neighborhood finset_fold_min_spec sphere_extMap_core_eq fderiv_smul_const_norm_le
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

/-! ## Section 1 — Relative `sphereBump` Triple-Point Elimination -/

section RelTripleElim

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1600000 in
/-- Removes all triple points `G ∩ G ∩ G` and `G ∩ G ∩ D l` by finitely many `sphereBump` normal
shears supported outside the closed cap `K_cap`, preserving `G.framing` on `K_cap` up to a single
positive normal-fiber scaling `s_sc ∈ (0, 1]`, keeping `U_capᶜ` disjoint from `ClosedAvoid`, and
preserving `bijective_fderiv`, `Z_avoid`-disjointness, and sign-preserving bijections on `DP(G)`
and `D l ∩ G`. -/
theorem p1bStep2_sphere_eliminate_bad_self_dp_rel_cap
    (orient : SmoothOrientation4D M)
    {K : Set M}
    {mD : ℕ} {bD : Fin mD → FramedDiskBoundary M K}
    (D : ∀ l : Fin mD, CInfFramedDisc (bD l))
    {Z_avoid ClosedAvoid : Set M} (hZ_fin : Z_avoid.Finite) (hCl_closed : IsClosed ClosedAvoid)
    {K_cap U_cap : Set SphereS2} (hKcap_cl : IsClosed K_cap) (hUcap_open : IsOpen U_cap)
    (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hdisj_bdy : ∀ l : Fin mD, Disjoint (Set.range G.framing) (Set.range (bD l).map))
    (hdisj_Z : Disjoint (Set.range G.core) Z_avoid)
    (hdisj_Cl : ∀ y : SphereS2, y ∉ U_cap → G.core y ∉ ClosedAvoid)
    (hself_off_cap : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G.core y₁ = G.core y₂ → y₁ ∉ K_cap ∧ y₂ ∉ K_cap)
    (htransv_self : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G.core y₁ = G.core y₂ →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G y₁) (sphereLocalCoreMap4D G y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    (htransv_D : ∀ (l : Fin mD) (x : ClosedD2) (y : SphereS2), (D l).core x = G.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (D l)) (sphereLocalCoreMap4D G y)
        x.1 (sphereLocalCoord4D y) ≠ 0) :
    ∃ (G' : CInfFramedSphere M K) (s_sc : ℝ) (hs_pos : 0 < s_sc) (hs_le1 : s_sc ≤ 1),
      Set.range G'.framing ⊆ Set.range G.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), y ∈ K_cap →
        G'.framing (y, v) = G.framing (y, ⟨s_sc • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
          nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1])⟩)) ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      Disjoint (Set.range G'.core) Z_avoid ∧
      (∀ y : SphereS2, y ∉ U_cap → G'.core y ∉ ClosedAvoid) ∧
      (∃ e_self : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2} ≃
          {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G'.core p.1 = G'.core p.2},
        ∀ p, manifoldTransverseSign4D orient
            (sphereLocalCoreMap4D G' (e_self p).1.1) (sphereLocalCoreMap4D G' (e_self p).1.2)
            (sphereLocalCoord4D (e_self p).1.1) (sphereLocalCoord4D (e_self p).1.2) =
          manifoldTransverseSign4D orient
            (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
            (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) ∧
      (∀ l : Fin mD, ∃ e_D : {p : ClosedD2 × SphereS2 | (D l).core p.1 = G.core p.2} ≃
          {p : ClosedD2 × SphereS2 | (D l).core p.1 = G'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D (D l)) (sphereLocalCoreMap4D G' (e_D p).1.2)
            (e_D p).1.1.1 (sphereLocalCoord4D (e_D p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D (D l)) (sphereLocalCoreMap4D G p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ y₁ y₂ y₃ : SphereS2, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        G'.core y₁ = G'.core y₂ → G'.core y₁ ≠ G'.core y₃) ∧
      (∀ (l : Fin mD) (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ →
        G'.core y₁ = G'.core y₂ → G'.core y₁ ≠ (D l).core x) := by
  classical
  have horient_loc := orient.chartSign_locallyConstant
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace (U_capᶜ : Set SphereS2) := isCompact_iff_compactSpace.mp hUcap_open.isClosed_compl.isCompact
  let isBad (Gc : CInfFramedSphere M K) (p : SphereS2 × SphereS2) : Prop :=
    (p.1 ≠ p.2 ∧ Gc.core p.1 = Gc.core p.2) ∧
      ((∃ y₃ : SphereS2, y₃ ≠ p.1 ∧ y₃ ≠ p.2 ∧ Gc.core p.1 = Gc.core y₃) ∨
       (∃ (l : Fin mD) (x : ClosedD2), Gc.core p.1 = (D l).core x))
  have hmain : ∀ (n : ℕ) (Gc : CInfFramedSphere M K),
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Gc.framing (x, v)) ∘ sphereLocalFramedMap4D Gc x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) →
      (∀ l : Fin mD, Disjoint (Set.range Gc.framing) (Set.range (bD l).map)) →
      Disjoint (Set.range Gc.core) Z_avoid →
      (∀ y : SphereS2, y ∉ U_cap → Gc.core y ∉ ClosedAvoid) →
      (∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → Gc.core y₁ = Gc.core y₂ → y₁ ∉ K_cap ∧ y₂ ∉ K_cap) →
      (∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → Gc.core y₁ = Gc.core y₂ →
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D Gc y₁) (sphereLocalCoreMap4D Gc y₂)
          (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0) →
      (∀ (l : Fin mD) (x : ClosedD2) (y : SphereS2), (D l).core x = Gc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (D l)) (sphereLocalCoreMap4D Gc y)
          x.1 (sphereLocalCoord4D y) ≠ 0) →
      ∀ (hbad_fin : {p | isBad Gc p}.Finite), hbad_fin.toFinset.card ≤ n →
      ∃ (G' : CInfFramedSphere M K) (s_sc : ℝ) (hs_pos : 0 < s_sc) (hs_le1 : s_sc ≤ 1),
        Set.range G'.framing ⊆ Set.range Gc.framing ∧
        (∀ (y : SphereS2) (v : ClosedD2), y ∈ K_cap →
          G'.framing (y, v) = Gc.framing (y, ⟨s_sc • v.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
            nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1])⟩)) ∧
        (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
          (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x)
            (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
        Disjoint (Set.range G'.core) Z_avoid ∧
        (∀ y : SphereS2, y ∉ U_cap → G'.core y ∉ ClosedAvoid) ∧
        (∃ e_self : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ Gc.core p.1 = Gc.core p.2} ≃
            {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G'.core p.1 = G'.core p.2},
          ∀ p, manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D G' (e_self p).1.1) (sphereLocalCoreMap4D G' (e_self p).1.2)
              (sphereLocalCoord4D (e_self p).1.1) (sphereLocalCoord4D (e_self p).1.2) =
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D Gc p.1.1) (sphereLocalCoreMap4D Gc p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) ∧
        (∀ l : Fin mD, ∃ e_D : {p : ClosedD2 × SphereS2 | (D l).core p.1 = Gc.core p.2} ≃
            {p : ClosedD2 × SphereS2 | (D l).core p.1 = G'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D (D l)) (sphereLocalCoreMap4D G' (e_D p).1.2)
              (e_D p).1.1.1 (sphereLocalCoord4D (e_D p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D (D l)) (sphereLocalCoreMap4D Gc p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
        (∀ y₁ y₂ y₃ : SphereS2, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
          G'.core y₁ = G'.core y₂ → G'.core y₁ ≠ G'.core y₃) ∧
        (∀ (l : Fin mD) (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ →
          G'.core y₁ = G'.core y₂ → G'.core y₁ ≠ (D l).core x) := by
    intro n
    induction n with
    | zero =>
      intro Gc hGc_bij _ hGc_Z hGc_Cl _ _ _ hbad_fin hcard0
      have hnone : ∀ p, ¬ isBad Gc p := fun p hp => by
        have hpos : 0 < hbad_fin.toFinset.card := Finset.card_pos.mpr ⟨p, hbad_fin.mem_toFinset.mpr hp⟩
        omega
      refine ⟨Gc, 1, zero_lt_one, le_rfl, Subset.rfl, fun y v _ => by
        congr 1; exact Prod.ext rfl (Subtype.ext (one_smul ℝ v.1).symm),
        hGc_bij, hGc_Z, hGc_Cl, ⟨Equiv.refl _, fun _ => rfl⟩, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun y₁ y₂ y₃ h12 h13 h23 h12e h13e => hnone (y₁, y₂) ⟨⟨h12, h12e⟩, Or.inl ⟨y₃, h13.symm, h23.symm, h13e⟩⟩,
        fun l y₁ y₂ x h12 h12e hxe => hnone (y₁, y₂) ⟨⟨h12, h12e⟩, Or.inr ⟨l, x, hxe⟩⟩⟩
    | succ n ih =>
      intro Gc hGc_bij hGc_bdy hGc_Z hGc_Cl hGc_cap hGc_self hGc_D hbad_fin hcard_le
      by_cases hemp : hbad_fin.toFinset = ∅
      · exact ih Gc hGc_bij hGc_bdy hGc_Z hGc_Cl hGc_cap hGc_self hGc_D hbad_fin (by simp [hemp])
      obtain ⟨p₀, hp₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp₀_bad : isBad Gc p₀ := hbad_fin.mem_toFinset.mp hp₀_mem
      obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
        sphere_pert_transverse_stability_self orient horient_loc Gc hGc_bij hGc_self
      choose hD_fin ε_D hε_D_pos hstab_D using fun l : Fin mD =>
        sphere_pert_transverse_stability_disc orient horient_loc (D l) Gc hGc_bij (hGc_bdy l) (hGc_D l)
      obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := sphere_uniform_local_inj Gc hGc_bij
      obtain ⟨ε_Z, hε_Z_pos, hε_Z_spec⟩ := compact_avoid_closed_of_c0_small
        (F := fun zv : SphereS2 × Euc 2 => Gc.extMap (zv.1.1, zv.2))
        (Gc.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        hZ_fin.isClosed (fun y hyZ => disjoint_left.mp hGc_Z ⟨y, (sphere_extMap_core_eq Gc y).symm⟩ hyZ)
      obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := compact_avoid_closed_of_c0_small
        (F := fun zv : (U_capᶜ : Set SphereS2) × Euc 2 => Gc.extMap (zv.1.1.1, zv.2))
        (Gc.contMDiff_extMap.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))
        hCl_closed (fun y hyCl => hGc_Cl y.1 y.2 (by rwa [← sphere_extMap_core_eq Gc y.1]))
      let DP : Set (SphereS2 × SphereS2) := {p | p.1 ≠ p.2 ∧ Gc.core p.1 = Gc.core p.2}
      let P_self : Set SphereS2 := Prod.fst '' DP
      have hP_fin : P_self.Finite := hDP_fin.image Prod.fst
      have hP_other_fin : (P_self \ {p₀.1}).Finite := hP_fin.sdiff
      have hP_off_cap : ∀ y ∈ P_self, y ∉ K_cap := by
        rintro _ ⟨q, hq, rfl⟩; exact (hGc_cap q.1 q.2 hq.1 hq.2).1
      have hr_cap_ex : ∀ y : P_self, ∃ ρ > 0, Metric.ball y.1 ρ ⊆ K_capᶜ := fun y =>
        Metric.isOpen_iff.mp hKcap_cl.isOpen_compl y.1 (hP_off_cap y.1 y.2)
      choose ρ_cap hρ_cap_pos hρ_cap_sub using hr_cap_ex
      have : Fintype P_self := hP_fin.fintype
      let r_cap_all : ℝ := Finset.univ.fold min (1 : ℝ) ρ_cap
      obtain ⟨hr_cap_all_pos, _, hr_cap_all_le⟩ :=
        finset_fold_min_spec (1 : ℝ) ρ_cap zero_lt_one hρ_cap_pos
      obtain ⟨hhemi_cd, _, hgood_open, hp01_good, hinv_cont, hhemi_inv, _, _⟩ :=
        sphere_local_chart_neighborhood p₀.1
      set hemi : Euc 2 → Euc 3 := if 0 ≤ p₀.1.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
      set invH : SphereS2 → Euc 2 := if 0 ≤ p₀.1.1 2 then sphereUPlus else sphereUMinus
      set good : Set SphereS2 := if 0 ≤ p₀.1.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
      obtain ⟨r_g, hr_g_pos, hr_g_sub⟩ := Metric.isOpen_iff.mp hgood_open p₀.1 hp01_good
      have : Fintype (P_self \ {p₀.1} : Set SphereS2) := hP_other_fin.fintype
      let r_base : ℝ := min (min (δ_inj / 2) r_g) r_cap_all
      let r : ℝ := Finset.univ.fold min r_base
        (fun y : (P_self \ {p₀.1} : Set SphereS2) => dist p₀.1 y.1 / 2)
      obtain ⟨hr_pos, hr_le_base, hr_le_other⟩ :=
        finset_fold_min_spec r_base (fun y : (P_self \ {p₀.1} : Set SphereS2) => dist p₀.1 y.1 / 2)
          (lt_min (lt_min (half_pos hδ_inj_pos) hr_g_pos) hr_cap_all_pos)
          (fun y => half_pos (dist_pos.mpr (Ne.symm y.2.2)))
      have hhemi_at : ContinuousAt hemi (invH p₀.1) := hhemi_cd.continuous.continuousAt
      obtain ⟨ρ_u, hρ_u_pos, _⟩ := Metric.continuousAt_iff.mp hhemi_at (r / 2) (half_pos hr_pos)
      obtain ⟨r_ib, hr_ib_pos, hr_ib_sub⟩ := Metric.continuousAt_iff.mp
        (hinv_cont.continuousAt (hgood_open.mem_nhds hp01_good)) (ρ_u / 2) (half_pos hρ_u_pos)
      let r_box : ℝ := min (min (r / 4) r_cap_all) (min r_g r_ib)
      have hr_box_pos : 0 < r_box := lt_min (lt_min (by linarith) hr_cap_all_pos) (lt_min hr_g_pos hr_ib_pos)
      let K_out : Set (SphereS2 × SphereS2) :=
        {z : SphereS2 × SphereS2 | δ_inj ≤ ‖(z.1 : Euc 3) - (z.2 : Euc 3)‖} \ (⋃ p ∈ DP, Metric.ball p r_box)
      have hK_out_cpt : IsCompact K_out :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      have hK_out_ne : ∀ z ∈ K_out, Gc.extMap (z.1.1, 0) ≠ Gc.extMap (z.2.1, 0) := fun z hz hEq => by
        have hne : z.1 ≠ z.2 := fun h => by
          have hge : δ_inj ≤ ‖(z.1 : Euc 3) - (z.2 : Euc 3)‖ := hz.1
          rw [h, sub_self, norm_zero] at hge; linarith
        exact hz.2 (mem_iUnion₂.mpr ⟨z, ⟨hne, by rwa [sphere_extMap_core_eq Gc z.1, sphere_extMap_core_eq Gc z.2] at hEq⟩,
          Metric.mem_ball_self hr_box_pos⟩)
      obtain ⟨ε_box, hε_box_pos, hε_box_spec⟩ := compact_compl_disjoint_of_c0_small
        (F₁ := fun zv : SphereS2 × Euc 2 => Gc.extMap (zv.1.1, zv.2))
        (F₂ := fun zv : SphereS2 × Euc 2 => Gc.extMap (zv.1.1, zv.2))
        (Gc.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        (Gc.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        hK_out_cpt hK_out_ne
      let W_dp : Set M := (fun p : SphereS2 × SphereS2 => Gc.core p.1) '' DP
      let W_D : Set M := ⋃ l : Fin mD, (fun p : ClosedD2 × SphereS2 => Gc.core p.2) '' {p | (D l).core p.1 = Gc.core p.2}
      let W_all : Set M := W_dp ∪ W_D
      have hW_dp_fin : W_dp.Finite := hDP_fin.image _
      have hW_all_fin : W_all.Finite := hW_dp_fin.union (finite_iUnion fun l => (hD_fin l).image _)
      let A_tr : Set SphereS2 := {y : SphereS2 | r / 2 ≤ ‖y.1 - p₀.1.1‖ ∧ ‖y.1 - p₀.1.1‖ ≤ 3 / 4 * r}
      have hA_tr_cpt : IsCompact A_tr :=
        ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
          (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
      have hA_tr_avoid : ∀ y ∈ A_tr, Gc.extMap (y.1, 0) ∉ W_dp := fun y hy hmem => by
        rw [sphere_extMap_core_eq Gc y] at hmem
        obtain ⟨q, hqDP, hqEq⟩ := hmem
        have hy_P : y ∈ P_self := if hyq : y = q.1 then hyq ▸ ⟨q, hqDP, rfl⟩ else ⟨(y, q.1), ⟨hyq, hqEq.symm⟩, rfl⟩
        by_cases h0 : y = p₀.1
        · have hy1 : r / 2 ≤ ‖y.1 - p₀.1.1‖ := hy.1; rw [h0, sub_self, norm_zero] at hy1; linarith
        · have hle := hr_le_other ⟨y, hy_P, h0⟩
          have hdist : dist p₀.1 y = ‖y.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          linarith [hy.2]
      have : CompactSpace A_tr := isCompact_iff_compactSpace.mp hA_tr_cpt
      obtain ⟨ε_tr, hε_tr_pos, hε_tr_spec⟩ := compact_avoid_closed_of_c0_small
        (F := fun zv : A_tr × Euc 2 => Gc.extMap (zv.1.1.1, zv.2))
        (Gc.contMDiff_extMap.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))
        hW_dp_fin.isClosed (fun y => hA_tr_avoid y.1 y.2)
      let ε_D_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_D
      obtain ⟨hε_D_all_pos, _, hε_D_all_le⟩ := finset_fold_min_spec (1 : ℝ) ε_D zero_lt_one hε_D_pos
      let ε_all : ℝ := min (min (min ε_self ε_inj) (min ε_D_all ε_cl))
        (min (min ε_Z ε_box) (min ε_tr (1 / 4)))
      have hε_all_pos : 0 < ε_all :=
        lt_min (lt_min (lt_min hε_self_pos hε_inj_pos) (lt_min hε_D_all_pos hε_cl_pos))
          (lt_min (lt_min hε_Z_pos hε_box_pos) (lt_min hε_tr_pos (by norm_num)))
      obtain ⟨B_bump, _, hB_le⟩ := sphereBump_fderiv_bounded p₀.1 hr_pos
      let η : ℝ := min ε_all (ε_all / (B_bump + 1))
      have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith [hB_le p₀.1.1, norm_nonneg (fderiv ℝ (sphereBump p₀.1 r) p₀.1.1)]))
      let F₁ : Euc4 → M := fun z => Gc.extMap (hemi (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      have hF₁ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₁ :=
        Gc.contMDiff_extMap.comp ((hhemi_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
      have ⟨hbijP, hbijM⟩ := sphere_hemi_framed_bijective_fderiv Gc hGc_bij
      have hF₁_bij : ∀ u ∈ Metric.closedBall (invH p₀.1) (ρ_u / 2),
          Function.Bijective (fderiv ℝ (chartAt Euc4 (F₁ (euc2ProdToEuc4 (u, 0))) ∘ F₁) (euc2ProdToEuc4 (u, 0))) := fun u _ => by
        by_cases hz : 0 ≤ p₀.1.1 2
        · simpa [F₁, hemi, hz, euc4ToEuc2Prod_euc2ProdToEuc4] using hbijP u
        · simpa [F₁, hemi, hz, euc4ToEuc2Prod_euc2ProdToEuc4] using hbijM u
      obtain ⟨c, hc_lt, _, hc_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
        hF₁ (isCompact_closedBall (invH p₀.1) (ρ_u / 2)) hF₁_bij
        (m := 0) (V := Fin.elim0) (surf := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0) hW_all_fin hη_pos
      let φ : Euc 3 → Euc 2 := fun y => sphereBump p₀.1 r y • c
      have hφ_cd : ContDiff ℝ ∞ φ := (sphereBump_contDiff p₀.1 r).smul contDiff_const
      have hφ_norm : ∀ y : Euc 3, ‖φ y‖ < ε_all := fun y => by
        have hIcc := sphereBump_mem_Icc p₀.1 r y
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
        have hc_all : ‖c‖ < ε_all := lt_of_lt_of_le hc_lt (min_le_left _ _)
        calc sphereBump p₀.1 r y * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right hIcc.2 (norm_nonneg c)
          _ = ‖c‖ := one_mul _
          _ < ε_all := hc_all
      have hφ_bd : ∀ y : Euc 3, ‖φ y‖ ≤ 1 / 4 := fun y =>
        (hφ_norm y).le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hφ_fd : ∀ y : Euc 3, ‖fderiv ℝ φ y‖ < ε_all := fun y => by
        have h1 := fderiv_smul_const_norm_le (sphereBump_contDiff p₀.1 r) c y
        have hB1 : 0 < B_bump + 1 := by linarith [hB_le p₀.1.1, norm_nonneg (fderiv ℝ (sphereBump p₀.1 r) p₀.1.1)]
        calc ‖fderiv ℝ φ y‖ ≤ ‖fderiv ℝ (sphereBump p₀.1 r) y‖ * ‖c‖ := h1
          _ ≤ (B_bump + 1) * ‖c‖ := mul_le_mul_of_nonneg_right (by linarith [hB_le y]) (norm_nonneg c)
          _ < (B_bump + 1) * (ε_all / (B_bump + 1)) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hc_lt (min_le_right _ _)) hB1
          _ = ε_all := mul_div_cancel₀ _ hB1.ne'
      have hφ_sm : ∀ ε_t : ℝ, ε_all ≤ ε_t → ∀ y ∈ SphereS2, ‖φ y‖ < ε_t ∧ ‖fderiv ℝ φ y‖ < ε_t :=
        fun ε_t hle y _ => ⟨lt_of_lt_of_le (hφ_norm y) hle, lt_of_lt_of_le (hφ_fd y) hle⟩
      let G₁ : CInfFramedSphere M K := normalShearSphere Gc φ hφ_cd hφ_bd hGc_bij
      have hG₁_core : ∀ y : SphereS2, G₁.core y = Gc.extMap (y.1, φ y.1) := fun y => by
        change Gc.extMap (y.1, (1 / 2 : ℝ) • (0 : Euc 2) + φ y.1) = Gc.extMap (y.1, φ y.1); simp
      have hG₁_sub := normalShearSphere_range_subset Gc φ hφ_cd hφ_bd hGc_bij
      have hG₁_bij := normalShearSphere_bijective_fderiv Gc φ hφ_cd hφ_bd hGc_bij
      have hG₁_cap_fr : ∀ (y : SphereS2) (v : ClosedD2), y ∈ K_cap →
          G₁.framing (y, v) = Gc.framing (y, ⟨(1 / 2 : ℝ) • v.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp v.2])⟩) := fun y v hy => by
        have hdist : r_cap_all ≤ dist y p₀.1 := by
          by_contra hlt
          have hmem : y ∈ Metric.ball p₀.1 (ρ_cap ⟨p₀.1, ⟨p₀, hp₀_bad.1, rfl⟩⟩) :=
            lt_of_lt_of_le (not_le.mp hlt) (hr_cap_all_le ⟨p₀.1, ⟨p₀, hp₀_bad.1, rfl⟩⟩)
          exact hρ_cap_sub ⟨p₀.1, ⟨p₀, hp₀_bad.1, rfl⟩⟩ hmem hy
        have hge : 3 / 4 * r ≤ ‖y.1 - p₀.1.1‖ := by
          rw [Subtype.dist_eq, dist_eq_norm] at hdist
          have hr_cap : r ≤ r_cap_all := hr_le_base.trans (min_le_right _ _)
          linarith
        change Gc.extMap (y.1, (1 / 2 : ℝ) • v.1 + sphereBump p₀.1 r y.1 • c) = _
        rw [sphereBump_zero_of_ge hr_pos hge, zero_smul, add_zero]
        exact Gc.extMap_eq y ⟨(1 / 2 : ℝ) • v.1, _⟩
      have hG₁_Z : Disjoint (Set.range G₁.core) Z_avoid := by
        rw [disjoint_left]; rintro _ ⟨y, rfl⟩ hyZ; rw [hG₁_core y] at hyZ
        exact hε_Z_spec y (φ y.1) (lt_of_lt_of_le (hφ_norm y.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) hyZ
      have hG₁_Cl : ∀ y : SphereS2, y ∉ U_cap → G₁.core y ∉ ClosedAvoid := fun y hy hCl => by
        rw [hG₁_core y] at hCl
        exact hε_cl_spec ⟨y, hy⟩ (φ y.1) (lt_of_lt_of_le (hφ_norm y.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hCl
      obtain ⟨e1_self, he1_self⟩ := hstab_self φ hφ_cd hφ_bd
        (hφ_sm ε_self ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      choose e1_D he1_D using fun l : Fin mD => hstab_D l φ hφ_cd hφ_bd
        (hφ_sm (ε_D l) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hε_D_all_le l)))
      have hG₁_self : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G₁.core y₁ = G₁.core y₂ →
          manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ y₁) (sphereLocalCoreMap4D G₁ y₂)
            (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 := fun y₁ y₂ hne hEq => by
        let q : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G₁.core p.1 = G₁.core p.2} := ⟨(y₁, y₂), hne, hEq⟩
        have h := he1_self (e1_self.symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hGc_self _ _ (e1_self.symm q).2.1 (e1_self.symm q).2.2
      have hG₁_D : ∀ (l : Fin mD) (x : ClosedD2) (y : SphereS2), (D l).core x = G₁.core y →
          manifoldTransverseSign4D orient (discCoreMap4D (D l)) (sphereLocalCoreMap4D G₁ y)
            x.1 (sphereLocalCoord4D y) ≠ 0 := fun l x y hEq => by
        let q : {p : ClosedD2 × SphereS2 | (D l).core p.1 = G₁.core p.2} := ⟨(x, y), hEq⟩
        have h := he1_D l ((e1_D l).symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hGc_D l _ _ ((e1_D l).symm q).2
      have hDP1_in_boxes : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → G₁.core q.1 = G₁.core q.2 →
          q ∈ ⋃ p ∈ DP, Metric.ball p r_box := fun q hne hEq => by
        have hge_inj : δ_inj ≤ ‖q.1.1 - q.2.1‖ := by
          by_contra hlt
          exact hinj φ hφ_cd
            (fun y _ => lt_of_lt_of_le (hφ_norm y) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (fun y _ => lt_of_lt_of_le (hφ_fd y) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            q.1 q.2 (not_le.mp hlt) hne (by rw [← hG₁_core q.1, ← hG₁_core q.2]; exact hEq)
        by_contra hnot
        exact hε_box_spec q ⟨hge_inj, hnot⟩ (φ q.1.1) (φ q.2.1)
          (lt_of_lt_of_le (hφ_norm q.1.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
          (lt_of_lt_of_le (hφ_norm q.2.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
          (by rw [← hG₁_core q.1, ← hG₁_core q.2]; exact hEq)
      have hG₁_cap : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G₁.core y₁ = G₁.core y₂ → y₁ ∉ K_cap ∧ y₂ ∉ K_cap := fun y₁ y₂ hne hEq => by
        obtain ⟨p, hpDP, hq_ball⟩ := mem_iUnion₂.mp (hDP1_in_boxes (y₁, y₂) hne hEq)
        have hq1_d : dist y₁ p.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).1
        have hq2_d : dist y₂ p.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).2
        have hr_le_c : r_box ≤ r_cap_all := (min_le_left _ _).trans (min_le_right _ _)
        refine ⟨hρ_cap_sub ⟨p.1, ⟨p, hpDP, rfl⟩⟩ (lt_of_lt_of_le hq1_d (hr_le_c.trans (hr_cap_all_le _))),
          hρ_cap_sub ⟨p.2, ⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩⟩ (lt_of_lt_of_le hq2_d (hr_le_c.trans (hr_cap_all_le _)))⟩
      have hbad1_sub : {p | isBad G₁ p} ⊆ {p | isBad Gc p} \ {p₀} := by
        intro q hq_bad
        obtain ⟨p, hpDP, hq_ball⟩ := mem_iUnion₂.mp (hDP1_in_boxes q hq_bad.1.1 hq_bad.1.2)
        have hq1_d : dist q.1 p.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).1
        have hq2_d : dist q.2 p.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).2
        have hr_box_r4 : r_box ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
        have hnear_avoid : ∀ y : SphereS2, dist y p₀.1 < r_box → G₁.core y ∉ W_all := fun y hy => by
          have hy_good : y ∈ good := hr_g_sub (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
          have hy_inv : invH y ∈ Metric.closedBall (invH p₀.1) (ρ_u / 2) :=
            Metric.ball_subset_closedBall (hr_ib_sub (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))))
          have hy_r2 : ‖y.1 - p₀.1.1‖ ≤ r / 2 := by
            have h1 : dist y p₀.1 < r / 4 := lt_of_lt_of_le hy hr_box_r4; rw [Subtype.dist_eq, dist_eq_norm] at h1; linarith
          have hG1y : G₁.core y = F₁ (euc2ProdToEuc4 (invH y, c)) := by
            rw [hG₁_core y]; dsimp only [φ, F₁]
            rw [sphereBump_one_of_le hr_pos hy_r2, one_smul, euc4ToEuc2Prod_euc2ProdToEuc4, hhemi_inv y hy_good]
          rw [hG1y]; exact hc_avoid (invH y) hy_inv
        have hfar_unmoved : ∀ y z : SphereS2, z ∈ P_self \ {p₀.1} → dist y z < r_box →
            G₁.core y = Gc.core y ∧ 3 / 4 * r ≤ ‖y.1 - p₀.1.1‖ := fun y z hz hyz => by
          have hsep : r ≤ dist p₀.1 z / 2 := hr_le_other ⟨z, hz⟩
          have hdy : dist p₀.1 y > 3 / 4 * r := by linarith [dist_triangle p₀.1 y z, lt_of_lt_of_le hyz hr_box_r4]
          have hnorm : 3 / 4 * r ≤ ‖y.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at hdy; linarith
          refine ⟨?_, hnorm⟩
          rw [hG₁_core y]; dsimp only [φ]; rw [sphereBump_zero_of_ge hr_pos hnorm, zero_smul]; exact sphere_extMap_core_eq Gc y
        have hno_hit_near : ∀ y_near y_far : SphereS2,
            dist y_near p₀.1 < r_box → 3 / 4 * r ≤ ‖y_far.1 - p₀.1.1‖ → G₁.core y_near = Gc.core y_far →
            ((∃ y₃ : SphereS2, y₃ ≠ y_near ∧ y₃ ≠ y_far ∧ G₁.core y_near = G₁.core y₃) ∨
             (∃ (l : Fin mD) (x : ClosedD2), G₁.core y_near = (D l).core x)) → False := fun y_near y_far hyn hyf hEq hor => by
          rcases hor with ⟨y₃, h3n, h3f, hEq3⟩ | ⟨l, x, hEqD⟩
          · by_cases h3_out : 3 / 4 * r ≤ ‖y₃.1 - p₀.1.1‖
            · have hG1_y3 : G₁.core y₃ = Gc.core y₃ := by
                rw [hG₁_core y₃]; dsimp only [φ]; rw [sphereBump_zero_of_ge hr_pos h3_out, zero_smul]; exact sphere_extMap_core_eq Gc y₃
              rw [hG1_y3] at hEq3
              exact hnear_avoid y_near hyn (Or.inl ⟨(y_far, y₃), ⟨h3f.symm, hEq.symm.trans hEq3⟩, hEq.symm⟩)
            · push Not at h3_out
              have hyn_norm : ‖y_near.1 - p₀.1.1‖ < r / 4 := by
                have h1 : dist y_near p₀.1 < r / 4 := lt_of_lt_of_le hyn hr_box_r4; rwa [Subtype.dist_eq, dist_eq_norm] at h1
              have hdist_lt : ‖y_near.1 - y₃.1‖ < δ_inj := by
                have htr := norm_add_le (y_near.1 - p₀.1.1) (p₀.1.1 - y₃.1)
                have hsub : y_near.1 - p₀.1.1 + (p₀.1.1 - y₃.1) = y_near.1 - y₃.1 := by abel
                rw [hsub, norm_sub_rev p₀.1.1 y₃.1] at htr
                have hle : r ≤ δ_inj / 2 := hr_le_base.trans ((min_le_left _ _).trans (min_le_left _ _))
                linarith
              exact hinj φ hφ_cd
                (fun y _ => lt_of_lt_of_le (hφ_norm y) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                (fun y _ => lt_of_lt_of_le (hφ_fd y) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                y_near y₃ hdist_lt h3n.symm (by rw [← hG₁_core y_near, ← hG₁_core y₃]; exact hEq3)
          · exact hnear_avoid y_near hyn (Or.inr (mem_iUnion.mpr ⟨l, ⟨(x, y_far), hEqD.symm.trans hEq, hEq.symm⟩⟩))
        by_cases hp1 : p.1 = p₀.1
        · exfalso
          have ⟨hG1_q2, hq2_far⟩ := hfar_unmoved q.2 p.2 ⟨⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp1 ▸ hpDP.1.symm⟩ hq2_d
          exact hno_hit_near q.1 q.2 (hp1 ▸ hq1_d) hq2_far (hq_bad.1.2.trans hG1_q2) hq_bad.2
        · by_cases hp2 : p.2 = p₀.1
          · exfalso
            have ⟨hG1_q1, hq1_far⟩ := hfar_unmoved q.1 p.1 ⟨⟨p, hpDP, rfl⟩, hp1⟩ hq1_d
            refine hno_hit_near q.2 q.1 (hp2 ▸ hq2_d) hq1_far (hq_bad.1.2.symm.trans hG1_q1) ?_
            rcases hq_bad.2 with ⟨y₃, h31, h32, hEq3⟩ | ⟨l, x, hEqD⟩
            · exact Or.inl ⟨y₃, h32, h31, hq_bad.1.2.symm.trans hEq3⟩
            · exact Or.inr ⟨l, x, hq_bad.1.2.symm.trans hEqD⟩
          · have ⟨hG1_q1, hq1_far⟩ := hfar_unmoved q.1 p.1 ⟨⟨p, hpDP, rfl⟩, hp1⟩ hq1_d
            have ⟨hG1_q2, _⟩ := hfar_unmoved q.2 p.2 ⟨⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp2⟩ hq2_d
            have hq_DPc : q ∈ DP := ⟨hq_bad.1.1, hG1_q1.symm.trans (hq_bad.1.2.trans hG1_q2)⟩
            have hq_ne_p0 : q ≠ p₀ := fun h => by
              have h1 : q.1 = p₀.1 := congrArg Prod.fst h; rw [h1, sub_self, norm_zero] at hq1_far; linarith
            refine ⟨⟨hq_DPc, ?_⟩, hq_ne_p0⟩
            rcases hq_bad.2 with ⟨y₃, h31, h32, hEq3⟩ | ⟨l, x, hEqD⟩
            · by_cases h3_far : 3 / 4 * r ≤ ‖y₃.1 - p₀.1.1‖
              · have hG1_y3 : G₁.core y₃ = Gc.core y₃ := by
                  rw [hG₁_core y₃]; dsimp only [φ]; rw [sphereBump_zero_of_ge hr_pos h3_far, zero_smul]; exact sphere_extMap_core_eq Gc y₃
                exact Or.inl ⟨y₃, h31, h32, hG1_q1.symm.trans (hEq3.trans hG1_y3)⟩
              · push Not at h3_far; exfalso
                by_cases h3_tr : r / 2 ≤ ‖y₃.1 - p₀.1.1‖
                · have hmem : Gc.extMap (y₃.1, φ y₃.1) ∈ W_dp := by rw [← hG₁_core y₃, ← hEq3, hG1_q1]; exact ⟨q, hq_DPc, rfl⟩
                  exact hε_tr_spec ⟨y₃, h3_tr, h3_far.le⟩ (φ y₃.1)
                    (lt_of_lt_of_le (hφ_norm y₃.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hmem
                · push Not at h3_tr
                  obtain ⟨p', hp'DP, hy3_ball⟩ := mem_iUnion₂.mp (hDP1_in_boxes (y₃, q.1) h31 hEq3.symm)
                  have hy3_d : dist y₃ p'.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hy3_ball)).1
                  have hp'1_eq : p'.1 = p₀.1 := by
                    by_contra hne'
                    have hsep := hr_le_other ⟨p'.1, ⟨p', hp'DP, rfl⟩, hne'⟩
                    have h1 : dist p₀.1 y₃ < r / 2 := by rwa [dist_comm, Subtype.dist_eq, dist_eq_norm]
                    linarith [dist_triangle p₀.1 y₃ p'.1, lt_of_lt_of_le hy3_d hr_box_r4]
                  exact hnear_avoid y₃ (hp'1_eq ▸ hy3_d) (Or.inl ⟨q, hq_DPc, hG1_q1.symm.trans hEq3⟩)
            · exact Or.inr ⟨l, x, hG1_q1.symm.trans hEqD⟩
      have hbad1_fin : {p | isBad G₁ p}.Finite := (hbad_fin.sdiff).subset hbad1_sub
      have hcard_lt : hbad1_fin.toFinset.card < hbad_fin.toFinset.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun q hq => hbad_fin.mem_toFinset.mpr (hbad1_sub (hbad1_fin.mem_toFinset.mp hq)).1,
           fun hEq => (hbad1_sub (hbad1_fin.mem_toFinset.mp (hEq.symm ▸ hp₀_mem))).2 rfl⟩)
      obtain ⟨G', s_sc', hs'_pos, hs'_le1, hG'_sub, hG'_cap, hG'_bij, hG'_Z, hG'_Cl,
          ⟨e2_self, he2_self⟩, hD2, hnt_GGG, hnt_GGD⟩ :=
        ih G₁ hG₁_bij (fun l => (hGc_bdy l).mono_left hG₁_sub) hG₁_Z hG₁_Cl hG₁_cap hG₁_self hG₁_D hbad1_fin (by omega)
      refine ⟨G', (1 / 2 : ℝ) * s_sc', by positivity, by nlinarith, hG'_sub.trans hG₁_sub, fun y v hy => ?_,
        hG'_bij, hG'_Z, hG'_Cl, ⟨e1_self.trans e2_self, fun p => (he2_self (e1_self p)).trans (he1_self p)⟩,
        fun l => let ⟨e2_D, he2_D⟩ := hD2 l; ⟨(e1_D l).trans e2_D, fun p => (he2_D (e1_D l p)).trans (he1_D l p)⟩,
        hnt_GGG, hnt_GGD⟩
      rw [hG'_cap y v hy, hG₁_cap_fr y _ hy]
      congr 1; exact Prod.ext rfl (Subtype.ext (by change (1 / 2 : ℝ) • (s_sc' • v.1) = ((1 / 2 : ℝ) * s_sc') • v.1; rw [smul_smul]))
  obtain ⟨hDP_fin, _, _, _⟩ := sphere_pert_transverse_stability_self orient horient_loc G hG_bij htransv_self
  have hbad_fin : {p | isBad G p}.Finite := hDP_fin.subset (by exact fun _ hp => hp.1)
  exact hmain hbad_fin.toFinset.card G hG_bij hdisj_bdy hdisj_Z hdisj_Cl hself_off_cap htransv_self htransv_D hbad_fin le_rfl

end RelTripleElim

/-! ## Section 2 — Stereographic Inversion & Double Collar-Shear Lift to `CInfFramedSphere` -/

section DoubleCollarShearLift

lemma p1bStep2_hemisphereMinus_eq_plus_inv {a : Euc2} (ha : a ≠ 0) :
    sphereS2HemisphereMinus a = sphereS2HemispherePlus ((‖a‖ ^ 2)⁻¹ • a) := by
  have ha2 : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hpos : 0 < ‖a‖ ^ 2 := by positivity
  have h1 : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have hst1 : stereoDenom a = 1 + ‖a‖ ^ 2 := by unfold stereoDenom; linarith
  have hst2 : stereoDenom ((‖a‖ ^ 2)⁻¹ • a) = (1 + ‖a‖ ^ 2) / ‖a‖ ^ 2 := by
    unfold stereoDenom
    change 1 + ((‖a‖ ^ 2)⁻¹ * a 0) ^ 2 + ((‖a‖ ^ 2)⁻¹ * a 1) ^ 2 = (1 + ‖a‖ ^ 2) / ‖a‖ ^ 2
    field_simp [hpos.ne']; nlinarith
  ext i; fin_cases i
  · change 2 * a 0 / stereoDenom a = 2 * ((‖a‖ ^ 2)⁻¹ * a 0) / stereoDenom ((‖a‖ ^ 2)⁻¹ • a)
    rw [hst1, hst2]; field_simp [hpos.ne', h1.ne']
  · change 2 * a 1 / stereoDenom a = 2 * ((‖a‖ ^ 2)⁻¹ * a 1) / stereoDenom ((‖a‖ ^ 2)⁻¹ • a)
    rw [hst1, hst2]; field_simp [hpos.ne', h1.ne']
  · change (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a =
        (1 - ((‖a‖ ^ 2)⁻¹ * a 0) ^ 2 - ((‖a‖ ^ 2)⁻¹ * a 1) ^ 2) / stereoDenom ((‖a‖ ^ 2)⁻¹ • a)
    rw [hst1, hst2]; field_simp [hpos.ne', h1.ne']; nlinarith

lemma p1bStep2_hemisphereMinus_inv_on_S2 {z : Euc3} (hz1 : ‖z‖ = 1) (hz2 : z 2 < 1) :
    let w : Euc2 := WithLp.toLp 2 ![z 0 / (1 - z 2), z 1 / (1 - z 2)]
    sphereS2HemisphereMinus w = z ∧ ‖w‖ ^ 2 = (1 + z 2) / (1 - z 2) := by
  intro w
  have hzsq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hz1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hden : 0 < 1 - z 2 := sub_pos.mpr hz2
  have hw_sq_sum : (z 0 / (1 - z 2)) ^ 2 + (z 1 / (1 - z 2)) ^ 2 = (1 + z 2) / (1 - z 2) := by
    field_simp [hden.ne']; nlinarith
  have hw2 : ‖w‖ ^ 2 = (1 + z 2) / (1 - z 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact hw_sq_sum
  have hst : stereoDenom w = 2 / (1 - z 2) := by
    unfold stereoDenom
    change 1 + (z 0 / (1 - z 2)) ^ 2 + (z 1 / (1 - z 2)) ^ 2 = 2 / (1 - z 2)
    rw [add_assoc, hw_sq_sum]; field_simp [hden.ne']; ring
  refine ⟨?_, hw2⟩
  ext i; fin_cases i
  · change 2 * (z 0 / (1 - z 2)) / stereoDenom w = z 0; rw [hst]; field_simp [hden.ne']
  · change 2 * (z 1 / (1 - z 2)) / stereoDenom w = z 1; rw [hst]; field_simp [hden.ne']
  · change ((z 0 / (1 - z 2)) ^ 2 + (z 1 / (1 - z 2)) ^ 2 - 1) / stereoDenom w = z 2
    rw [hw_sq_sum, hst]; field_simp [hden.ne']; ring

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Double Collar-Shear Lift (`p1bStep2_sphere_lift_doubleCollarShear`)**:
Lifts two consecutive `R = 1/2` collar shears `(r₁, φ₁)` and `(r₂, φ₂)` on the complementary
latitude disc `D_lat` (`puncturedSphereFramedMap4D G u₀ R_lat`) to a global `CInfFramedSphere` `G₂`
inside `range G.framing` with full `bijective_fderiv`, identical to `G` on the closed northern cap
`{c_half ≤ (sphereReflectTo u₀ y) 2}` and locally diffeomorphic to `D₂` on `{(sphereReflectTo u₀ y) 2 < c_half}`! -/
theorem p1bStep2_sphere_lift_doubleCollarShear
    {K : Set M} (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (u₀ : SphereS2) {R_lat : ℝ} (hRlat_pos : 0 < R_lat)
    {b_lat : FramedDiskBoundary M K} (D_lat : CInfFramedDisc b_lat)
    (hDlat_ext : D_lat.extMap = puncturedSphereFramedMap4D G u₀ R_lat)
    (hDlat_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_lat.extMap (handleToEuc4 p)) ∘ D_lat.extMap) (handleToEuc4 p)))
    {r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < 1 / 2)
    (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < 1 / 2)
    (φ₁ φ₂ : Euc2 → Euc2) (hφ₁_cd : ContDiff ℝ ∞ φ₁) (hφ₂_cd : ContDiff ℝ ∞ φ₂)
    (hφ₁_supp : ∀ u : Euc2, r₁ < ‖u‖ → φ₁ u = 0)
    (hφ₂_supp : ∀ u : Euc2, r₂ < ‖u‖ → φ₂ u = 0)
    (hφ₁_bd : ∀ u : Euc2, ‖φ₁ u‖ ≤ 1 / 4) (hφ₂_bd : ∀ u : Euc2, ‖φ₂ u‖ ≤ 1 / 4) :
    let D₁ := collarShearDisc D_lat hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hDlat_bij
    let hD₁_bij := collarShearDisc_bijective_fderiv D_lat hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hDlat_bij
    let D₂ := collarShearDisc D₁ hr₂_pos hr₂_lt (by norm_num) φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hD₁_bij
    let c_half : ℝ := (1 - 4 * R_lat ^ 2) / (1 + 4 * R_lat ^ 2)
    let u_of : Euc3 → Euc2 := fun y =>
      let z := sphereReflectTo u₀ y
      R_lat • WithLp.toLp 2 ![z 0 / (1 - z 2), z 1 / (1 - z 2)]
    ∃ G₂ : CInfFramedSphere M K,
      range G₂.framing ⊆ range G.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), ∃ w : ClosedD2, G₂.framing (y, v) = G.framing (y, w)) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G₂.framing (y, v)) ∘ sphereLocalFramedMap4D G₂ y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      (∀ (y : SphereS2) (v : ClosedD2), c_half ≤ (sphereReflectTo u₀ y.1) 2 →
        G₂.framing (y, v) = G.framing (y, v)) ∧
      (∀ y : SphereS2, (sphereReflectTo u₀ y.1) 2 < c_half →
        ∃ u : ClosedD2, u.1 = u_of y.1 ∧ ‖u.1‖ < 1 / 2 ∧ G₂.core y = D₂.core u ∧
          (sphereLocalCoreMap4D G₂ y =ᶠ[𝓝 (sphereLocalCoord4D y)] discCoreMap4D D₂ ∘ (u_of ∘ sphereLocalParam4D y)) ∧
          DifferentiableAt ℝ (u_of ∘ sphereLocalParam4D y) (sphereLocalCoord4D y) ∧
          Function.Bijective (fderiv ℝ (u_of ∘ sphereLocalParam4D y) (sphereLocalCoord4D y))) := by
  intro D₁ hD₁_bij D₂ c_half u_of
  let s₁ : Euc2 → ℝ := collarNormalScaleFactor r₁ (1 / 2)
  let s₂ : Euc2 → ℝ := collarNormalScaleFactor r₂ (1 / 2)
  let s_tot : Euc2 → ℝ := fun u => s₁ u * s₂ u
  let φ_tot : Euc2 → Euc2 := fun u => s₁ u • φ₂ u + φ₁ u
  have hs_tot_cd : ContDiff ℝ ∞ s_tot :=
    (contDiff_collarNormalScaleFactor hr₁_pos hr₁_lt).mul (contDiff_collarNormalScaleFactor hr₂_pos hr₂_lt)
  have hφ_tot_cd : ContDiff ℝ ∞ φ_tot :=
    ((contDiff_collarNormalScaleFactor hr₁_pos hr₁_lt).smul hφ₂_cd).add hφ₁_cd
  have hs_tot_bd (u : Euc2) : (1 / 4 : ℝ) ≤ s_tot u ∧ s_tot u ≤ 1 := by
    have h1 := collarNormalScaleFactor_bounds r₁ (1 / 2) u
    have h2 := collarNormalScaleFactor_bounds r₂ (1 / 2) u
    exact ⟨by dsimp [s_tot, s₁, s₂]; nlinarith, by dsimp [s_tot, s₁, s₂]; nlinarith⟩
  have hst_out (u : Euc2) (hu : (1 / 2 : ℝ) ≤ ‖u‖) : s_tot u = 1 ∧ φ_tot u = 0 := by
    have h1 : s₁ u = 1 := collarNormalScaleFactor_eq_one hr₁_lt hu
    have h2 : s₂ u = 1 := collarNormalScaleFactor_eq_one hr₂_lt hu
    have hp1 := hφ₁_supp u (lt_of_lt_of_le hr₁_lt hu)
    have hp2 := hφ₂_supp u (lt_of_lt_of_le hr₂_lt hu)
    exact ⟨by dsimp [s_tot]; rw [h1, h2, one_mul], by dsimp [φ_tot]; rw [hp1, hp2, smul_zero, add_zero]⟩
  have htot_norm (u v : Euc2) (hv : ‖v‖ ≤ 1) : ‖s_tot u • v + φ_tot u‖ ≤ 1 := by
    have hw : ‖s₂ u • v + φ₂ u‖ ≤ 1 := by
      have h2 := collarNormalScaleFactor_bounds r₂ (1 / 2) u
      by_cases h : r₂ < ‖u‖
      · rw [hφ₂_supp u h, add_zero, norm_smul, Real.norm_of_nonneg (by dsimp [s₂]; linarith)]
        dsimp [s₂]; nlinarith [norm_nonneg v]
      · have h2h : s₂ u = 1 / 2 := collarNormalScaleFactor_eq_half hr₂_lt (not_lt.mp h)
        rw [h2h]
        calc ‖(1 / 2 : ℝ) • v + φ₂ u‖ ≤ ‖(1 / 2 : ℝ) • v‖ + ‖φ₂ u‖ := norm_add_le _ _
          _ ≤ 1 / 2 + 1 / 4 := add_le_add (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith) (hφ₂_bd u)
          _ ≤ 1 := by norm_num
    have heq : s_tot u • v + φ_tot u = s₁ u • (s₂ u • v + φ₂ u) + φ₁ u := by
      dsimp [s_tot, φ_tot]; rw [smul_add, smul_smul]; abel
    rw [heq]
    have h1 := collarNormalScaleFactor_bounds r₁ (1 / 2) u
    by_cases h : r₁ < ‖u‖
    · rw [hφ₁_supp u h, add_zero, norm_smul, Real.norm_of_nonneg (by dsimp [s₁]; linarith)]
      dsimp [s₁]; nlinarith [norm_nonneg (s₂ u • v + φ₂ u)]
    · have h1h : s₁ u = 1 / 2 := collarNormalScaleFactor_eq_half hr₁_lt (not_lt.mp h)
      rw [h1h]
      calc ‖(1 / 2 : ℝ) • (s₂ u • v + φ₂ u) + φ₁ u‖ ≤ ‖(1 / 2 : ℝ) • (s₂ u • v + φ₂ u)‖ + ‖φ₁ u‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 4 := add_le_add (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith) (hφ₁_bd u)
        _ ≤ 1 := by norm_num
  have hD₂_ext_eq (u v : Euc2) :
      D₂.extMap (euc2ProdToEuc4 (u, v)) = D_lat.extMap (euc2ProdToEuc4 (u, s_tot u • v + φ_tot u)) := by
    change D₁.extMap (collarShearMap4D r₂ (1 / 2) φ₂ (euc2ProdToEuc4 (u, v))) = _
    simp only [collarShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    change D_lat.extMap (collarShearMap4D r₁ (1 / 2) φ₁ (euc2ProdToEuc4 (u, s₂ u • v + φ₂ u))) = _
    simp only [collarShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, s_tot, φ_tot, s₁, s₂, smul_add, smul_smul]
    congr 2; abel
  let c_mid : ℝ := (1 - 2 * R_lat ^ 2) / (1 + 2 * R_lat ^ 2)
  let c_hi : ℝ := (1 - R_lat ^ 2) / (1 + R_lat ^ 2)
  let c_cut : ℝ := (c_mid + c_hi) / 2
  have hc_lt1 : c_half < c_mid := by
    dsimp [c_half, c_mid]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hRlat_pos]
  have hc_lt2 : c_mid < c_hi := by
    dsimp [c_mid, c_hi]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hRlat_pos]
  have hc_lt_cut1 : c_mid < c_cut := by dsimp [c_cut]; linarith
  have hc_lt_cut2 : c_cut < c_hi := by dsimp [c_cut]; linarith
  have hc_hi_lt1 : c_hi < 1 := by dsimp [c_hi]; rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hRlat_pos]
  have hz2_cont : Continuous (fun y : Euc3 => (sphereReflectTo u₀ y) 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (continuous_sphereReflectTo u₀)
  have hu_of_cd : ContDiffOn ℝ ∞ u_of {y : Euc3 | (sphereReflectTo u₀ y) 2 < c_hi} := by
    have href : ContDiff ℝ ∞ (sphereReflectTo u₀) := contDiff_sphereReflectTo u₀
    have h0 : ContDiff ℝ ∞ (fun y : Euc3 => (sphereReflectTo u₀ y) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp href
    have h1 : ContDiff ℝ ∞ (fun y : Euc3 => (sphereReflectTo u₀ y) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp href
    have h2 : ContDiff ℝ ∞ (fun y : Euc3 => 1 - (sphereReflectTo u₀ y) 2) :=
      contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp href)
    have hne : ∀ y ∈ {y : Euc3 | (sphereReflectTo u₀ y) 2 < c_hi}, 1 - (sphereReflectTo u₀ y) 2 ≠ 0 :=
      fun y hy => by change (sphereReflectTo u₀ y) 2 < c_hi at hy; linarith
    have hpi : ContDiffOn ℝ ∞ (fun y : Euc3 => fun i : Fin 2 =>
        ![(sphereReflectTo u₀ y) 0 / (1 - (sphereReflectTo u₀ y) 2),
          (sphereReflectTo u₀ y) 1 / (1 - (sphereReflectTo u₀ y) 2)] i)
        {y : Euc3 | (sphereReflectTo u₀ y) 2 < c_hi} :=
      contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact h0.contDiffOn.div h2.contDiffOn hne
        · exact h1.contDiffOn.div h2.contDiffOn hne
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi).const_smul R_lat
  let χ_z : Euc3 → ℝ := fun y => 1 - Real.smoothTransition (((sphereReflectTo u₀ y) 2 - c_mid) / (c_cut - c_mid))
  have hχ_cd : ContDiff ℝ ∞ χ_z :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (contDiff_sphereReflectTo u₀)).sub contDiff_const).div_const _))
  have hχ_Icc (y : Euc3) : 0 ≤ χ_z y ∧ χ_z y ≤ 1 := by
    dsimp [χ_z]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      by linarith [Real.smoothTransition.nonneg (((sphereReflectTo u₀ y) 2 - c_mid) / (c_cut - c_mid))]⟩
  have hχ_one (y : Euc3) (hy : (sphereReflectTo u₀ y) 2 ≤ c_mid) : χ_z y = 1 := by
    dsimp [χ_z]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  have hχ_zero (y : Euc3) (hy : c_cut ≤ (sphereReflectTo u₀ y) 2) : χ_z y = 0 := by
    dsimp [χ_z]; rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), sub_self]
  let s_sph : Euc3 → ℝ := fun y => if (sphereReflectTo u₀ y) 2 < c_hi then 1 - χ_z y * (1 - s_tot (u_of y)) else 1
  let φ_sph : Euc3 → Euc2 := fun y => if (sphereReflectTo u₀ y) 2 < c_hi then χ_z y • φ_tot (u_of y) else 0
  have hs_sph_cd : ContDiff ℝ ∞ s_sph := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : (sphereReflectTo u₀ y) 2 < c_hi
    · have hO : IsOpen {x : Euc3 | (sphereReflectTo u₀ x) 2 < c_hi} := isOpen_lt hz2_cont continuous_const
      have hcd : ContDiffOn ℝ ∞ (fun x => 1 - χ_z x * (1 - s_tot (u_of x))) {x : Euc3 | (sphereReflectTo u₀ x) 2 < c_hi} :=
        contDiffOn_const.sub (hχ_cd.contDiffOn.mul (contDiffOn_const.sub (hs_tot_cd.comp_contDiffOn hu_of_cd)))
      exact (hcd.contDiffAt (hO.mem_nhds hy)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hy) fun x hx => by
          have hx' : (sphereReflectTo u₀ x) 2 < c_hi := hx
          dsimp only [s_sph]; simp only [hx', ↓reduceIte])
    · have hy_gt : c_cut < (sphereReflectTo u₀ y) 2 := by linarith [not_lt.mp hy]
      have hO : IsOpen {x : Euc3 | c_cut < (sphereReflectTo u₀ x) 2} := isOpen_lt continuous_const hz2_cont
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hy_gt) fun x hx => by
        dsimp only [s_sph]; split_ifs
        · rw [hχ_zero x (le_of_lt hx), zero_mul, sub_zero]
        · rfl)
  have hφ_sph_cd : ContDiff ℝ ∞ φ_sph := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : (sphereReflectTo u₀ y) 2 < c_hi
    · have hO : IsOpen {x : Euc3 | (sphereReflectTo u₀ x) 2 < c_hi} := isOpen_lt hz2_cont continuous_const
      have hcd : ContDiffOn ℝ ∞ (fun x => χ_z x • φ_tot (u_of x)) {x : Euc3 | (sphereReflectTo u₀ x) 2 < c_hi} :=
        hχ_cd.contDiffOn.smul (hφ_tot_cd.comp_contDiffOn hu_of_cd)
      exact (hcd.contDiffAt (hO.mem_nhds hy)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hy) fun x hx => by
          have hx' : (sphereReflectTo u₀ x) 2 < c_hi := hx
          dsimp only [φ_sph]; simp only [hx', ↓reduceIte])
    · have hy_gt : c_cut < (sphereReflectTo u₀ y) 2 := by linarith [not_lt.mp hy]
      have hO : IsOpen {x : Euc3 | c_cut < (sphereReflectTo u₀ x) 2} := isOpen_lt continuous_const hz2_cont
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hy_gt) fun x hx => by
        dsimp only [φ_sph]; split_ifs
        · rw [hχ_zero x (le_of_lt hx), zero_smul]
        · rfl)
  have hs_sph_ge (y : Euc3) : (1 / 4 : ℝ) ≤ s_sph y := by
    dsimp [s_sph]; split_ifs
    · have := hχ_Icc y; have := hs_tot_bd (u_of y); nlinarith
    · norm_num
  have hu_of_S2 (y : SphereS2) (hy : (sphereReflectTo u₀ y.1) 2 < 1) :
      sphereReflectTo u₀ (sphereS2HemisphereMinus (R_lat⁻¹ • u_of y.1)) = y.1 ∧
      ‖u_of y.1‖ ^ 2 = R_lat ^ 2 * ((1 + (sphereReflectTo u₀ y.1) 2) / (1 - (sphereReflectTo u₀ y.1) 2)) := by
    have hz1 : ‖sphereReflectTo u₀ y.1‖ = 1 := by
      rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp y.2]
    obtain ⟨hinv, hnsq⟩ := p1bStep2_hemisphereMinus_inv_on_S2 hz1 hy
    have hsm : R_lat⁻¹ • u_of y.1 = WithLp.toLp 2 ![(sphereReflectTo u₀ y.1) 0 / (1 - (sphereReflectTo u₀ y.1) 2),
        (sphereReflectTo u₀ y.1) 1 / (1 - (sphereReflectTo u₀ y.1) 2)] := by
      dsimp [u_of]; rw [smul_smul, inv_mul_cancel₀ hRlat_pos.ne', one_smul]
    refine ⟨by rw [hsm, hinv, sphereReflectTo_involutive], ?_⟩
    have hnorm : R_lat * ‖R_lat⁻¹ • u_of y.1‖ = ‖u_of y.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRlat_pos.le), ← mul_assoc, mul_inv_cancel₀ hRlat_pos.ne', one_mul]
    rw [← hnorm, mul_pow, hsm, hnsq]
  have hsφ_on_cap (y : SphereS2) (hy : c_half ≤ (sphereReflectTo u₀ y.1) 2) :
      s_sph y.1 = 1 ∧ φ_sph y.1 = 0 := by
    dsimp [s_sph, φ_sph]; split_ifs with hlt
    · have hlt1 : (sphereReflectTo u₀ y.1) 2 < 1 := lt_trans hlt hc_hi_lt1
      have hsq := (hu_of_S2 y hlt1).2
      have hge14 : (1 / 4 : ℝ) ≤ ‖u_of y.1‖ ^ 2 := by
        rw [hsq]
        have hden : 0 < 1 - (sphereReflectTo u₀ y.1) 2 := sub_pos.mpr hlt1
        have hc' : 1 - 4 * R_lat ^ 2 ≤ (sphereReflectTo u₀ y.1) 2 * (1 + 4 * R_lat ^ 2) :=
          (div_le_iff₀ (by positivity)).mp hy
        rw [mul_div_assoc', le_div_iff₀ hden]; nlinarith
      obtain ⟨hs1, hp0⟩ := hst_out (u_of y.1) (by nlinarith [norm_nonneg (u_of y.1)])
      rw [hs1, hp0]; simp
    · exact ⟨rfl, rfl⟩
  have hsφ_below_half (y : SphereS2) (hy : (sphereReflectTo u₀ y.1) 2 < c_half) :
      s_sph y.1 = s_tot (u_of y.1) ∧ φ_sph y.1 = φ_tot (u_of y.1) ∧ ‖u_of y.1‖ < 1 / 2 := by
    have hlt_hi : (sphereReflectTo u₀ y.1) 2 < c_hi := lt_trans hy (lt_trans hc_lt1 hc_lt2)
    have hle_mid : (sphereReflectTo u₀ y.1) 2 ≤ c_mid := (lt_trans hy hc_lt1).le
    have hsq := (hu_of_S2 y (lt_trans hlt_hi hc_hi_lt1)).2
    have hlt14 : ‖u_of y.1‖ ^ 2 < 1 / 4 := by
      rw [hsq]
      have hden : 0 < 1 - (sphereReflectTo u₀ y.1) 2 := sub_pos.mpr (lt_trans hlt_hi hc_hi_lt1)
      have hc' : (sphereReflectTo u₀ y.1) 2 * (1 + 4 * R_lat ^ 2) < 1 - 4 * R_lat ^ 2 :=
        (lt_div_iff₀ (by positivity)).mp hy
      rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    refine ⟨by simp [s_sph, hlt_hi, hχ_one y.1 hle_mid], by simp [φ_sph, hlt_hi, hχ_one y.1 hle_mid],
      by nlinarith [norm_nonneg (u_of y.1)]⟩
  have hsφ_mem (y : SphereS2) (v : ClosedD2) : s_sph y.1 • v.1 + φ_sph y.1 ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff]
    by_cases hy : c_half ≤ (sphereReflectTo u₀ y.1) 2
    · obtain ⟨hs1, hp0⟩ := hsφ_on_cap y hy; rw [hs1, hp0, one_smul, add_zero]; exact mem_closedBall_zero_iff.mp v.2
    · obtain ⟨hs, hp, _⟩ := hsφ_below_half y (not_le.mp hy)
      rw [hs, hp]; exact htot_norm (u_of y.1) v.1 (mem_closedBall_zero_iff.mp v.2)
  let E₂ : Euc 3 × Euc 2 → M := fun p => G.extMap (p.1, s_sph p.1 • p.2 + φ_sph p.1)
  have hE₂_cd : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ E₂ :=
    G.contMDiff_extMap.comp (contDiff_fst.prodMk
      (((hs_sph_cd.comp contDiff_fst).smul contDiff_snd).add (hφ_sph_cd.comp contDiff_fst))).contMDiff
  let fr₂ : C(SphereS2 × ClosedD2, M) := ⟨fun p => E₂ (p.1.1, p.2.1),
    hE₂_cd.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hfr₂_eq (y : SphereS2) (v : ClosedD2) :
      fr₂ (y, v) = G.framing (y, ⟨s_sph y.1 • v.1 + φ_sph y.1, hsφ_mem y v⟩) :=
    G.extMap_eq y ⟨s_sph y.1 • v.1 + φ_sph y.1, hsφ_mem y v⟩
  let G₂ : CInfFramedSphere M K := {
    framing := fr₂
    disjoint_K := G.disjoint_K.mono_left (by rintro _ ⟨⟨y, v⟩, rfl⟩; rw [hfr₂_eq]; exact mem_range_self _)
    locally_injective := fun p => by
      let ψ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨s_sph q.1.1 • q.2.1 + φ_sph q.1.1, hsφ_mem q.1 q.2⟩)
      have hψ_cont : Continuous ψ := continuous_fst.prodMk (Continuous.subtype_mk
        (((hs_sph_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).add
          (hφ_sph_cd.continuous.comp (continuous_subtype_val.comp continuous_fst))) _)
      have hψ_inj : Injective ψ := fun q₁ q₂ hEq => by
        have hx : q₁.1 = q₂.1 := by simpa [ψ] using congrArg Prod.fst hEq
        have hv : s_sph q₁.1.1 • q₁.2.1 + φ_sph q₁.1.1 = s_sph q₂.1.1 • q₂.2.1 + φ_sph q₂.1.1 :=
          congrArg (fun r : SphereS2 × ClosedD2 => r.2.1) hEq
        rw [hx] at hv
        exact Prod.ext hx (Subtype.ext (smul_right_injective Euc2 (by linarith [hs_sph_ge q₂.1.1]) (add_right_cancel hv)))
      obtain ⟨V, hV, hVinj⟩ := G.locally_injective (ψ p)
      exact ⟨ψ ⁻¹' V, hψ_cont.continuousAt.preimage_mem_nhds hV, fun q₁ hq₁ q₂ hq₂ hEq =>
        hψ_inj (hVinj hq₁ hq₂ (by rwa [← hfr₂_eq, ← hfr₂_eq]))⟩
    extMap := E₂
    contMDiff_extMap := hE₂_cd
    extMap_eq := fun _ _ => rfl }
  have hpar_at (y : SphereS2) : sphereLocalParam4D y (sphereLocalCoord4D y) = y.1 := by
    unfold sphereLocalParam4D sphereLocalCoord4D; split_ifs with h
    · exact sphereS2HemispherePlus_uPlus (by linarith)
    · exact sphereS2HemisphereMinusOriented_uMinus (by linarith [not_le.mp h])
  have hpar_cd (y : SphereS2) : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  refine ⟨G₂, by rintro _ ⟨⟨y, v⟩, rfl⟩; rw [hfr₂_eq]; exact mem_range_self _,
    fun y v => ⟨⟨s_sph y.1 • v.1 + φ_sph y.1, hsφ_mem y v⟩, hfr₂_eq y v⟩, ?_, ?_, ?_⟩
  · intro y v
    let p_sh : ClosedD2 := ⟨s_sph y.1 • v.1 + φ_sph y.1, hsφ_mem y v⟩
    let loc_s : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s_sph (sphereLocalParam4D y (euc4ToEuc2Prod z).1) • (euc4ToEuc2Prod z).2 +
        φ_sph (sphereLocalParam4D y (euc4ToEuc2Prod z).1))
    let loc_s_inv : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (s_sph (sphereLocalParam4D y (euc4ToEuc2Prod z).1))⁻¹ •
        ((euc4ToEuc2Prod z).2 - φ_sph (sphereLocalParam4D y (euc4ToEuc2Prod z).1)))
    have hls_cd : ContDiff ℝ ∞ loc_s :=
      euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
        (((hs_sph_cd.comp ((hpar_cd y).comp euc4FstCLM.contDiff)).smul euc4SndCLM.contDiff).add
          (hφ_sph_cd.comp ((hpar_cd y).comp euc4FstCLM.contDiff))))
    have hlsi_cd : ContDiff ℝ ∞ loc_s_inv :=
      euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
        (((hs_sph_cd.comp ((hpar_cd y).comp euc4FstCLM.contDiff)).inv fun z => by
          dsimp only [Function.comp_apply]; linarith [hs_sph_ge (sphereLocalParam4D y (euc4FstCLM z))]).smul
          (euc4SndCLM.contDiff.sub (hφ_sph_cd.comp ((hpar_cd y).comp euc4FstCLM.contDiff)))))
    have hls_linv (z : Euc4) : loc_s_inv (loc_s z) = z := by
      have hne : s_sph (sphereLocalParam4D y (euc4ToEuc2Prod z).1) ≠ 0 := by linarith [hs_sph_ge (sphereLocalParam4D y (euc4ToEuc2Prod z).1)]
      dsimp [loc_s, loc_s_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hls_rinv (z : Euc4) : loc_s (loc_s_inv z) = z := by
      have hne : s_sph (sphereLocalParam4D y (euc4ToEuc2Prod z).1) ≠ 0 := by linarith [hs_sph_ge (sphereLocalParam4D y (euc4ToEuc2Prod z).1)]
      dsimp [loc_s, loc_s_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_add_cancel]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hls_bij (z : Euc4) : Function.Bijective (fderiv ℝ loc_s z) := by
      have h1 := fderiv_comp z (hlsi_cd.differentiable (by simp) (loc_s z)) (hls_cd.differentiable (by simp) z)
      have h2 := fderiv_comp (loc_s z) (hls_cd.differentiable (by simp) (loc_s_inv (loc_s z))) (hlsi_cd.differentiable (by simp) (loc_s z))
      rw [show loc_s_inv ∘ loc_s = id from funext hls_linv, fderiv_id] at h1
      rw [show loc_s ∘ loc_s_inv = id from funext hls_rinv, fderiv_id] at h2
      refine ⟨fun a b hab => ?_, fun w => ⟨fderiv ℝ loc_s_inv (loc_s z) w, ?_⟩⟩
      · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb; rw [ha, hb, hab]
      · have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) h2
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hls_linv] at hw; exact hw.symm
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)
    have hcomp_eq : sphereLocalFramedMap4D G₂ y = sphereLocalFramedMap4D G y ∘ loc_s := by
      funext z; simp [sphereLocalFramedMap4D, G₂, E₂, loc_s, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hloc_z₀ : loc_s z₀ = euc2ProdToEuc4 (sphereLocalCoord4D y, p_sh.1) := by
      simp [loc_s, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hpar_at y, p_sh]
    have hG_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D G y) :=
      G.contMDiff_extMap.comp (((hpar_cd y).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
    have hval : sphereLocalFramedMap4D G y (loc_s z₀) = G.framing (y, p_sh) := by
      change G.extMap (sphereLocalParam4D y (euc4ToEuc2Prod (loc_s z₀)).1, (euc4ToEuc2Prod (loc_s z₀)).2) = _
      rw [hloc_z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hpar_at y]; exact G.extMap_eq y p_sh
    have hG_diff : DifferentiableAt ℝ (chartAt Euc4 (G.framing (y, p_sh)) ∘ sphereLocalFramedMap4D G y) (loc_s z₀) := by
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (G.framing (y, p_sh)) ∘ sphereLocalFramedMap4D G y) (loc_s z₀) :=
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 _))).comp _
          hG_sm.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hfr_eq' : G₂.framing (y, v) = G.framing (y, p_sh) := hfr₂_eq y v
    rw [hfr_eq', hcomp_eq]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G.framing (y, p_sh)) ∘ sphereLocalFramedMap4D G y) ∘ loc_s) z₀)
    rw [fderiv_comp z₀ hG_diff (hls_cd.differentiable (by simp) z₀), hloc_z₀]
    exact (hG_bij y p_sh).comp (hls_bij z₀)
  · intro y v hy
    obtain ⟨hs1, hp0⟩ := hsφ_on_cap y hy
    rw [hfr₂_eq]; congr 1; exact Prod.ext rfl (Subtype.ext (by change s_sph y.1 • v.1 + φ_sph y.1 = v.1; rw [hs1, hp0, one_smul, add_zero]))
  · intro y hy
    obtain ⟨hs, hp, hlt12⟩ := hsφ_below_half y hy
    let u : ClosedD2 := ⟨u_of y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hcore : G₂.core y = D₂.core u := by
      change G₂.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) = D₂.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← D₂.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩), handleToEuc4, hD₂_ext_eq u.1 0, hDlat_ext]
      unfold puncturedSphereFramedMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change G.extMap (y.1, s_sph y.1 • 0 + φ_sph y.1) =
        G.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus (R_lat⁻¹ • u_of y.1)), s_tot (u_of y.1) • 0 + φ_tot (u_of y.1))
      rw [(hu_of_S2 y (lt_trans hy (lt_trans hc_lt1 (lt_trans hc_lt2 hc_hi_lt1)))).1, hs, hp]
    have hpar_S2 (t : Euc2) : sphereLocalParam4D y t ∈ SphereS2 := by
      unfold sphereLocalParam4D; split_ifs; exact sphereS2HemispherePlus_mem_sphere t; exact sphereS2HemisphereMinusOriented_mem_sphere t
    have hev : sphereLocalCoreMap4D G₂ y =ᶠ[𝓝 (sphereLocalCoord4D y)] discCoreMap4D D₂ ∘ (u_of ∘ sphereLocalParam4D y) := by
      have hO : IsOpen {t : Euc2 | (sphereReflectTo u₀ (sphereLocalParam4D y t)) 2 < c_half} :=
        isOpen_lt (hz2_cont.comp (hpar_cd y).continuous) continuous_const
      filter_upwards [hO.mem_nhds (by change (sphereReflectTo u₀ (sphereLocalParam4D y (sphereLocalCoord4D y))) 2 < c_half; rw [hpar_at y]; exact hy)] with t ht
      let yt : SphereS2 := ⟨sphereLocalParam4D y t, hpar_S2 t⟩; obtain ⟨hst, hpt, _⟩ := hsφ_below_half yt ht
      change G.extMap (yt.1, s_sph yt.1 • 0 + φ_sph yt.1) = D₂.extMap (euc2ProdToEuc4 (u_of yt.1, 0))
      rw [hD₂_ext_eq (u_of yt.1) 0, hDlat_ext]; unfold puncturedSphereFramedMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change _ = G.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus (R_lat⁻¹ • u_of yt.1)), s_tot (u_of yt.1) • 0 + φ_tot (u_of yt.1))
      rw [(hu_of_S2 yt (lt_trans ht (lt_trans hc_lt1 (lt_trans hc_lt2 hc_hi_lt1)))).1, hst, hpt]
    have hu_par_diff : DifferentiableAt ℝ (u_of ∘ sphereLocalParam4D y) (sphereLocalCoord4D y) :=
      ((hu_of_cd.contDiffAt ((isOpen_lt hz2_cont continuous_const).mem_nhds
        (by rw [hpar_at y]; exact lt_trans hy (lt_trans hc_lt1 hc_lt2)))).comp _ (hpar_cd y).contDiffAt).differentiableAt (by simp)
    let ψ_u : Euc2 → Euc3 := fun v => sphereReflectTo u₀ (sphereS2HemisphereMinus (R_lat⁻¹ • v))
    let qy : SphereS2 := ⟨ψ_u (u_of y.1), sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
    have hqy_eq : qy = y := Subtype.ext (hu_of_S2 y (lt_trans hy (lt_trans hc_lt1 (lt_trans hc_lt2 hc_hi_lt1)))).1
    let g_inv : Euc2 → Euc2 := fun v =>
      if 0 ≤ qy.1 2 then WithLp.toLp 2 ![ψ_u v 0 / (1 + ψ_u v 2), ψ_u v 1 / (1 + ψ_u v 2)]
      else WithLp.toLp 2 ![ψ_u v 0 / (1 - ψ_u v 2), -(ψ_u v 1 / (1 - ψ_u v 2))]
    have hcoord := sphereHemisphereMinus_bijective_coord u₀ false 0 (c := R_lat⁻¹) (inv_pos.mpr hRlat_pos) (u_of y.1)
    have hh : g_inv (u_of y.1) = sphereLocalCoord4D qy ∧ ContDiffAt ℝ ∞ g_inv (u_of y.1) ∧
        Function.Bijective (fderiv ℝ g_inv (u_of y.1)) ∧ ∀ᶠ v in 𝓝 (u_of y.1), sphereLocalParam4D qy (g_inv v) = ψ_u v := by
      simp [flipEuc2] at hcoord; exact hcoord
    obtain ⟨hh_at, hh_cd, _, hh_ev⟩ := hh; rw [hqy_eq] at hh_at hh_ev
    have hcomp_id : (u_of ∘ sphereLocalParam4D y) ∘ g_inv =ᶠ[𝓝 (u_of y.1)] id := by
      filter_upwards [hh_ev] with v hv
      change u_of (sphereLocalParam4D y (g_inv v)) = v; rw [hv]
      have href := sphereReflectTo_involutive u₀ (sphereS2HemisphereMinus (R_lat⁻¹ • v))
      dsimp only [u_of]; rw [href]
      have hst : 0 < stereoDenom (R_lat⁻¹ • v) := stereoDenom_pos _
      have h1z : 1 - (sphereS2HemisphereMinus (R_lat⁻¹ • v)) 2 = 2 / stereoDenom (R_lat⁻¹ • v) := by
        change 1 - ((R_lat⁻¹ * v 0) ^ 2 + (R_lat⁻¹ * v 1) ^ 2 - 1) / stereoDenom (R_lat⁻¹ • v) = 2 / stereoDenom (R_lat⁻¹ • v)
        unfold stereoDenom; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hst.ne']; ring
      ext i; fin_cases i
      · change R_lat * (2 * (R_lat⁻¹ * v 0) / stereoDenom (R_lat⁻¹ • v) / (1 - (sphereS2HemisphereMinus (R_lat⁻¹ • v)) 2)) = v 0
        rw [h1z]; field_simp [hRlat_pos.ne', hst.ne']
      · change R_lat * (2 * (R_lat⁻¹ * v 1) / stereoDenom (R_lat⁻¹ • v) / (1 - (sphereS2HemisphereMinus (R_lat⁻¹ • v)) 2)) = v 1
        rw [h1z]; field_simp [hRlat_pos.ne', hst.ne']
    have hfd_comp := fderiv_comp (u_of y.1) (hh_at.symm ▸ hu_par_diff) (hh_cd.differentiableAt (by simp))
    rw [hcomp_id.fderiv_eq, fderiv_id, hh_at] at hfd_comp
    have hsurj : Surjective (fderiv ℝ (u_of ∘ sphereLocalParam4D y) (sphereLocalCoord4D y)) := fun w =>
      ⟨fderiv ℝ g_inv (u_of y.1) w, by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
          (congrArg (fun L : Euc2 →L[ℝ] Euc2 => L w) hfd_comp).symm⟩
    exact ⟨u, rfl, hlt12, hcore, hev, hu_par_diff, ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩⟩
end DoubleCollarShearLift
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_sphere_eliminate_bad_self_dp_rel_cap
#print axioms Poincare4DModern.Core.p1bStep2_sphere_lift_doubleCollarShear
