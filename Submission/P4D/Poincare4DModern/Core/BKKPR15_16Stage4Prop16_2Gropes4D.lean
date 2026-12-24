import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4SmoothGropeAndDual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Proposition 16.2: smooth attachment and meridian closure

The geometric inputs here correspond to the tubing in BKKPR, Proposition 16.2,
Figures 16.7 and 16.12, and the dual sphere construction in Figures 16.9 and 16.13.
See Politarczyk, Powell and Ray, *From Immersed Discs to Capped Gropes*,
OUP (2021), pp. 233–237, DOI 10.1093/oso/9780198841319.003.0016.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Local

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K K_ext : Set M} {b : FramedDiskBoundary M K}

/-- The image of the open punctured base in normalized stage coordinates. -/
def SmoothModelSurfaceStage4D.openPuncturedBase (S : SmoothModelSurfaceStage4D b) : Set M :=
  S.baseMap '' (handleToEuc4 '' (handleInterior ∩
    {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖}))

/-- The base contains a fixed meridian parameter disc of radius 1/32, centered at
`(0, 1/8)`. All canonical punctures lie on the horizontal axis. -/
theorem exists_model_meridian_parameters (g : ℕ) (hg : 1 ≤ g) :
    ∃ u : ClosedD2, ∃ ρ : ℝ, 0 < ρ ∧ ‖(u : Euc2)‖ + ρ < 1 / 4 ∧
      (∀ j : Fin g, punctureRadius g + ρ < ‖(u : Euc2) - punctureCenter g j‖) := by
  let c : Euc2 := WithLp.toLp 2 ![(0 : ℝ), 1 / 8]
  have hc : ‖c‖ = 1 / 8 := by
    have hsq : ‖c‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [c]
    nlinarith [norm_nonneg c]
  have hrad : punctureRadius g ≤ 1 / 16 := by
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    unfold punctureRadius
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨⟨c, mem_closedBall_zero_iff.mpr (by rw [hc]; norm_num)⟩, 1 / 32,
    by norm_num, by change ‖c‖ + 1 / 32 < 1 / 4; rw [hc]; norm_num, ?_⟩
  intro j
  have hv : |(c - punctureCenter g j) 1| ≤ ‖c - punctureCenter g j‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (c - punctureCenter g j) (1 : Fin 2)
  have hdist : 1 / 8 ≤ ‖c - punctureCenter g j‖ := by
    norm_num [c, punctureCenter] at hv ⊢
    exact hv
  change punctureRadius g + 1 / 32 < ‖c - punctureCenter g j‖
  linarith

set_option maxHeartbeats 500000 in
/-- The meridian's product patch exists in every model stage before any closing
construction. The first parameter is normal to the stage's core in base coordinates. -/
theorem SmoothModelSurfaceStage4D.exists_meridian_patch (S : SmoothModelSurfaceStage4D b) :
    ∃ (u : ClosedD2) (ρ : ℝ)
      (patch : Euc4 → M),
      0 < ρ ∧ ‖(u : Euc2)‖ + ρ < 1 / 4 ∧
      (∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus + ρ <
          ‖(u : Euc2) - punctureCenter S.toThickened.genus j‖) ∧
      (∀ a v : ClosedD2,
        patch (euc2ProdToEuc4 (a.1, v.1)) =
          S.baseMap (euc2ProdToEuc4 (u.1 + ρ • v.1, a.1))) ∧
      (∃ U : Set Euc4, IsOpen U ∧ Set.range handleToEuc4 ⊆ U ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ patch U) ∧
      Set.InjOn patch (Set.range handleToEuc4) ∧
      patch '' Set.range handleToEuc4 ⊆ S.toThickened.thickening := by
  obtain ⟨u, ρ, hρ, hu, hPuncture⟩ := exists_model_meridian_parameters _ S.genus_pos
  let L : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (u.1 + ρ • (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
  have hL : Injective L := by
    intro x y hxy
    have hp := congrArg euc4ToEuc2Prod hxy
    simp only [L, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
    have h₂ : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 :=
      smul_right_injective Euc2 hρ.ne' (add_left_cancel hp.1)
    simpa only [euc2ProdToEuc4_euc4ToEuc2Prod] using
      congrArg euc2ProdToEuc4 (Prod.ext hp.2 h₂)
  have hmem : ∀ z ∈ Set.range handleToEuc4,
      L z ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    rintro _ ⟨⟨a, v⟩, rfl⟩
    have hv : ‖ρ • (v : Euc2)‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp v.2)
    have hu' : ‖u.1 + ρ • v.1‖ ≤ 1 := by
      linarith only [norm_add_le u.1 (ρ • v.1), hv, hu]
    let p : StandardHandle := (⟨u.1 + ρ • v.1, mem_closedBall_zero_iff.mpr hu'⟩, a)
    refine ⟨p, ?_, ?_⟩
    · intro j
      change punctureRadius S.toThickened.genus ≤
        ‖u.1 + ρ • v.1 - punctureCenter S.toThickened.genus j‖
      have htri := norm_sub_le (u.1 + ρ • v.1 - punctureCenter S.toThickened.genus j) (ρ • v.1)
      rw [show u.1 + ρ • v.1 - punctureCenter S.toThickened.genus j - ρ • v.1 =
        u.1 - punctureCenter S.toThickened.genus j by abel] at htri
      linarith only [htri, hv, hPuncture j]
    · change euc2ProdToEuc4 (u.1 + ρ • v.1, a.1) =
        L (euc2ProdToEuc4 (a.1, v.1))
      simp only [L, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hL_sm : ContDiff ℝ ∞ L :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add (euc4SndCLM.contDiff.const_smul ρ)).prodMk euc4FstCLM.contDiff)
  have hU : Set.range handleToEuc4 ⊆ L ⁻¹' S.baseOpenDom :=
    fun z hz => S.base_subset_dom (hmem z hz)
  refine ⟨u, ρ, S.baseMap ∘ L, hρ, hu, hPuncture,
    fun a v => by simp only [Function.comp_apply, L, euc4ToEuc2Prod_euc2ProdToEuc4],
    ⟨_, S.isOpen_baseOpenDom.preimage hL_sm.continuous, hU,
      S.contMDiffOn_baseMap.comp hL_sm.contMDiff.contMDiffOn (fun _ hz => hz)⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hL (S.injOn_base (hmem _ hx) (hmem _ hy) hxy)
  · rintro _ ⟨z, hz, rfl⟩
    rw [S.thickening_eq]
    exact Or.inl ⟨L z, hmem _ hz, rfl⟩

/-- An injective core has an empty self-double-point set. -/
theorem stage4_finite_doublePoints_of_injective_core
    (C : CInfFramedDisc b) (hC : Injective C.core) : C.doublePoints.Finite := by
  exact Set.finite_empty.subset (by
    rintro ⟨x, y⟩ h
    exact (h.1 (hC h.2)).elim)

/-- The remaining input to the meridian-sphere constructor is a smooth framed extension of the
meridian patch across the closing cap. The last field concerns its entire framing. -/
structure Stage1MeridianClosure (S : SmoothModelSurfaceStage4D b) (body : Set M)
    (K_ext : Set M) where
  center : ClosedD2
  radius : ℝ
  radius_pos : 0 < radius
  center_small : ‖(center : Euc2)‖ + radius < 1 / 4
  puncture_clearance : ∀ j : Fin S.toThickened.genus,
    punctureRadius S.toThickened.genus + radius < ‖(center : Euc2) - punctureCenter S.toThickened.genus j‖
  map : Euc 3 × Euc2 → M
  smooth : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ map
  regular : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (map (x.1, v.1)) ∘ fun z : Euc4 =>
      map (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  locally_injective : ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p,
    Set.InjOn (fun q : SphereS2 × ClosedD2 => map (q.1.1, q.2.1)) U
  avoids : Disjoint (Set.range (fun q : SphereS2 × ClosedD2 => map (q.1.1, q.2.1))) K_ext
  meridian : ∀ (u v : ClosedD2) (hmem : center.1 + radius • v.1 ∈ ClosedD2),
    map (sphereS2HemispherePlus (radius • u.1), v.1) =
      S.baseMap (handleToEuc4 (⟨center.1 + radius • v.1, hmem⟩, u))
  closing : Disjoint
    ((fun q : SphereS2 × ClosedD2 => map (q.1.1, q.2.1)) '' {p : SphereS2 × ClosedD2 |
      p.1.1 ∉ (fun u : ClosedD2 => sphereS2HemispherePlus (radius • u.1)) '' Set.univ}) body

/-- The smooth closing map produces the exact sphere framing used in the geometric estimates. -/
theorem Stage1MeridianClosure.exists_sphere
    (G : SmoothModelGrope4D b 2) (hG : G.HasFiniteTopCapDoublePoints)
    (C : Stage1MeridianClosure G.stage G.bodyCarrier K_ext) :
    ∃ S : CInfFramedSphere M K_ext,
      IsTransverseFramedSphereToStage1 (G.toSmoothModelHeight2Grope4D hG) S ∧
      Set.range S.framing = Set.range (fun q : SphereS2 × ClosedD2 => C.map (q.1.1, q.2.1)) := by
  obtain ⟨S, hS, hTrans⟩ := exists_transverse_framed_sphere_of_meridian_cap
    (G.toSmoothModelHeight2Grope4D hG) C.center C.radius C.radius_pos C.center_small
    C.puncture_clearance C.map C.smooth C.regular C.locally_injective C.avoids C.meridian
    (by simpa only [SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier] using C.closing)
  exact ⟨S, hTrans, congrArg Set.range (funext fun q => (S.extMap_eq q.1 q.2).symm.trans
    (congrFun hS (q.1.1, q.2.1)))⟩

/-- The smooth height-two attachment data on the framed A and B basis regions of a fixed first
stage. Each branch is a height-one capped grope. -/
structure Stage2BasisAttachments (S : SmoothModelSurfaceStage4D b) where
  A : ∀ j : Fin S.toThickened.genus, SmoothModelGrope4D (S.toThickened.basisA j) 1
  B : ∀ j : Fin S.toThickened.genus, SmoothModelGrope4D (S.toThickened.basisB j) 1
  seamA : ∀ j, (A j).bodyCarrier ∩ S.toThickened.thickening = Set.range (S.toThickened.basisA j).map
  seamB : ∀ j, (B j).bodyCarrier ∩ S.toThickened.thickening = Set.range (S.toThickened.basisB j).map
  branchBodiesDisjoint :
    Pairwise fun (i j : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) =>
      Disjoint (Sum.elim (fun l => (A l).bodyCarrier) (fun l => (B l).bodyCarrier) i)
        (Sum.elim (fun l => (A l).bodyCarrier) (fun l => (B l).bodyCarrier) j)
  openCapsAvoidBody : ∀ i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
    Disjoint (Sum.elim (fun l => (A l).openCapsCarrier) (fun l => (B l).openCapsCarrier) i)
      (S.toThickened.thickening ∪ (⋃ l, (A l).bodyCarrier) ∪ (⋃ l, (B l).bodyCarrier))
  finiteAA : ∀ j l, ((A j).childA l).disc.doublePoints.Finite
  finiteAB : ∀ j l, ((A j).childB l).disc.doublePoints.Finite
  finiteBA : ∀ j l, ((B j).childA l).disc.doublePoints.Finite
  finiteBB : ∀ j l, ((B j).childB l).disc.doublePoints.Finite

/-- Attach the two families on their full framed seams. -/
def Stage2BasisAttachments.grope {S : SmoothModelSurfaceStage4D b}
    (A : Stage2BasisAttachments S) : SmoothModelGrope4D b 2 where
  stage := S
  childA := A.A
  childB := A.B
  childA_inter_stage := A.seamA
  childB_inter_stage := A.seamB
  child_body_pw := A.branchBodiesDisjoint
  child_openCaps_disj_body := A.openCapsAvoidBody

theorem Stage2BasisAttachments.finiteTopCapDoublePoints {S : SmoothModelSurfaceStage4D b}
    (A : Stage2BasisAttachments S) : A.grope.HasFiniteTopCapDoublePoints :=
  ⟨A.finiteAA, A.finiteAB, A.finiteBA, A.finiteBB⟩

private theorem cap_framing_subset_open_union_boundary (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆ SmoothModelGrope4D.openCapsCarrier (h := 0) C ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact Or.inl ⟨p, hp, rfl⟩
  · have hle := mem_closedBall_zero_iff.mp p.1.2
    have hge : 1 ≤ ‖(p.1 : Euc2)‖ := le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h)
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr (le_antisymm hle hge)⟩
    exact Or.inr ⟨q, (C.disc.agrees_boundary q).symm⟩

private theorem caps_subset_openCaps_union_body (n : ℕ) :
    ∀ {b' : FramedDiskBoundary M K} (G : SmoothModelGrope4D b' n),
      G.capsCarrier ⊆ G.openCapsCarrier ∪ G.bodyCarrier := by
  induction n with
  | zero => exact fun G => cap_framing_subset_open_union_boundary G
  | succ n ih =>
    intro b' G
    change (⋃ j, SmoothModelGrope4D.capsCarrier (G.childA j)) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (G.childB j)) ⊆
      ((⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childA j)) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childB j))) ∪
      (G.stage.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)))
    refine union_subset (iUnion_subset fun j => (ih (G.childA j)).trans ?_)
      (iUnion_subset fun j => (ih (G.childB j)).trans ?_)
    · intro x hx
      rcases hx with hOpen | hBody
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, hOpen⟩))
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hBody⟩)))
    · intro x hx
      rcases hx with hOpen | hBody
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hOpen⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hBody⟩))

/-- The full cap carrier lies in the body together with the open cap carrier. -/
theorem stage4_grope_carrier_subset_body_union_openCaps (G : SmoothModelGrope4D b 2) :
    G.carrier ⊆ G.bodyCarrier ∪ G.openCapsCarrier :=
  union_subset subset_union_left ((caps_subset_openCaps_union_body 2 G).trans (by rw [union_comm]))

/-- Smooth punctured-base tubing data as in BKKPR Proposition 16.2, Fig. 16.7
(OUP 2021, p. 234). The torus charts and seams are the output of geometric tubing.
The preservedRegion set is specified in the original, pre-normalization base chart. -/
structure Stage1PuncturedTubing (b : FramedDiskBoundary M K) (preservedRegion : Set M) where
  g : ℕ
  hg : 1 ≤ g
  u : Fin g → Euc2
  δ : Fin g → ℝ
  hδ0 : ∀ j, 0 < δ j
  hu_in : ∀ j, ‖u j‖ + δ j < 1
  hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖
  F : Euc4 → M
  UF : Set Euc4
  hUF_open : IsOpen UF
  hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF
  hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x)
  hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ UF
  hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})
  hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K
  hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p
  torusMap : Fin g → Euc4 → M
  torusOpenDom : Fin g → Set Euc4
  htor_open : ∀ j, IsOpen (torusOpenDom j)
  htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j)
  htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x)
  htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j
  htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D
  htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D)
  htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K
  seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry)
  hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1)
  hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j})
  hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))
  preserves : preservedRegion ⊆
    F '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖}))

/-- Glue the punctured base to the torus charts, normalizing its punctures. -/
def Stage1PuncturedTubing.stage {preservedRegion : Set M} (T : Stage1PuncturedTubing b preservedRegion) :
    SmoothModelSurfaceStage4D b :=
  (SmoothModelSurfaceStage4D.ofMultiPuncturedBase
    T.hg T.u T.δ T.hδ0 T.hu_in T.hu_disj T.F T.UF T.hUF_open T.hF_cd T.hF_bij T.hF_dom T.hF_inj
    T.hF_K T.hF_b T.torusMap T.torusOpenDom T.htor_open T.htor_cd T.htor_bij T.htor_dom T.htor_inj
    T.htor_pw T.htor_K T.seamParam T.hseam_glue T.hbase_inter_torus T.hseam_open).val

/-- The glued stage retains the open collar in its normalized punctured base. -/
theorem Stage1PuncturedTubing.protected_subset_openPuncturedBase {preservedRegion : Set M}
    (T : Stage1PuncturedTubing b preservedRegion) : preservedRegion ⊆ T.stage.openPuncturedBase := by
  have hBase := SmoothModelSurfaceStage4D.ofMultiPuncturedBase_baseInterior_image
    T.hg T.u T.δ T.hδ0 T.hu_in T.hu_disj T.F T.UF T.hUF_open T.hF_cd T.hF_bij T.hF_dom T.hF_inj
    T.hF_K T.hF_b T.torusMap T.torusOpenDom T.htor_open T.htor_cd T.htor_bij T.htor_dom T.htor_inj
    T.htor_pw T.htor_K T.seamParam T.hseam_glue T.hbase_inter_torus T.hseam_open
  change T.stage.openPuncturedBase =
    T.F '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j, T.δ j < ‖(p.1 : Euc2) - T.u j‖})) at hBase
  rw [hBase]
  exact T.preserves

/-- The union before reparametrization gives the exact thickening of the tubed surface. -/
theorem Stage1PuncturedTubing.stage_thickening_eq {preservedRegion : Set M}
    (T : Stage1PuncturedTubing b preservedRegion) :
    T.stage.toThickened.thickening =
      T.F '' (handleToEuc4 '' {p : StandardHandle | ∀ j, T.δ j ≤ ‖(p.1 : Euc2) - T.u j‖}) ∪
      ⋃ j, T.torusMap j '' modelPuncturedTorus4D := by
  obtain ⟨_, h, _, _⟩ := (SmoothModelSurfaceStage4D.ofMultiPuncturedBase
    T.hg T.u T.δ T.hδ0 T.hu_in T.hu_disj T.F T.UF T.hUF_open T.hF_cd T.hF_bij T.hF_dom T.hF_inj
    T.hF_K T.hF_b T.torusMap T.torusOpenDom T.htor_open T.htor_cd T.htor_bij T.htor_dom T.htor_inj
    T.htor_pw T.htor_K T.seamParam T.hseam_glue T.hbase_inter_torus T.hseam_open).property
  exact h

end Local

section Euclidean

private def basisACoreDisc (u : Euc2) : Euc4 :=
  euc2ProdToEuc4 ((9 / 4 - ‖u‖ ^ 2) • u, (1 / 4 + 3 / 4 * ‖u‖ ^ 2) • torusAntiE0)

private def basisBCoreDisc (u : Euc2) : Euc4 :=
  euc2ProdToEuc4 ((1 / 2 + ‖u‖ ^ 2 / 4) • torusAntiE0, u)

private theorem norm_sq_split_euc4 (x y : Euc2) :
    ‖euc2ProdToEuc4 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  ring

private theorem model_torus_factor_norm_bounds {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    ‖(euc4ToEuc2Prod z).1‖ ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
    ‖(euc4ToEuc2Prod z).2‖ ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
  have hv (i : Fin 2) : |v.1 i| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 i).trans (mem_closedBall_zero_iff.mp v.2)
  have hrad (i : Fin 2) : 1 + (1 / 4 : ℝ) * v.1 i ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hv i)
    exact ⟨by linarith, by linarith⟩
  have hpos (i : Fin 2) : 0 < 1 + (1 / 4 : ℝ) * v.1 i := by
    linarith [(hrad i).1]
  simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hpos 0), abs_of_pos (hpos 1), mem_sphere_zero_iff_norm.mp θ.2,
    mem_sphere_zero_iff_norm.mp φ.2, mul_one]
  exact ⟨hrad 0, hrad 1⟩

private theorem basisACoreDisc_norms {u : Euc2} (hu : ‖u‖ ≤ 1) :
    ‖(euc4ToEuc2Prod (basisACoreDisc u)).1‖ = ‖u‖ * (9 / 4 - ‖u‖ ^ 2) ∧
    ‖(euc4ToEuc2Prod (basisACoreDisc u)).2‖ = 1 / 4 + 3 / 4 * ‖u‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg u) hu 2
  simp only [basisACoreDisc, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (9 / 4 : ℝ) - ‖u‖ ^ 2 by linarith),
    abs_of_nonneg (show 0 ≤ (1 / 4 : ℝ) + 3 / 4 * ‖u‖ ^ 2 by positivity),
    norm_torusAntiE0, one_mul, mul_comm, and_self]

private theorem basisBCoreDisc_norms (u : Euc2) :
    ‖(euc4ToEuc2Prod (basisBCoreDisc u)).1‖ = 1 / 2 + ‖u‖ ^ 2 / 4 ∧
    ‖(euc4ToEuc2Prod (basisBCoreDisc u)).2‖ = ‖u‖ := by
  have h : 0 ≤ (1 / 2 : ℝ) + ‖u‖ ^ 2 / 4 := by linarith [sq_nonneg ‖u‖]
  simp only [basisBCoreDisc, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg h, norm_torusAntiE0, mul_one, and_self]

private theorem basis_core_ball {z : Euc4} (h₁ : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (h₂ : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : z ∈ Metric.ball (0 : Euc4) 2 := by
  have heq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    simpa only [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] using
      norm_sq_split_euc4 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  apply mem_ball_zero_iff.mpr
  have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  nlinarith only [heq, h₁', h₂', norm_nonneg z]

set_option maxHeartbeats 600000 in
/-- Explicit smooth embedded core discs for the A and B attaching circles of the Euclidean
punctured torus. Both interiors miss the torus thickening and both discs lie in the radius-two
ball. The maps parametrize the two-dimensional cores. -/
theorem exists_euclidean_basis_core_discs_ball_two :
    ∃ A B : Euc2 → Euc4,
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ Set.InjOn A ClosedD2 ∧ Set.InjOn B ClosedD2 ∧
      (∀ θ : BoundaryS1, A θ.1 = torusThickMap θ.1 torusAntiE0 torusBaseE0) ∧
      (∀ φ : BoundaryS1, B φ.1 = torusThickMap torusAntiE0 φ.1 torusAntiE0) ∧
      Disjoint (A '' OpenD2) modelPuncturedTorus4D ∧
      Disjoint (B '' OpenD2) modelPuncturedTorus4D ∧
      A '' ClosedD2 ∪ B '' ClosedD2 ⊆ Metric.ball (0 : Euc4) 2 := by
  have hsq_sm : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := contDiff_norm_sq ℝ
  refine ⟨basisACoreDisc, basisBCoreDisc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hY : ContDiff ℝ ∞ (fun u : Euc2 => (1 / 4 : ℝ) + 3 / 4 * ‖u‖ ^ 2) :=
      contDiff_const.add (contDiff_const.mul hsq_sm)
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.sub hsq_sm).smul contDiff_id).prodMk (hY.smul contDiff_const))
  · exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.add (hsq_sm.div_const _)).smul contDiff_const).prodMk contDiff_id)
  · intro x hx y hy heq
    have hx' := mem_closedBall_zero_iff.mp hx
    have hy' := mem_closedBall_zero_iff.mp hy
    have hr := congrArg (fun z => ‖(euc4ToEuc2Prod z).2‖) heq
    rw [(basisACoreDisc_norms hx').2, (basisACoreDisc_norms hy').2] at hr
    have hs : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by linarith only [hr]
    have hn : (9 / 4 : ℝ) - ‖x‖ ^ 2 ≠ 0 := by
      have h := pow_le_pow_left₀ (norm_nonneg x) hx' 2
      linarith only [h]
    have hxy := congrArg (fun z => (euc4ToEuc2Prod z).1) heq
    simp only [basisACoreDisc, euc4ToEuc2Prod_euc2ProdToEuc4, ← hs] at hxy
    exact smul_right_injective Euc2 hn hxy
  · intro x _ y _ heq
    simpa only [basisBCoreDisc, euc4ToEuc2Prod_euc2ProdToEuc4] using
      congrArg (fun z => (euc4ToEuc2Prod z).2) heq
  · intro θ
    norm_num [basisACoreDisc, torusThickMap, torusBaseE0, mem_sphere_zero_iff_norm.mp θ.2]
  · intro φ
    norm_num [basisBCoreDisc, torusThickMap, torusAntiE0, mem_sphere_zero_iff_norm.mp φ.2]
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ht
    have hr := mem_ball_zero_iff.mp hu
    obtain ⟨h₁, h₂⟩ := model_torus_factor_norm_bounds ht
    rw [(basisACoreDisc_norms hr.le).1] at h₁
    rw [(basisACoreDisc_norms hr.le).2] at h₂
    by_cases h : ‖u‖ ≤ 4 / 5
    · have hsq := pow_le_pow_left₀ (norm_nonneg u) h 2
      linarith only [hsq, h₂.1]
    · have hlow : 0 < ‖u‖ ^ 2 + ‖u‖ - 5 / 4 := by
        have h' : 4 / 5 < ‖u‖ := lt_of_not_ge h
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) h'.le 2
        linarith only [h', hsq]
      have hprod := mul_pos (sub_pos.mpr hr) hlow
      nlinarith only [hprod, h₁.2]
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ht
    have hnorm : ‖u‖ ^ 2 < (1 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (mem_ball_zero_iff.mp hu) (norm_nonneg _) (by decide)
    have h := (model_torus_factor_norm_bounds ht).1.1
    rw [(basisBCoreDisc_norms u).1] at h
    linarith only [h, hnorm]
  · apply union_subset
    · rintro _ ⟨u, hu, rfl⟩
      have hr := mem_closedBall_zero_iff.mp hu
      have hsq := pow_le_pow_left₀ (norm_nonneg u) hr 2
      obtain ⟨h₁, h₂⟩ := basisACoreDisc_norms hr
      apply basis_core_ball
      · rw [h₁]
        by_cases h : ‖u‖ ≤ 2 / 3
        · have hp := mul_nonneg (norm_nonneg u) (sq_nonneg ‖u‖)
          nlinarith only [h, hp]
        · have hm : ‖u‖ * (1 + ‖u‖) ≤ 2 := by linarith only [hsq, hr]
          have hp := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hm)
          nlinarith only [hp, lt_of_not_ge h]
      · linarith only [h₂, hsq]
    · rintro _ ⟨u, hu, rfl⟩
      have hr := mem_closedBall_zero_iff.mp hu
      have hsq := pow_le_pow_left₀ (norm_nonneg u) hr 2
      obtain ⟨h₁, h₂⟩ := basisBCoreDisc_norms u
      exact basis_core_ball (by linarith only [h₁, hsq]) (h₂.trans_le hr)

/-- The explicit genus-one ball model has the literal product-framed basis regions and
an embedded meridian product patch in the radius-two ball. -/
theorem exists_genusOne_modelStage_meridian_patch_ball_two :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (S : SmoothModelSurfaceStage4D b)
      (j : Fin S.toThickened.genus) (c : ClosedD2) (ρ : ℝ) (patch : Euc4 → Euc4),
      S.toThickened.genus = 1 ∧
      (S.toThickened.basisA j).map = torusBasisAMap ∧
      (S.toThickened.basisB j).map = torusBasisBMap ∧
      0 < ρ ∧ ‖(c : Euc2)‖ + ρ < 1 / 4 ∧
      (∀ l : Fin S.toThickened.genus, punctureRadius S.toThickened.genus + ρ <
        ‖(c : Euc2) - punctureCenter S.toThickened.genus l‖) ∧
      (∀ a v : ClosedD2, patch (euc2ProdToEuc4 (a.1, v.1)) =
        S.baseMap (euc2ProdToEuc4 (c.1 + ρ • v.1, a.1))) ∧
      (∃ U : Set Euc4, IsOpen U ∧ Set.range handleToEuc4 ⊆ U ∧ ContDiffOn ℝ ∞ patch U) ∧
      Set.InjOn patch (Set.range handleToEuc4) ∧
      patch '' Set.range handleToEuc4 ⊆ Metric.ball 0 2 := by
  obtain ⟨b, S, hg, hId, hBall⟩ := exists_genusOne_modelStage_ball_two
  obtain ⟨c, ρ, patch, hρ, hc, hPuncture, heq, ⟨U, hU, hDom, hSm⟩, hinj, hPatch⟩ :=
    S.exists_meridian_patch
  refine ⟨b, S, (0 : Fin 1).cast hg.symm, c, ρ, patch, hg, ?_, ?_, hρ, hc, hPuncture,
    heq, ⟨U, hU, hDom, contMDiffOn_iff_contDiffOn.mp hSm⟩, hinj, hPatch.trans hBall⟩
  · funext p
    simp only [S.basisA_eq, hId, id_eq]
  · funext p
    simp only [S.basisB_eq, hId, id_eq]

end Euclidean

section Controlled

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
variable {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
variable (OG : TwoScaleProp16_1Output P δ_out η_fill)

/-- The controlled complement hypothesis fills a small meridian loop by a continuous disc in
the exterior. Its control radius is `η_fill`. -/
theorem prop16_2_fill_loop_in_exterior
    (γ : C(BoundaryS1, M)) (hγ : Disjoint (Set.range γ) OG.obstacleWExt)
    (hsmall : HasControlDiameter r δ_out (Set.range γ)) :
    ∃ F : C(ClosedD2, M),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
      Disjoint (Set.range F) OG.obstacleWExt ∧
      HasControlDiameter r η_fill (Set.range F) := by
  let γ' : C(BoundaryS1, {y : M // y ∉ OG.obstacleWExt}) :=
    ⟨fun z => ⟨γ z, fun hz => Set.disjoint_left.mp hγ ⟨z, rfl⟩ hz⟩,
      γ.continuous.subtype_mk _⟩
  have hsmall' : HasControlDiameter (fun y => r y.1) δ_out (Set.range γ') := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hsmall _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨F, hF, hFsmall⟩ := OG.one_connected_compl_eta γ' hsmall'
  refine ⟨⟨fun z => (F z).1, continuous_subtype_val.comp F.continuous⟩,
    fun z => congrArg Subtype.val (hF z), Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (F z).2
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hFsmall _ ⟨x, rfl⟩ _ ⟨y, rfl⟩

/-- The inner collar must already avoid the full obstacle, including the modified disc cores.
This is a necessary condition on any choice of the collar in Proposition 16.1. -/
theorem prop16_2_innerCollar_disjoint_obstacle_of_stage4
    (D : TwoScaleProp16_2Stage4Data OG) (k : OG.κ) :
    Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW :=
  (D.grope k).stage.toThickened.disjoint_K.mono_left
    ((D.innerCollar k).trans ((D.grope k).stage.puncturedBaseInterior_subset_intSet.trans
      (D.grope k).stage.toThickened.intSet_subset))

/-- The required radius bounds the fixed framed attaching region of each Whitney disc. -/
theorem prop16_2_boundary_small_of_stage4 (D : TwoScaleProp16_2Stage4Data OG) (k : OG.κ) :
    HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (Set.range (OG.b_W k).map) :=
  (D.small k).mono ((D.grope k).bdry_subset_bodyCarrier.trans
    (subset_union_left.trans subset_union_left))

variable (T : ∀ k : OG.κ, Stage1PuncturedTubing (OG.b_W k)
  ((OG.outerCollar k).collarMap '' outerCollarInnerOpen))
/-- The union of the retained Whitney base and the attached torus charts prior to
normalizing the punctures. -/
def Stage1PuncturedTubing.tubedImage {K' preservedRegion : Set M}
    {b' : FramedDiskBoundary M K'} (D : Stage1PuncturedTubing b' preservedRegion) : Set M :=
  D.F '' (handleToEuc4 '' {p : StandardHandle | ∀ j, D.δ j ≤ ‖(p.1 : Euc2) - D.u j‖}) ∪
    ⋃ j, D.torusMap j '' modelPuncturedTorus4D

/-- Disjoint tubed charts yield disjoint smooth Stage 1 bodies with the original
inner collars and exact avoidance of the ambient obstacle and foreign collars. -/
theorem prop16_2_exists_tubed_stage1
    (hBodies : Pairwise (Disjoint on fun k : OG.κ => (T k).tubedImage))
    (hForeign : ∀ k l : OG.κ, k ≠ l →
      Disjoint (T k).tubedImage (Set.range (OG.outerCollar l).collarMap)) :
    ∃ S : ∀ k : OG.κ, SmoothModelSurfaceStage4D (OG.b_W k),
      Pairwise (Disjoint on fun k => (S k).toThickened.thickening) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (S k).openPuncturedBase) ∧
      (∀ k, Disjoint (S k).toThickened.thickening OG.obstacleW) ∧
      (∀ k l : OG.κ, k ≠ l →
        Disjoint (S k).toThickened.thickening (Set.range (OG.outerCollar l).collarMap)) := by
  refine ⟨fun k => (T k).stage, ?_, fun k => (T k).protected_subset_openPuncturedBase,
    fun k => (T k).stage.toThickened.disjoint_K, ?_⟩
  · intro k l hkl
    change Disjoint (T k).stage.toThickened.thickening (T l).stage.toThickened.thickening
    rw [(T k).stage_thickening_eq, (T l).stage_thickening_eq]
    exact hBodies hkl
  · intro k l hkl
    rw [(T k).stage_thickening_eq]
    exact hForeign k l hkl

variable (A : ∀ k : OG.κ, Stage2BasisAttachments (T k).stage)
variable (C : ∀ k : OG.κ, Stage1MeridianClosure (T k).stage (A k).grope.bodyCarrier OG.obstacleWExt)

/-- The set estimates on the actual realized pieces. The open cap estimates suffice because
the cap seams belong to their own grope body. A sphere is already disjoint from the union
of closed outer halves by its target complement. -/
structure Prop16_2PieceControl where
  bodyPairwise : Pairwise (Disjoint on fun k : OG.κ => (A k).grope.bodyCarrier)
  openCapsAvoidForeignBody : ∀ k l : OG.κ, k ≠ l →
    Disjoint (A k).grope.openCapsCarrier (A l).grope.bodyCarrier
  bodyAvoidOwnExterior : ∀ k : OG.κ,
    Disjoint ((A k).grope.bodyCarrier \ Set.range (OG.b_W k).map)
      ((OG.outerCollar k).collarMap '' outerCollarClosedHalf)
  openCapsAvoidOwnExterior : ∀ k : OG.κ,
    Disjoint (A k).grope.openCapsCarrier ((OG.outerCollar k).collarMap '' outerCollarClosedHalf)
  bodyAndOpenCapsAvoidForeignCollar : ∀ k l : OG.κ, k ≠ l →
    Disjoint ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier)
      (Set.range (OG.outerCollar l).collarMap)
  sphereAvoidForeignBody : ∀ k l : OG.κ, k ≠ l →
    Disjoint (Set.range (fun q : SphereS2 × ClosedD2 => (C k).map (q.1.1, q.2.1))) (A l).grope.bodyCarrier
  sphereAvoidForeignInner : ∀ k l : OG.κ, k ≠ l →
    Disjoint (Set.range (fun q : SphereS2 × ClosedD2 => (C k).map (q.1.1, q.2.1)))
      ((OG.outerCollar l).collarMap '' (outerCollarClosedHalf)ᶜ)
  small : ∀ k : OG.κ,
    HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier) ∪
        Set.range (fun q : SphereS2 × ClosedD2 => (C k).map (q.1.1, q.2.1)))

set_option maxHeartbeats 800000 in
/-- Build the precise Stage 4 record from tubed charts, branch attachments, and closing maps. -/
theorem exists_twoScale_prop16_2_stage4_of_tubing_and_closure
    (h : Prop16_2PieceControl OG T A C) :
    Nonempty (TwoScaleProp16_2Stage4Data OG) := by
  classical
  choose sphere hSphere hRange using
    fun k => (C k).exists_sphere (A k).grope (A k).finiteTopCapDoublePoints
  refine ⟨{
    grope := fun k => (A k).grope
    finiteDoublePoints := fun k => (A k).finiteTopCapDoublePoints
    sphere := sphere
    transverse := hSphere
    small := fun k => ?_
    ownClearance := fun k => ?_
    crossClearance := fun k l hkl => ?_
    sphereBodyDisjoint := fun k l hkl => ?_
    bodiesDisjoint := h.bodyPairwise
    capBodyDisjoint := fun k l hkl => ?_
    innerCollar := fun k => (T k).protected_subset_openPuncturedBase }⟩
  · rw [hRange k]
    exact (h.small k).mono (union_subset_union (stage4_grope_carrier_subset_body_union_openCaps _) Subset.rfl)
  · refine ((h.bodyAvoidOwnExterior k).union_left (h.openCapsAvoidOwnExterior k)).mono_left ?_
    rintro x ⟨hx, hnot⟩
    rcases stage4_grope_carrier_subset_body_union_openCaps _ hx with hb | hc
    · exact Or.inl ⟨hb, hnot⟩
    · exact Or.inr hc
  · rw [hRange k]
    apply Disjoint.union_left
    · exact (h.bodyAndOpenCapsAvoidForeignCollar k l hkl).mono_left
        (stage4_grope_carrier_subset_body_union_openCaps _)
    · have hclosed : Disjoint
          (Set.range (fun q : SphereS2 × ClosedD2 => (C k).map (q.1.1, q.2.1)))
          ((OG.outerCollar l).collarMap '' outerCollarClosedHalf) :=
        (C k).avoids.mono_right (subset_union_of_subset_right
          (subset_iUnion (fun i => (OG.outerCollar i).collarMap '' outerCollarClosedHalf) l) _)
      refine (hclosed.union_right (h.sphereAvoidForeignInner k l hkl)).mono_right ?_
      rintro x ⟨p, rfl⟩
      by_cases hp : p ∈ outerCollarClosedHalf
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, hp, rfl⟩
  · rw [hRange k]
    exact h.sphereAvoidForeignBody k l hkl
  · exact ((h.openCapsAvoidForeignBody k l hkl).union_left (h.bodyPairwise hkl)).mono_left
      (caps_subset_openCaps_union_body 2 _)

/-- Apply the Stage 4 assembler to the smooth tubing, attachment, and closure data. -/
theorem assemble_twoScale_prop16_2_of_tubing_and_closure
    (h : Prop16_2PieceControl OG T A C) :
    ∃ (N₀ : OG.κ → Set M)
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt),
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
      (∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
      Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) := by
  obtain ⟨D⟩ := exists_twoScale_prop16_2_stage4_of_tubing_and_closure OG T A C h
  exact assemble_twoScale_prop16_2 OG D

end Controlled

#print axioms exists_model_meridian_parameters
#print axioms SmoothModelSurfaceStage4D.exists_meridian_patch
#print axioms Stage1MeridianClosure.exists_sphere
#print axioms Stage2BasisAttachments.finiteTopCapDoublePoints
#print axioms stage4_finite_doublePoints_of_injective_core
#print axioms stage4_grope_carrier_subset_body_union_openCaps
#print axioms Stage1PuncturedTubing.protected_subset_openPuncturedBase
#print axioms Stage1PuncturedTubing.stage_thickening_eq
#print axioms prop16_2_exists_tubed_stage1
#print axioms exists_euclidean_basis_core_discs_ball_two
#print axioms exists_genusOne_modelStage_meridian_patch_ball_two
#print axioms prop16_2_fill_loop_in_exterior
#print axioms prop16_2_innerCollar_disjoint_obstacle_of_stage4
#print axioms prop16_2_boundary_small_of_stage4
#print axioms exists_twoScale_prop16_2_stage4_of_tubing_and_closure
#print axioms assemble_twoScale_prop16_2_of_tubing_and_closure

end Poincare4DModern.Core
