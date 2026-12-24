import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4FineInnerClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Prepared Stage 3 to Stage 4 handover

The transverse capped surfaces are the selected geometric constructions, not
an arbitrary local capped-surface model containing one Whitney point. The
certificate records framed meridians, their actual tube replacements, the
contraction into a sphere, and subsequent cap tubing and clearance. It also
records a smooth collar agreeing with the initial Whitney framing. The
height-two surgery is still a separate residual.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Forget part of the obstacle for the initial meridians, which may meet the
disc sheets before tubing into their geometric duals. -/
def preparedWeakenBoundary {M : Type} [TopologicalSpace M] {K L : Set M}
    (b : FramedDiskBoundary M L) (h : K ⊆ L) : FramedDiskBoundary M K where
  map := b.map
  isEmbedding := b.isEmbedding
  disjoint_obstacle := b.disjoint_obstacle.mono_right h

/-- The actual framed local connected-sum formula for a pipe tube; unlike a
carrier-enlargement assertion this specifies the framed output on all three
parameter regions of the replacement. -/
def PreparedFramedPipeReplacement
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D D' : CInfFramedDisc b) (g : CInfFramedSphere M K) : Prop :=
  ∃ T : SmoothPipeTubingData D g,
    (∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ →
      D'.framing p = D.framing p) ∧
    (∀ p : StandardHandle,
      1 / 2 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖ →
      ‖(p.1 : Euc 2) - T.x₀‖ < T.ρ₀ →
      D'.framing p = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2))))) ∧
    (∀ p : StandardHandle, ‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀ →
      D'.framing p =
        g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
          ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀)))),
          WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]))

/-- Common index and maps for the two sets of cap handles on a capped surface. -/
abbrev PreparedCapIndex
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (T : EmbeddedCappedSurface4D b) : Type :=
  Fin T.body.genus ⊕ Fin T.body.genus

def preparedCapBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (T : EmbeddedCappedSurface4D b)
    (j : PreparedCapIndex T) : FramedDiskBoundary M K :=
  Sum.elim T.body.basisA T.body.basisB j

def preparedCapCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (T : EmbeddedCappedSurface4D b)
    (j : PreparedCapIndex T) : C(ClosedD2, M) :=
  Sum.elim (fun i => (T.capA i).core) (fun i => (T.capB i).core) j

def preparedCapFraming
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (T : EmbeddedCappedSurface4D b)
    (j : PreparedCapIndex T) : C(StandardHandle, M) :=
  Sum.elim (fun i => (T.capA i).framing) (fun i => (T.capB i).framing) j

/-- The rescaled handle point of the initial Whitney disc corresponding to an
inner collar point. -/
def preparedInnerHandle (p : outerCollarAnnulus)
    (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2) : StandardHandle :=
  (⟨(2 : ℝ) • (p.1.1 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith⟩, p.1.2)

/-- The constructed Stage 3 data, prepared for the actual smooth Whitney
tubing. The extra fields are output obligations of Whitney completion:
regular collar charts/seams, the genuine transverse Clifford surfaces at
selected Whitney corners and their two-stage cap replacements, with geometric
contractions and clearances. No first- or second-stage grope is assumed. -/
structure P1APreparedStage3Output
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι) where
  S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill)
  C : Stage3FineScaleProp16Certificate S η_fill
  collarDomain : S.κ → Set Euc4
  collarExt : S.κ → Euc4 → M
  collarDomain_open : ∀ k, IsOpen (collarDomain k)
  collarDomain_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ collarDomain k
  collarExt_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (collarExt k) (collarDomain k)
  collarExt_regular : ∀ k z, z ∈ collarDomain k →
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z)
  collarExt_eq : ∀ k p, collarExt k (handleToEuc4 p.1) = (S.outerCollar k).collarMap p
  inner_match : ∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
    (S.outerCollar k).collarMap p = (S.whitney k).framing (preparedInnerHandle p hp)
  /- The chosen Clifford corner and its actual capped surface. -/
  cornerSide : S.κ → Bool
  cornerChart : ∀ k, SmoothTransverseChart r (p1aFineStage3Radius η_fill) K
    (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
    (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
    ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint (cornerSide k)))
  clifford : ∀ k, ManifoldCliffordTorusData (cornerChart k).chart
  clifford_torus : ∀ k, (clifford k).torus =
    (cornerChart k).chart.scaledEmbed '' DiffTop.CliffordTorus 1
  clifford_capA : ∀ k, (clifford k).capA =
    (cornerChart k).chart.scaledEmbed '' DiffTop.meridionalDiscA 1
  clifford_capB : ∀ k, (clifford k).capB =
    (cornerChart k).chart.scaledEmbed '' DiffTop.meridionalDiscB 1
  b_Sigma : S.κ → FramedDiskBoundary M (stage3WhitneyObstacle P S.F')
  transverseSurface : ∀ k, EmbeddedCappedSurface4D (b_Sigma k)
  genus_one : ∀ k, (transverseSurface k).body.genus = 1
  /- The one-boundary surface used by tubing is a genuine punctured
     Clifford torus. The selected complementary disk patch closes it back
     to the torus when taking a contraction. -/
  torusPuncture : ∀ k, CInfFramedDisc (b_Sigma k)
  puncture_core_embedding : ∀ k, IsEmbedding (torusPuncture k).core
  puncture_core_in_torus : ∀ k, Set.range (torusPuncture k).core ⊆ (clifford k).torus
  body_eq : ∀ k, (transverseSurface k).body.coreSurface =
    (clifford k).torus \
      ((torusPuncture k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
  puncture_avoids_whitney : ∀ k,
    Disjoint (Set.range (torusPuncture k).framing) (⋃ l, Set.range (S.whitney l).core)
  puncture_avoids_basis : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Disjoint (Set.range (torusPuncture k).framing)
      (Set.range (preparedCapBoundary (transverseSurface k) j).map)
  body_chart : ∀ k, (transverseSurface k).body.thickening ⊆ (clifford k).tubNhd
  puncture_chart : ∀ k, Set.range (torusPuncture k).framing ⊆ (clifford k).tubNhd
  transverse_small : ∀ k, HasControlDiameter r
    (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
    (transverseSurface k).carrier
  transverse_lf : LocallyFinite (fun k => (transverseSurface k).carrier)
  body_pw : Pairwise (fun k l =>
    Disjoint (transverseSurface k).body.thickening (transverseSurface l).body.thickening)
  body_hit : ∀ k, (transverseSurface k).body.coreSurface ∩ Set.range (S.whitney k).core = {C.q k}
  body_off_diag : ∀ k l, k ≠ l →
    Disjoint (transverseSurface k).body.coreSurface (Set.range (S.whitney l).core)
  body_transverse : ∀ k, ∃ x : ClosedD2, (S.whitney k).core x = C.q k ∧
    (C.q k = (cornerChart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))) ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
      (fun u : Euc 2 => (cornerChart k).chart.scaledEmbed
        (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0
  /- Raw meridians are initially allowed to meet F'; the first tubes into
     push-offs of its duals retain the full framed basis seams. -/
  meridian : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    CInfFramedDisc (preparedWeakenBoundary (preparedCapBoundary (transverseSurface k) j)
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P S.F'))
  /- The meridians lie on nearby parallel normal copies of the two model
     cap disks. This is essential: the unshifted model caps share their
     boundary point, while our framed basis regions are disjoint. -/
  meridian_radius : ∀ k, PreparedCapIndex (transverseSurface k) → ℝ
  meridian_normal : ∀ k, PreparedCapIndex (transverseSurface k) → Euc 2
  meridian_radius_near : ∀ k j, |meridian_radius k j - 1| < 1 / 8
  meridian_normal_near : ∀ k j,
    ‖meridian_normal k j - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ < 1 / 8
  meridian_core_eq : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Set.range (meridian k j).core =
      (cornerChart k).chart.scaledEmbed '' (Sum.elim
        (fun (_ : Fin (transverseSurface k).body.genus) => {z : Euc4 |
          ‖(euc4ToEuc2Prod z).1‖ ≤ meridian_radius k j ∧
          (euc4ToEuc2Prod z).2 = meridian_normal k j})
        (fun (_ : Fin (transverseSurface k).body.genus) => {z : Euc4 |
          (euc4ToEuc2Prod z).1 = meridian_normal k j ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ meridian_radius k j}) j)
  meridian_unique_sheet_hit : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    let i := Sum.elim (fun _ => (S.whitneyPair k).secondDisc)
      (fun _ => (S.whitneyPair k).firstDisc) j
    ∃ x y : ClosedD2, (meridian k j).core x = (S.F' i).core y ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (meridian k j))
        (discCoreMap4D (S.F' i)) x.1 y.1 ∧
      ∀ l u v, (meridian k j).core u = (S.F' l).core v → l = i ∧ u = x ∧ v = y
  meridian_tubed : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    CInfFramedDisc (preparedWeakenBoundary (preparedCapBoundary (transverseSurface k) j)
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P S.F'))
  meridian_dual_tube : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core = Set.range ((S.G' (Sum.elim
        (fun _ => (S.whitneyPair k).secondDisc) (fun _ => (S.whitneyPair k).firstDisc) j)).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridian k j) (meridian_tubed k j) g
  meridian_tubed_clear : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Disjoint (Set.range (meridian_tubed k j).framing) (stage3WhitneyObstacle P S.F')
  /- A contracted parallel surface: two cap-copy charts and the connecting
     annulus in the transverse body. These spheres are used to separate the
     transverse caps from the Whitney discs. -/
  contraction : ∀ k, CInfFramedSphere M K
  contraction_cap_index : ∀ k, PreparedCapIndex (transverseSurface k)
  contraction_offset : S.κ → Bool → ClosedD2
  contraction_offset_distinct : ∀ k, contraction_offset k true ≠ contraction_offset k false
  contraction_cap_param : S.κ → Bool → C(ClosedD2, SphereS2)
  contraction_param_embedding : ∀ k s, IsEmbedding (contraction_cap_param k s)
  contraction_param_disjoint : ∀ k, Disjoint (Set.range (contraction_cap_param k true))
    (Set.range (contraction_cap_param k false))
  contraction_cap_agrees : ∀ k s x, (contraction k).core (contraction_cap_param k s x) =
    (meridian_tubed k (contraction_cap_index k)).framing (x, contraction_offset k s)
  contraction_neck : S.κ → Set SphereS2
  contraction_neck_annulus : ∀ k,
    Nonempty (contraction_neck k ≃ₜ (Set.Icc (0 : ℝ) 1 × BoundaryS1))
  contraction_param_cover : ∀ k, contraction_neck k ∪
    Set.range (contraction_cap_param k true) ∪ Set.range (contraction_cap_param k false) = Set.univ
  contraction_neck_in_body : ∀ k,
    (contraction k).core '' contraction_neck k ⊆
      (transverseSurface k).body.thickening ∪ Set.range (torusPuncture k).framing
  contraction_clear : ∀ k, Disjoint (Set.range (contraction k).framing) (stage3WhitneyObstacle P S.F')
  contraction_small : ∀ k, HasControlDiameter r
    (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
    (Set.range (contraction k).framing)
  contraction_unique_hit : ∀ k, ∃ (x : ClosedD2) (u : SphereS2),
    (S.whitney k).core x = (contraction k).core u ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
      (fun v : Euc 2 => (contraction k).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0))
      x.1 0 ∧
    ∀ l y v, (S.whitney l).core y = (contraction k).core v → l = k ∧ y = x ∧ v = u
  /- Final cap replacements: a finite sequence of genuine pipes into
     nonzero push-offs of the contracted spheres. -/
  final_tubing : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    ∃ (n : ℕ) (D : ℕ → CInfFramedDisc
      (preparedWeakenBoundary (preparedCapBoundary (transverseSurface k) j)
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P S.F'))),
      D 0 = meridian_tubed k j ∧ (D n).framing = preparedCapFraming (transverseSurface k) j ∧
      ∀ m < n, ∃ (l : S.κ) (off : ClosedD2) (g : CInfFramedSphere M K),
        off.1 ≠ 0 ∧ Set.range g.core = Set.range ((contraction l).parallelPushoff off) ∧
        PreparedFramedPipeReplacement (D m) (D (m + 1)) g
  final_cap_whitney_clear : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Disjoint (Set.range (preparedCapFraming (transverseSurface k) j))
      (⋃ l, Set.range (S.whitney l).core)
  transverse_outer_clear : ∀ k,
    Disjoint (transverseSurface k).carrier
      (⋃ l, (S.outerCollar l).collarMap '' outerCollarClosedHalf)
  caps_alg_trivial_distinct :
    ∀ k l (j : PreparedCapIndex (transverseSurface k))
      (j' : PreparedCapIndex (transverseSurface l)),
      (⟨k, j⟩ : Σ k : S.κ, PreparedCapIndex (transverseSurface k)) ≠ ⟨l, j'⟩ →
      Nonempty (SignedDeltaAlgebraicallyTrivial r η_fill (stage3WhitneyObstacle P S.F')
        (preparedCapCore (transverseSurface k) j) (preparedCapCore (transverseSurface l) j'))
  caps_self_trivial : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Nonempty (SignedDiscSelfIntersectionTrivial4D r η_fill (stage3WhitneyObstacle P S.F')
      (preparedCapCore (transverseSurface k) j))

namespace P1APreparedStage3Output

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}

/-- The prescribed inner part actually lies in the open Whitney handle,
by the smooth collar's rescaling compatibility. -/
theorem inner_subset (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ) :
    (Q.S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (Q.S.whitney k).framing '' handleInterior := by
  rintro x ⟨p, hp, rfl⟩
  have hle : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 := hp.2.1.le
  refine ⟨preparedInnerHandle p hle, ?_, (Q.inner_match k p hle).symm⟩
  constructor
  · rw [mem_ball_zero_iff]
    change ‖(2 : ℝ) • (p.1.1 : Euc 2)‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hp.2.1]
  · exact mem_ball_zero_iff.mpr hp.2.2

/-- The chosen fine Prop. 16.1 output uses the selected geometric capped
surfaces and Whitney data without making arbitrary replacement choices. -/
def toOG (Q : P1APreparedStage3Output η_fill P) :
    TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill where
  disc' := Q.S.F'
  disc'_small := fun i => hasControlDiameter_mono_radius
    (p1aFineStage3Radius_le_outer η_fill) (Q.S.F'_small i)
  disc'_lf := Q.S.FG'_lf.subset fun _ => Set.subset_union_left
  framing_open_on_interior := Q.S.framing_open_on_interior
  dual' := Q.S.G'
  dual'_small := fun i => hasControlDiameter_mono_radius
    (p1aFineStage3Radius_le_outer η_fill) (Q.S.G'_small i)
  geom_dual_diag := Q.S.geom_dual_diag
  geom_dual_diag_unique := Q.S.geom_dual_diag_unique
  geom_dual_off_diag := Q.S.geom_dual_off_diag
  κ := Q.S.κ
  b_W := Q.S.b_W
  b_W_pw := Q.S.b_W_pw
  whitney := Q.S.whitney
  whitney_small := fun k => hasControlDiameter_mono_radius
    (p1aFineStage3Radius_le_outer η_fill) (Q.S.whitney_small k)
  whitney_lf := Q.S.whitney_lf
  whitney_bij_fderiv := Q.S.whitney_bij_fderiv
  whitney_dp_open := Q.S.whitney_dp_open
  whitney_finite_dp := Q.S.whitney_finite_dp
  b_Sigma := Q.b_Sigma
  transverseCapSurf := Q.transverseSurface
  transverse_pos_genus := fun k => (Q.genus_one k).ge
  transverseCapSurf_small := fun k => hasControlDiameter_mono_radius
    (fun t => (chainControlRadius_le_self _ (by omega) t).trans
      (gropeHeightRaisingRadius_le_self _ t)) (Q.transverse_small k)
  transverseCapSurf_lf := Q.transverse_lf
  transverseBody_pw := Q.body_pw
  transverse_hit := fun k => by
    have hx : Q.C.q k ∈ (Q.transverseSurface k).body.coreSurface ∩ Set.range (Q.S.whitney k).core := by
      rw [Q.body_hit k]
      exact Set.mem_singleton _
    exact ⟨_, hx.1, hx.2⟩
  transverse_off_diag := Q.body_off_diag
  caps_alg_trivial_distinct := Q.caps_alg_trivial_distinct
  caps_self_trivial := Q.caps_self_trivial
  b_W_K := Q.S.b_W_K
  outerCollar := Q.S.outerCollar
  outerCollar_small := fun k => hasControlDiameter_mono_radius
    (p1aFineStage3Radius_le_outer η_fill) (Q.S.outerCollar_small k)
  outerCollar_lf := Q.S.outerCollar_lf
  outerCollar_pw := Q.S.outerCollar_pw
  outerCollar_avoid_bdy := Q.S.outerCollar_avoid_bdy
  one_connected_compl_eta :=
    Q.S.one_connected_compl_eta_of_P Q.C.collarTubes Q.C.tubesPairwise
      Q.C.tubesLocallyFinite Q.C.center Q.C.ray Q.C.tubesSmall
      (p1aFineStage3Radius_le_pipe η_fill) (p1aGeometricRadius_le_outer η_fill) (fun _ => le_rfl)
  collar_extension_of_flat_interior := fun ε hle W _ =>
    Q.S.collar_extension_of_flat_interior_of_twisted_model Q.C.pushTubes Q.C.charts ε
      (fun t => (p1aFineStage3Radius_le_outer η_fill t).trans (hle t)) W

/-- Fine control of the Whitney handle and collar together follows from their
shared framed boundary and the chosen Stage 3 radius. -/
theorem fine_whitney_union (Q : P1APreparedStage3Output η_fill P) (k : Q.toOG.κ) :
    HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
      (Set.range (Q.toOG.whitney k).framing ∪ Set.range (Q.toOG.outerCollar k).collarMap) := by
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hmeet : (Set.range (Q.S.whitney k).framing ∩
      Set.range (Q.S.outerCollar k).collarMap).Nonempty :=
    ⟨(Q.S.b_W k).map p₀, ⟨p₀.1, (Q.S.whitney k).agrees_boundary p₀⟩,
      ⟨_, (Q.S.outerCollar k).seam_eq p₀⟩⟩
  have hstar : HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
      (Set.range (Q.S.whitney k).framing ∪ ⋃ _ : Unit, Set.range (Q.S.outerCollar k).collarMap) :=
    hasControlDiameter_star_union (Q.S.whitney_small k)
      (fun _ => Q.S.outerCollar_small k) (fun _ => hmeet)
  simpa only [toOG, Set.iUnion_const] using hstar

/-- Fine control of the selected capped-surface geometry. -/
theorem fine_transverse (Q : P1APreparedStage3Output η_fill P) (k : Q.toOG.κ) :
    HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
      (Q.toOG.transverseCapSurf k).carrier :=
  Q.transverse_small k

/-- Inner clearance of the *selected* OG is a consequence of the genuine
Whitney handle compatibility. -/
theorem inner_clearance (Q : P1APreparedStage3Output η_fill P) (k : Q.toOG.κ) :
    Disjoint ((Q.toOG.outerCollar k).collarMap '' outerCollarInnerOpen) Q.toOG.obstacleW :=
  (Q.S.whitney k).disjoint_K.mono_left ((Q.inner_subset k).trans (Set.image_subset_range _ _))

end P1APreparedStage3Output

/-- The residual Whitney completion now builds a selected prepared output;
the existing Casson family is its core family. -/
def P1AWhitneyCompletionHyp_prepared : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aCassonRadius η_fill)),
    ∃ Q : P1APreparedStage3Output η_fill P,
      (∀ i, (Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Q.S.G' i).core = (A.G i).core)

/-- The remaining geometric height-two surgery is required only for the data
constructed by the prepared Whitney producer, and its particular `toOG`.
The hypothesis does not quantify over arbitrary Prop. 16.1 records. -/
def P1AStage4TubingAttachments_prepared : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P),
    ∃ (T : ∀ k : Q.toOG.κ, Stage1PuncturedTubing (Q.toOG.b_W k)
        ((Q.toOG.outerCollar k).collarMap '' outerCollarInnerOpen))
      (A : ∀ k : Q.toOG.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl Q.toOG T A)

/-- Re-prove the adopted P1A target with geometrically prepared outputs only. -/
theorem p1a_reduction_prepared
    (hCasson : P1ACassonIterationHyp) (hWhitney : P1AWhitneyCompletionHyp_prepared)
    (hTubing : P1AStage4TubingAttachments_prepared) : hP1A_v2 := by
  intro η_fill
  refine ⟨p1aGeometricRadius η_fill, ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨S1⟩ := stage1_generic_position_det_input P P.orient.chartSign_locallyConstant
  obtain ⟨S2⟩ := stage2_tube_disc_intersections_into_duals
    (δ_3 := p1aBalancedRadius η_fill) (fun _ => le_rfl) P S1
  obtain ⟨Q0⟩ := hCasson η_fill P S2
  obtain ⟨F⟩ := stage3_casson_geometric_of_iteration_plan
    (S2.weakenForCasson (p1aBalancedRadius_le_casson η_fill)) Q0
  obtain ⟨Q, _, _⟩ := hWhitney η_fill P F
  obtain ⟨T, A, ⟨hPieces⟩⟩ := hTubing η_fill Q
  obtain ⟨N₀, G_W, hClauses⟩ := assemble_twoScale_prop16_2_gropes_noSphere Q.toOG T A hPieces
  exact ⟨Q.toOG, N₀, G_W, hClauses⟩

#print axioms P1APreparedStage3Output.inner_subset
#print axioms P1APreparedStage3Output.toOG
#print axioms P1APreparedStage3Output.fine_whitney_union
#print axioms P1APreparedStage3Output.inner_clearance
#print axioms p1a_reduction_prepared

end Poincare4DModern.Core
