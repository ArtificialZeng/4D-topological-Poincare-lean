import HA1Mixed
import HCFlow

/-!
# HA2Statements — FROZEN intermediate statements for the two analytic suppliers of HA0

Definitions and `Prop`s ONLY (no proofs, nothing is asserted to hold).  Original theorem INCOMPLETE.
See `SPEC.md` for the construction routes and for which existing lemma feeds which statement.

Supplier 1 (`hcCompactLevelCollarsTarget`): `ha_localLevelFieldTarget`, `ha_glueLevelFieldTarget`,
`ha_levelFieldTarget`.  (The reduction `ha_levelFieldTarget U → hcCompactLevelCollarsTarget U` is
`HA3Collar`.)

Supplier 2 (`ht_oneCoreTubularTarget`): `ha_flowRegularityTarget`, `ha_centerChartTarget`,
`ha_radialFieldTarget`, `ha_shrinkTubeTarget`, `ha_adaptTubeTarget`.  (The assembly is `HA4Tube`.)
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Supplier 1: one normalised field near a compact part of the level -/

/-- The real number `df_w (v)` for a real function on `W U`. -/
def haD (f : W U → ℝ) (w : W U) (v : TangentSpace nativeModel w) : ℝ :=
  mfderiv nativeModel 𝓘(ℝ) f w v

/-- The bottom clock: `ρ` read on the bottom point below `w` (smooth on all of `W U`). -/
def haQb {X : Set (W U)} (N : NeatFrontier U X) (w : W U) : ℝ :=
  N.ρ (bottom (U : Set P) (haPi U w))

open scoped Classical in
/-- The top clock: `ρ` read on the top point above `w` (smooth on the open set `haPi w ∈ U`). -/
def haQt {X : Set (W U)} (N : NeatFrontier U X) (w : W U) : ℝ :=
  if h : haPi U w ∈ U then N.ρ (top (U : Set P) ⟨haPi U w, h⟩) else 0

/-- A compactly supported smooth field on `W U`, tangent to `V` and `V'`, with `dρ(V) = 1` on an
open neighbourhood `N0` of `K`; near `K ∩ V` (resp. `K ∩ V'`) it is height-horizontal and the
bottom (resp. top) clock strictly increases along it. -/
structure HALevelFieldData {X : Set (W U)} (N : NeatFrontier U X) (K : Set (W U)) where
  V : (w : W U) → TangentSpace nativeModel w
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun w => (⟨w, V w⟩ : TangentBundle nativeModel (W U)))
  tangent : NativeFlow.TangentToEnds U V
  compact : IsCompact (tsupport V)
  N0 : Set (W U)
  N0_open : IsOpen N0
  K_sub : K ⊆ N0
  rate : ∀ w ∈ N0, haD N.ρ w (V w) = 1
  Nb : Set (W U)
  Nb_open : IsOpen Nb
  Kb_sub : K ∩ range (bottom (U : Set P)) ⊆ Nb
  b_height : ∀ w ∈ Nb, haD (haHeight U) w (V w) = 0
  b_clock : ∀ w ∈ Nb, 0 < haD (haQb N) w (V w)
  Nt : Set (W U)
  Nt_open : IsOpen Nt
  Kt_sub : K ∩ range (top (U : Set P)) ⊆ Nt
  t_inU : ∀ w ∈ Nt, haPi U w ∈ U
  t_height : ∀ w ∈ Nt, haD (haHeight U) w (V w) = 0
  t_clock : ∀ w ∈ Nt, 0 < haD (haQt N) w (V w)

variable (U) in
/-- S1-F (OPEN): the field supplier of the compact level collars. -/
def ha_levelFieldTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (K : Set (W U)),
    IsCompact K → K ⊆ {w | N.ρ w = N.c} → Nonempty (HALevelFieldData N K)

variable (U) in
/-- S1-L (OPEN): a local normalised field at every level point, of one of three types:
interior (domain off `V ∪ V'`), bottom (height `< 1/2`, horizontal, bottom clock increasing),
top (height `> 1/2`, over `U`, horizontal, top clock increasing). -/
def ha_localLevelFieldTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (w : W U), N.ρ w = N.c →
    ∃ O : Set (W U), IsOpen O ∧ w ∈ O ∧ ∃ V : (y : W U) → TangentSpace nativeModel y,
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun y => (⟨y, V y⟩ : TangentBundle nativeModel (W U))) O ∧
      (∀ y ∈ O, haD N.ρ y (V y) = 1) ∧
      (O ⊆ interiorStratum U ∨
        (O ⊆ {y | haHeight U y < 1 / 2} ∧ ∀ y ∈ O,
          haD (haHeight U) y (V y) = 0 ∧
          0 < haD (haQb N) y (V y)) ∨
        (O ⊆ {y | 1 / 2 < haHeight U y ∧ haPi U y ∈ U} ∧ ∀ y ∈ O,
          haD (haHeight U) y (V y) = 0 ∧
          0 < haD (haQt N) y (V y)))

variable (U) in
/-- S1-G (OPEN): gluing the local fields over a compact set by FINITELY many bump functions
(`W U` is not assumed σ-compact) and one global normalisation. -/
def ha_glueLevelFieldTarget : Prop := ha_localLevelFieldTarget U → ha_levelFieldTarget U

/-! ## Supplier 2: flows, centre chart, radial field, shrinking, level adaptation -/

variable (U) in
/-- T1 (OPEN): the complete flow of a compactly supported smooth field tangent to the ends, with
GLOBAL joint smoothness on `ℝ × W U` (the existing engine only gives it near time `0`). -/
def ha_flowRegularityTarget : Prop :=
  ∀ (V : (w : W U) → TangentSpace nativeModel w),
    ContMDiff nativeModel nativeModel.tangent ∞
      (fun w => (⟨w, V w⟩ : TangentBundle nativeModel (W U))) →
    NativeFlow.TangentToEnds U V → IsCompact (tsupport V) →
    ∃ Φ : W U → ℝ → W U,
      (∀ w, Φ w 0 = w) ∧ (∀ w, IsMIntegralCurve (Φ w) V) ∧
      (∀ w s t, Φ w (t + s) = Φ (Φ w s) t) ∧
      (∀ w t (e : Side), Φ w t ∈ sideSet U e ↔ w ∈ sideSet U e) ∧
      (∀ w t, Φ w t ∈ tsupport V ↔ w ∈ tsupport V) ∧
      (∀ w, w ∉ tsupport V → ∀ t, Φ w t = w) ∧
      ContMDiff (𝓘(ℝ).prod nativeModel) nativeModel ∞ (fun q : ℝ × W U => Φ q.2 q.1)

/-- The open box of radius `r` in the model domain. -/
def haBox (p : Placement) (k : ℕ) (r : ℝ) : Set (MS k) :=
  modelDomain p k ∩ {w | ‖w.1‖ < r ∧ ‖w.2‖ < r}

/-- A chart of `W U` at the centre `core 0` in which the core is the `x`-plane and (half-handles)
the stratum `V_s` is the face `fc z = 0`; with a smooth inverse through the physical boundary. -/
structure HACenterChart {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (G : Set (W U)) where
  r : ℝ
  r_pos : 0 < r
  chart : MS S.k → W U
  smooth : ContMDiffOn 𝓘(ℝ, MS S.k) nativeModel ∞ chart (haBox S.placement S.k r)
  isOpen_image : IsOpen (chart '' haBox S.placement S.k r)
  inv : W U → MS S.k
  inv_smooth : ContMDiffOn nativeModel 𝓘(ℝ, MS S.k) ∞ inv (chart '' haBox S.placement S.k r)
  left_inv : ∀ y ∈ haBox S.placement S.k r, inv (chart y) = y
  core : ∀ x : Disk S.k, ‖x‖ < r → chart (x, 0) = S.core x
  face : ∀ s, S.placement = .half s →
    chart '' (haBox S.placement S.k r ∩ modelFace S.placement S.k) ⊆ sideSet U s
  off_face : chart '' (haBox S.placement S.k r \ modelFace S.placement S.k) ⊆ interiorStratum U
  in_G : chart '' haBox S.placement S.k r ⊆ G

variable (U) in
/-- T2a (OPEN): centre charts exist (ordinary inverse function theorem in ONE chart; the half
case is the product of a chart of `P` straightening `haPi ∘ core` with the height). -/
def ha_centerChartTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (S : HandleSiteR2 X N .attach) (G : Set (W U)),
    IsOpen G → S.disk ⊆ G → Nonempty (HACenterChart S G)

/-- A compactly supported field inside `G`, tangent to the ends, extending the radial contraction
field `x ↦ d core_x (−x)` of the closed unit core disk. -/
structure HARadialField {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (G : Set (W U)) where
  R : (w : W U) → TangentSpace nativeModel w
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun w => (⟨w, R w⟩ : TangentBundle nativeModel (W U)))
  tangent : NativeFlow.TangentToEnds U R
  compact : IsCompact (tsupport R)
  support : tsupport R ⊆ G
  core : ∀ x ∈ closedBall (0 : Disk S.k) 1,
    R (S.core x) = mfderiv 𝓘(ℝ, Disk S.k) nativeModel S.core x (-x)

variable (U) in
/-- T2b (OPEN): radial fields exist (local extension through a local left inverse of the core,
finitely many bumps, one normalisation; half case: horizontal lifts from `P`). -/
def ha_radialFieldTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (S : HandleSiteR2 X N .attach) (G : Set (W U)),
    IsOpen G → S.disk ⊆ G → Nonempty (HARadialField S G)

/-- `HTLocalTube` without the frontier adaptation of the normal slices. -/
structure HAUnadaptedTube {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (V : Set (W U)) where
  tube : MS S.k → W U
  smooth : ContMDiffOn 𝓘(ℝ, MS S.k) nativeModel ∞ tube (modelRegion S.placement S.k)
  isOpen_image : IsOpen (tube '' modelOpen S.placement S.k)
  inv : W U → MS S.k
  inv_smooth : ContMDiffOn nativeModel 𝓘(ℝ, MS S.k) ∞ inv (tube '' modelOpen S.placement S.k)
  left_inv : ∀ w ∈ modelRegion S.placement S.k, inv (tube w) = w
  core : ∀ x ∈ coreDom S.placement S.k, tube (x, 0) = S.core x
  face : ∀ s, (S.placement = .half s ∨ S.placement = .mixed s) →
    tube '' (modelRegion S.placement S.k ∩ modelFace S.placement S.k) ⊆ sideSet U s
  off_face : tube '' (modelRegion S.placement S.k \ modelFace S.placement S.k) ⊆
    interiorStratum U
  in_V : tube '' modelRegion S.placement S.k ⊆ V

variable (U) in
/-- T3 (OPEN): `tube (x, z) = Φ^R_{−s} (chart (e^{−s} x, ε z))` for `s` large, `ε` small: an open
embedding with the EXPLICIT inverse `scale⁻¹ ∘ chart.inv ∘ Φ^R_s`; the core is fixed because
`τ ↦ core (e^{−τ} x)` is an integral curve of `R` (uniqueness: `NativeFlow.integralCurveOn_Ioo_eqOn`). -/
def ha_shrinkTubeTarget : Prop :=
  ha_flowRegularityTarget U →
    ∀ (X : Set (W U)) (N : NeatFrontier U X) (S : HandleSiteR2 X N .attach) (G : Set (W U)),
      IsOpen G → HACenterChart S G → HARadialField S G → Nonempty (HAUnadaptedTube S G)

variable (U) in
/-- T4 (OPEN): adaptation.  In tube coordinates take `Y = b · (x ∂_x) / ∂_r (ρ ∘ tube)` (cut off
near `|x| = 1`, `z` small), a field on `W U` tangent to the ends with `dρ(Y) = 1` near the
attaching sphere and first integrals `x/|x|`, `z`; then `Θ w = Φ^Y (w, c − ρ (tube (x̂ w, z w)))`
has the explicit inverse `Φ^Y (w, −(…))`, fixes the core and moves the slices `|x| = 1` into
`{ρ = c} = Fr X`.  The adapted tube is `Θ ∘ tube ∘ (id × ε)`. -/
def ha_adaptTubeTarget : Prop :=
  ha_flowRegularityTarget U →
    ∀ (X : Set (W U)) (N : NeatFrontier U X) (S : HandleSiteR2 X N .attach) (G : Set (W U)),
      IsOpen G → HAUnadaptedTube S G → Nonempty (HTLocalTube S G)

end Poincare4D.H1.Handle
