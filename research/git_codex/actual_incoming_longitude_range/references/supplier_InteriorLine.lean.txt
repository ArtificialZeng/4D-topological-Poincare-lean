import InteriorMarkedLineTarget

/-!
# CL-ACTUAL-INTERIOR-MARKED-LINE-NULLITY: the original cut starts in the footprint; signed child line nullity

**First target (`originalCutStartsInSeam_holds`).** The native cut `z ↦ saMarkedChart ((z : ℂ), (β : ℂ))` of the actual
marked chart of the SAME seam atlas. On unit pairs the marking reads the angles and zero radial parameters
(`gMap_markFwd`, `annulusMark`). So its value is literally `innerTorPoint T v j (z, β)` (`cutMap_apply`), and its
continuity is that of the chart. This is membership, not nullity.

**Second target (`interiorChildLineNullity_holds`).** For the child `u` at the kink `(v, j)` (`T.children 1` is an
equivalence):
1. The block-level points of the ORIGINAL `childTransport` are pushed by the ORIGINAL retraction `homotopyFun` at the
   fixed time `1/8` (`pushedTransport`). `transport_good` and `track_props` place them off the core and off the physical
   boundary, so they lie in the depth-one interior of `saSet T v`.
2. Exact radii (`push_circlePatch`): `C = 2`, and the coefficients at `(1/8, 3/16)` are `0` and `2/3`. So the face
   torus goes to the explicit torus of radii `(7/64, 23/128)` (`torAt 0`), with the original angles.
3. The pushed basepoint track is the SDR cylinder end (`cylinder`, times `ρ/8`) of the ORIGINAL attaching longitude:
   - at time zero, by `seam_one`, it is the corrected child longitude `depthTwoLoop`, in `saSet` by `seam_mem_saSet`;
   - at positive time it is a depth-one interior point.

   The zero edge is contracted by the proved working-space `depthTwoContractionInSeam_holds` (`trackLoop_null`).
4. The generic torus algebra `lineLoop_null` with codomain `saSet T v` gives the signed line nullity on `torAt 0`. It
   keeps the basepoint-track cylinder.
5. The radial interpolation `rad r = 23/128 + r/128`, first radius `7/64` fixed (`radialTorus`), stays in the
   depth-one interior off both axes. It ends on the ORIGINAL `innerTorPoint` (`torAt_one`, radii `(7/64, 24/128)`).

No depth-zero homotopy and no old complement-valued null homotopy is used. This is the slope `±(-ε, 1)`, NOT the
marked-cut slope `(1, 0)`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualCassonMarkedNullityNextSpec

open Set Metric Topology unitInterval Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteOuterTorusTwist (phaseCoordinate)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian ThreeStageSmoothAtlas

/-! ### The original marked cut starts in the SAME footprint -/

section cut

variable (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))

theorem unit_mem_annulus (z β : Circle) :
    (((z : ℂ), (β : ℂ)) : ℂ × ℂ) ∈ annulus (TorusNeighborhood.collarWidth / 2) := by
  constructor <;> simp [TorusNeighborhood.collarWidth]

theorem saMarkedChart_source {p : ℂ × ℂ} (hp : p ∈ annulus (TorusNeighborhood.collarWidth / 2)) :
    p ∈ (saMarkedChart T v hT j).source := by
  let := lChartedSpace (saFamily T v)
  refine ⟨hp, ?_⟩
  change markFwd _ _ p ∈
    (lChartDiffeo (saFamily T v) (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).toPartialEquiv.source
  rw [lChartDiffeo_source]
  exact markFwd_wSrc T v hT j hp

theorem saMarkedChart_apply {p : ℂ × ℂ} (hp : p ∈ annulus (TorusNeighborhood.collarWidth / 2)) :
    letI := lChartedSpace (saFamily T v)
    saVal T v ((saMarkedChart T v hT j).toPartialEquiv p) =
      TorusNeighborhood.innerOpenPoint T v j (annulusMark p hp) := by
  let := lChartedSpace (saFamily T v)
  change saVal T v ((lChartDiffeo (saFamily T v) (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).toPartialEquiv
    (markFwd _ _ p)) = _
  rw [lChartDiffeo_apply (saFamily T v) (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j)))) _
    (markFwd_wSrc T v hT j hp)]
  exact gMap_markFwd T v j hp

theorem dir_circle (z : Circle) : dir (z : ℂ) = z := by
  apply Circle.ext
  rw [dir_coe (Circle.coe_ne_zero z), Circle.norm_coe, Complex.ofReal_one, div_one]

/-- At unit pairs the marking reads the angles and zero radial parameters: the SAME `innerTorPoint`. -/
theorem innerOpenPoint_unit (z β : Circle) :
    TorusNeighborhood.innerOpenPoint T v j (annulusMark ((z : ℂ), (β : ℂ)) (unit_mem_annulus z β)) =
      TorusNeighborhood.innerTorPoint T v j (z, β) := by
  unfold TorusNeighborhood.innerOpenPoint TorusNeighborhood.innerTorPoint annulusMark
  congr 1
  refine Prod.ext (Prod.ext (dir_circle z) (dir_circle β)) (Subtype.ext ?_)
  simp

/-- The original marked cut, as the native cut of the marked chart, in the SAME footprint. -/
def cutMap (β : Circle) : C(Circle, saSet T v) :=
  letI := lChartedSpace (saFamily T v)
  ⟨fun z => (saMarkedChart T v hT j).toPartialEquiv ((z : ℂ), (β : ℂ)),
    (saMarkedChart T v hT j).contMDiffOn.continuousOn.comp_continuous
      (by fun_prop : Continuous fun z : Circle => ((z : ℂ), (β : ℂ)))
      (fun z => saMarkedChart_source T hT v j (unit_mem_annulus z β))⟩

theorem cutMap_apply (β z : Circle) : saVal T v (cutMap T hT v j β z) = TorusNeighborhood.innerTorPoint T v j (z, β) :=
  (saMarkedChart_apply T hT v j (unit_mem_annulus z β)).trans (innerOpenPoint_unit T v j z β)

end cut

/-! ### Explicit local radial tori `(7/64, ρ)` -/

section radial

/-- The interpolated second radius, from `23/128` (the retraction at `1/8`) to `24/128 = faceRadius`. -/
def rad (r : I) : ℝ := 23 / 128 + (r : ℝ) / 128

theorem rad_pos (r : I) : 0 < rad r := by unfold rad; linarith [r.2.1]
theorem rad_le (r : I) : rad r ≤ 1 / 4 := by unfold rad; linarith [r.2.2]

/-- Realization coordinates with radii `(7/64, ρ)` and the original angles. -/
def radialAmbient (ρ : ℝ) (u : Circle × Circle) : KinkyPlumbing.Ambient :=
  ((7 / 64 : ℝ) • (u.1 : ℂ), ρ • (u.2 : ℂ))

theorem radialAmbient_mem {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 4) (u : Circle × Circle) :
    radialAmbient ρ u ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  constructor
  · change ‖(7 / 64 : ℝ) • (u.1 : ℂ)‖ ≤ normalRadius
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num [normalRadius]
  · change ‖ρ • (u.2 : ℂ)‖ ≤ portRadius
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0]
    have : portRadius = 1 / 4 := by norm_num [portRadius]
    rw [this]; exact h1

/-- The local patch point of radii `(7/64, rad r)`. -/
def radialPatch (negative : Bool) (r : I) (u : Circle × Circle) : GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨radialAmbient (rad r) u, radialAmbient_mem (rad_pos r).le (rad_le r) u⟩

theorem realization_radialPatch (negative : Bool) (r : I) (u : Circle × Circle) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) (radialPatch negative r u) =
      radialAmbient (rad r) u := by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _)
    ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm ⟨radialAmbient (rad r) u, _⟩) :
      KinkyPlumbing.Ambient) = _
  rw [Homeomorph.apply_symm_apply]

theorem continuous_radialPatch (negative : Bool) :
    Continuous (fun p : I × (Circle × Circle) => radialPatch negative p.1 p.2) := by
  unfold radialPatch
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative _).symm.continuous.comp
  apply Continuous.subtype_mk
  unfold radialAmbient rad
  fun_prop

/-- The fixed SDR time `1/8`. -/
def s8 : I := ⟨1 / 8, by norm_num, by norm_num⟩

/-- **Exact SDR radii.** At time `1/8` the original face torus `(1/8, 3/16)` goes to `(7/64, 23/128)`: the
coefficients at `(1/8, 3/16)` are `0` and `2/3` (`C = 2`). -/
theorem push_circlePatch (negative : Bool) (u : Circle × Circle) :
    GlobalPlumbingRetraction.localHomotopy negative (s8, circlePatch negative u) = radialPatch negative 0 u := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy negative (s8, circlePatch negative u)) =
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) (radialPatch negative 0 u)
  rw [realization_localHomotopy, realization_circlePatch, realization_radialPatch]
  have hn : normalRadius = 1 / 8 := by norm_num [normalRadius]
  have hf : faceRadius = 3 / 16 := by rw [faceRadius, ThreeStageMeridian.gap_val, hn]; norm_num
  have hC : GlobalPlumbingRetraction.C = 2 := by norm_num [GlobalPlumbingRetraction.C, portRadius, normalRadius]
  have h1 : ‖(circleAmbient u).1‖ = 1 / 8 := by
    change ‖normalRadius • (u.1 : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, hn]; norm_num
  have h2 : ‖(circleAmbient u).2‖ = 3 / 16 := by
    change ‖faceRadius • (u.2 : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, hf]; norm_num
  have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (1 / 8) (3 / 16) = 0 := by
    rw [hC]; unfold LocalPlumbingRetraction.coefficient; norm_num
  have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (3 / 16) (1 / 8) = 2 / 3 := by
    rw [hC]; unfold LocalPlumbingRetraction.coefficient; norm_num
  have hs : ((s8 : I) : ℝ) = 1 / 8 := rfl
  refine Prod.ext ?_ ?_
  · rw [homotopyAmbient_fst, h1, h2, hc1, hs]
    change _ • (normalRadius • (u.1 : ℂ)) = (7 / 64 : ℝ) • (u.1 : ℂ)
    rw [smul_smul, hn]; norm_num
  · rw [homotopyAmbient_snd, h1, h2, hc2, hs]
    change _ • (faceRadius • (u.2 : ℂ)) = rad 0 • (u.2 : ℂ)
    rw [smul_smul, hf]
    unfold rad
    norm_num

end radial

/-! ### The radial tori in the SAME footprint -/

section block

variable (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))

/-- A non-boundary depth-one point off the core, as a point of the SAME footprint (depth-one interior). -/
def toSa (x : FiniteKinkPlumbing.Space (T.sign 1 v)) (hc : x ∉ FiniteKinkRetraction.coreSet (T.sign 1 v))
    (hi : x ∈ blockInterior (T.sign 1 v)) : saSet T v :=
  ⟨⟨blockIn T 1 v x, child_mem T v x hc⟩, Or.inl (Or.inl (Or.inl ⟨x, hi, rfl⟩))⟩

def radialPoint (r : I) (u : Circle × Circle) : FiniteKinkPlumbing.Space (T.sign 1 v) :=
  FiniteKinkPlumbing.localInclusion (T.sign 1 v) j (radialPatch (T.sign 1 v j) r u)

theorem radialPoint_interior (r : I) (u : Circle × Circle) : radialPoint T v j r u ∈ blockInterior (T.sign 1 v) := by
  unfold radialPoint
  rw [localInclusion_interior_iff, realization_radialPatch]
  left
  change ‖(7 / 64 : ℝ) • (u.1 : ℂ)‖ < normalRadius
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num)]
  norm_num [normalRadius]

theorem radialPoint_not_core (r : I) (u : Circle × Circle) :
    radialPoint T v j r u ∉ FiniteKinkRetraction.coreSet (T.sign 1 v) := by
  unfold radialPoint
  apply local_not_core
  · rw [realization_radialPatch]
    exact smul_ne_zero (by norm_num) (Circle.coe_ne_zero u.1)
  · rw [realization_radialPatch]
    exact smul_ne_zero (rad_pos r).ne' (Circle.coe_ne_zero u.2)

/-- The radial family of tori, all in the depth-one interior of the SAME footprint. -/
def radialTorus : C(I × (Circle × Circle), saSet T v) :=
  ⟨fun p => toSa T v (radialPoint T v j p.1 p.2) (radialPoint_not_core T v j p.1 p.2) (radialPoint_interior T v j p.1 p.2),
    (((blockIn T 1 v).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ j).continuous.comp
      (continuous_radialPatch _))).subtype_mk _).subtype_mk _⟩

def torAt (r : I) : C(Circle × Circle, saSet T v) :=
  ⟨fun u => radialTorus T v j (r, u), (radialTorus T v j).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- **The interpolation ends on the ORIGINAL `innerTorPoint`** (radii `(7/64, 24/128)`). -/
theorem torAt_one (u : Circle × Circle) :
    saVal T v (torAt T v j 1 u) = TorusNeighborhood.innerTorPoint T v j u := by
  change blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j (radialPatch (T.sign 1 v j) 1 u)) = _
  unfold TorusNeighborhood.innerTorPoint TorusNeighborhood.collarPoint radialPatch
  congr 3
  apply Subtype.ext
  change radialAmbient (rad 1) u = TorusNeighborhood.collarAmbient u TorusNeighborhood.innerCentre
  have hn : normalRadius = 1 / 8 := by norm_num [normalRadius]
  have hf : faceRadius = 3 / 16 := by rw [faceRadius, ThreeStageMeridian.gap_val, hn]; norm_num
  unfold radialAmbient rad TorusNeighborhood.collarAmbient TorusNeighborhood.innerCentre
  rw [hn, hf]
  refine Prod.ext ?_ ?_
  · change (7 / 64 : ℝ) • (u.1 : ℂ) = (1 / 8 + -(TorusNeighborhood.collarWidth / 2)) • (u.1 : ℂ)
    norm_num [TorusNeighborhood.collarWidth]
  · change (23 / 128 + ((1 : I) : ℝ) / 128) • (u.2 : ℂ) = (3 / 16 + 0) • (u.2 : ℂ)
    norm_num

end block

/-! ### The SDR-pushed transport -/

section transport

variable (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))

/-- The block-level point underlying the ORIGINAL `childTransport`. -/
def transportPoint (p : I × loopCircle) : FiniteKinkPlumbing.Space (T.sign 1 v) :=
  CassonDesignRealization.ArbitraryFinite.block (T.sign 1 v) j
    ((transportFun_periodic (T.sign 1 v j) (childScale (T.sign 1 v) j) (childScale_width _ _)
      (childScale_pos _ _) p.1).lift p.2)

theorem blockIn_transportPoint (p : I × loopCircle) :
    blockIn T 1 v (transportPoint T v j p) = (childTransport T v j p).val := rfl

theorem continuous_transportPoint : Continuous (transportPoint T v j) :=
  (DistinguishedTorus.isEmbedding_blockIn T 1 v).isInducing.continuous_iff.mpr
    (continuous_subtype_val.comp (childTransport T v j).continuous)

theorem transportPoint_good (p : I × loopCircle) :
    transportPoint T v j p ∈ FiniteKinkBoundary.boundarySet (T.sign 1 v) ∧
      ∀ a, transportPoint T v j p ≠ FiniteKinkPlumbing.outerMark (T.sign 1 v) a := by
  obtain ⟨τ, θ⟩ := p
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨(transport_good (T.sign 1 v) j _ (childScale_width _ _) (childScale_pos _ _) (childScale_tube _ _) (τ, φ)).1,
    block_ne_outerMark (T.sign 1 v) j _⟩

def pushPoint (p : I × loopCircle) : FiniteKinkPlumbing.Space (T.sign 1 v) :=
  FiniteKinkRetraction.homotopyFun (T.sign 1 v) (s8, transportPoint T v j p)

theorem pushPoint_props (p : I × loopCircle) :
    pushPoint T v j p ∉ FiniteKinkRetraction.coreSet (T.sign 1 v) ∧
      pushPoint T v j p ∈ blockInterior (T.sign 1 v) := by
  have h := track_props (T.sign 1 v) _ (transportPoint_good T v j p).1 (transportPoint_good T v j p).2 s8
  exact ⟨h.1 (by change (1 / 8 : ℝ) < 1; norm_num), h.2 (by change (0 : ℝ) < 1 / 8; norm_num)⟩

/-- **The transport pushed by the ORIGINAL retraction at time `1/8`: a free homotopy in the SAME footprint.** -/
def pushedTransport : C(I × loopCircle, saSet T v) :=
  ⟨fun p => toSa T v (pushPoint T v j p) (pushPoint_props T v j p).1 (pushPoint_props T v j p).2,
    (((blockIn T 1 v).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
      (continuous_const.prodMk (continuous_transportPoint T v j)))).subtype_mk _).subtype_mk _⟩

/-- The crossing angles of the original transport. -/
abbrev α₀ : Circle := Circle.exp (childCross (T.sign 1 v) j).1
abbrev β₀ : Circle := Circle.exp (childCross (T.sign 1 v) j).2

theorem pushedTransport_zero (θ : loopCircle) :
    pushedTransport T v j (0, θ) = lineLoop (torAt T v j 0) (α₀ T v j) (β₀ T v j) (epsZ (T.sign 1 v j)) 0 θ := by
  have he : transportPoint T v j (0, θ) = FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
      (circlePatch (T.sign 1 v j) (α₀ T v j * phaseCoordinate θ ^ epsZ (T.sign 1 v j),
        β₀ T v j * phaseCoordinate θ ^ (0 : ℤ))) :=
    (DistinguishedTorus.isEmbedding_blockIn T 1 v).injective (congrArg Subtype.val (childTransport_zero T v j θ))
  apply Subtype.ext; apply Subtype.ext
  change blockIn T 1 v (FiniteKinkRetraction.homotopyFun (T.sign 1 v) (s8, transportPoint T v j (0, θ))) =
    blockIn T 1 v (radialPoint T v j 0 _)
  rw [he, FiniteKinkRetraction.homotopyFun_local, push_circlePatch]
  rfl

theorem pushedTransport_one (θ : loopCircle) :
    pushedTransport T v j (1, θ) = lineLoop (torAt T v j 0) (α₀ T v j) (β₀ T v j) 0 1 θ := by
  have he : transportPoint T v j (1, θ) = FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
      (circlePatch (T.sign 1 v j) (α₀ T v j * phaseCoordinate θ ^ (0 : ℤ), β₀ T v j * phaseCoordinate θ ^ (1 : ℤ))) :=
    (DistinguishedTorus.isEmbedding_blockIn T 1 v).injective (congrArg Subtype.val (childTransport_one T v j θ))
  apply Subtype.ext; apply Subtype.ext
  change blockIn T 1 v (FiniteKinkRetraction.homotopyFun (T.sign 1 v) (s8, transportPoint T v j (1, θ))) =
    blockIn T 1 v (radialPoint T v j 0 _)
  rw [he, FiniteKinkRetraction.homotopyFun_local, push_circlePatch]
  rfl

end transport


/-- **First frozen target.** -/
theorem originalCutStartsInSeam_holds : originalCutStartsInSeamTarget :=
  fun T hT v j β => ⟨cutMap T hT v j β, cutMap_apply T hT v j β⟩

/-! ### The basepoint track: an SDR cylinder onto the corrected child longitude -/

section track

variable (T : LevelTree) (u : Vertex T 2)

/-- The ORIGINAL attaching point of the child generator longitude in the parent block. -/
def attachPoint (θ : loopCircle) : FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 u).1) :=
  CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 u).1) (fun _ => T.kinkCount 2 u) (T.children 1 u).2
    ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 u)).symm
      (faceTheta (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) + θ), longitudeNormal)

/-- Through the ORIGINAL `Edge.seam` it is the corrected child longitude `depthTwoLoop`. -/
theorem blockIn_attachPoint (θ : loopCircle) :
    blockIn T 1 (T.children 1 u).1 (attachPoint T u θ) = (depthTwoLoop T u θ).val :=
  seam_one T u _

theorem continuous_attachPoint : Continuous (attachPoint T u) := by
  refine (DistinguishedTorus.isEmbedding_blockIn T 1 _).isInducing.continuous_iff.mpr ?_
  have h : (blockIn T 1 (T.children 1 u).1 ∘ attachPoint T u) = fun θ => (depthTwoLoop T u θ).val :=
    funext (blockIn_attachPoint T u)
  rw [h]
  exact continuous_subtype_val.comp (depthTwoLoop T u).continuous

theorem attachPoint_good (θ : loopCircle) :
    attachPoint T u θ ∈ FiniteKinkBoundary.boundarySet (T.sign 1 (T.children 1 u).1) ∧
      ∀ a, attachPoint T u θ ≠ FiniteKinkPlumbing.outerMark (T.sign 1 (T.children 1 u).1) a :=
  ⟨CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _, explicitAttach_ne_outerMark _ _ _ _⟩

theorem transportPoint_track (τ : I) :
    transportPoint T (T.children 1 u).1 (T.children 1 u).2 (τ, 0) = attachPoint T u ((τ : ℝ) : loopCircle) :=
  (DistinguishedTorus.isEmbedding_blockIn T 1 _).injective (childTransport_track T _ _ (T.kinkCount 2 u) τ)

/-- The cylinder time `ρ/8`. -/
def sc (ρ : I) : I := ⟨1 / 8 * (ρ : ℝ), by constructor <;> nlinarith [ρ.2.1, ρ.2.2]⟩

theorem continuous_sc : Continuous sc := (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem sc_zero : sc 0 = 0 := Subtype.ext (by simp [sc])
theorem sc_one : sc 1 = s8 := Subtype.ext (by simp [sc, s8])

def cylPoint (ρ : I) (θ : loopCircle) : FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 u).1) :=
  FiniteKinkRetraction.homotopyFun _ (sc ρ, attachPoint T u θ)

theorem cylPoint_not_core (ρ : I) (θ : loopCircle) :
    cylPoint T u ρ θ ∉ FiniteKinkRetraction.coreSet (T.sign 1 (T.children 1 u).1) :=
  (track_props _ _ (attachPoint_good T u θ).1 (attachPoint_good T u θ).2 (sc ρ)).1
    (by change 1 / 8 * (ρ : ℝ) < 1; nlinarith [ρ.2.2])

theorem cylPoint_mem (ρ : I) (θ : loopCircle) :
    blockIn T 1 (T.children 1 u).1 (cylPoint T u ρ θ) ∈ threeStagePrefix T \ lowSpine T :=
  child_mem T _ _ (cylPoint_not_core T u ρ θ)

/-- **Every time of the cylinder is in the SAME footprint.** Time zero is the corrected child seam point with normal
norm `meridianRadius < normalRadius` (`seam_mem_saSet`); positive time is a depth-one interior point
(`track_props`). -/
theorem cylPoint_mem_saSet (ρ : I) (θ : loopCircle) :
    (⟨_, cylPoint_mem T u ρ θ⟩ : ThreeStageLowSpineComplement T) ∈ saSet T (T.children 1 u).1 := by
  rcases eq_or_lt_of_le ρ.2.1 with h0 | h0
  · have hρ : ρ = 0 := Subtype.ext h0.symm
    subst hρ
    let b : FiniteKinkPorts.OuterTorus (T.kinkCount 2 u) :=
      ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 u)).symm
        (faceTheta (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) + θ), longitudeNormal)
    have hb : ‖(b.2 : ℂ)‖ < normalRadius := by
      change ‖((meridianRadius : ℝ) : ℂ)‖ < normalRadius
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [meridianRadius, normalRadius])]
      norm_num [meridianRadius, normalRadius]
    have hval : blockIn T 1 (T.children 1 u).1 (cylPoint T u 0 θ) =
        blockIn T 2 u (FiniteCorrectedOuterMark.correctedMark (T.sign 2 u) b) := by
      unfold cylPoint
      rw [sc_zero, FiniteKinkRetraction.homotopyFun_zero]
      exact seam_one T u b
    have he : (⟨_, cylPoint_mem T u 0 θ⟩ : ThreeStageLowSpineComplement T) =
        ⟨_, depth2_mem T u (FiniteCorrectedOuterMark.correctedMark (T.sign 2 u) b)⟩ := Subtype.ext hval
    rw [he]
    exact seam_mem_saSet T _ u rfl b hb _
  · exact Or.inl (Or.inl (Or.inl ⟨_, (track_props _ _ (attachPoint_good T u θ).1 (attachPoint_good T u θ).2
      (sc ρ)).2 (by change (0 : ℝ) < 1 / 8 * (ρ : ℝ); positivity), rfl⟩))

/-- The SDR cylinder of the basepoint track, from the corrected child longitude to the pushed track. -/
def cylinder : C(I × loopCircle, saSet T (T.children 1 u).1) :=
  ⟨fun p => ⟨⟨_, cylPoint_mem T u p.1 p.2⟩, cylPoint_mem_saSet T u p.1 p.2⟩,
    (((blockIn T 1 _).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
      ((continuous_sc.comp continuous_fst).prodMk ((continuous_attachPoint T u).comp continuous_snd)))).subtype_mk _).subtype_mk _⟩

/-- The pushed basepoint track. -/
def trackLoop : C(loopCircle, saSet T (T.children 1 u).1) :=
  ⟨fun θ => cylinder T u (1, θ), (cylinder T u).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem trackLoop_eq (τ : I) :
    trackLoop T u ((τ : ℝ) : loopCircle) = pushedTransport T (T.children 1 u).1 (T.children 1 u).2 (τ, 0) := by
  apply Subtype.ext; apply Subtype.ext
  change blockIn T 1 _ (FiniteKinkRetraction.homotopyFun _ (sc 1, attachPoint T u ((τ : ℝ) : loopCircle))) =
    blockIn T 1 _ (FiniteKinkRetraction.homotopyFun _ (s8, transportPoint T _ _ (τ, 0)))
  rw [sc_one, transportPoint_track]

/-- **The pushed basepoint track is null in the SAME footprint**: the cylinder carries it to the corrected child
longitude, which the proved working-space contraction `depthTwoContractionInSeam_holds` contracts. -/
theorem trackLoop_null : (trackLoop T u).Nullhomotopic := by
  obtain ⟨-, F, -, hF0, hF1⟩ :=
    ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds T (T.children 1 u).1 u rfl
  let D₀ : C(loopCircle, saSet T (T.children 1 u).1) :=
    ⟨fun θ => F (0, θ), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hD₀ : D₀.Nullhomotopic :=
    ⟨F (1, 0), ⟨{ toContinuousMap := F, map_zero_left := fun θ => rfl, map_one_left := fun θ => hF1 θ }⟩⟩
  let K : ContinuousMap.Homotopy D₀ (trackLoop T u) :=
    { toContinuousMap := cylinder T u
      map_zero_left := fun θ => by
        apply Subtype.ext; apply Subtype.ext
        change blockIn T 1 _ (FiniteKinkRetraction.homotopyFun _ (sc 0, attachPoint T u θ)) = saVal T _ (F (0, θ))
        rw [sc_zero, FiniteKinkRetraction.homotopyFun_zero, blockIn_attachPoint, hF0]
      map_one_left := fun θ => rfl }
  exact nullhomotopic_of_homotopic ⟨K.symm⟩ hD₀

end track

/-! ### Assembly: torus algebra in the SAME footprint, then the radial interpolation -/

section assembly

variable (T : LevelTree) (u : Vertex T 2)

/-- The signed child line loops of the ORIGINAL inner torus are null in the SAME footprint. -/
theorem child_line_null (α β : Circle) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    (lineLoop (torAt T (T.children 1 u).1 (T.children 1 u).2 1) α β
      (-epsZ (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) * k) k).Nullhomotopic := by
  have h0 := lineLoop_null (torAt T (T.children 1 u).1 (T.children 1 u).2 0) (α₀ T _ _) (β₀ T _ _)
    (epsZ (T.sign 1 (T.children 1 u).1 (T.children 1 u).2)) (pushedTransport T _ _)
    (pushedTransport_zero T _ _) (pushedTransport_one T _ _) (trackLoop T u) (trackLoop_eq T u)
    (trackLoop_null T u) α β k hk
  refine nullhomotopic_of_homotopic ⟨{
    toFun := fun x => radialTorus T (T.children 1 u).1 (T.children 1 u).2 (σ x.1,
      (α * phaseCoordinate x.2 ^ (-epsZ (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) * k),
        β * phaseCoordinate x.2 ^ k))
    continuous_toFun := (radialTorus T _ _).continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      ((continuous_const.mul ((continuous_phase_zpow _).comp continuous_snd)).prodMk
        (continuous_const.mul ((continuous_phase_zpow _).comp continuous_snd))))
    map_zero_left := fun θ => by
      change radialTorus T _ _ (σ 0, _) = radialTorus T _ _ (1, _)
      rw [symm_zero]
    map_one_left := fun θ => by
      change radialTorus T _ _ (σ 1, _) = radialTorus T _ _ (0, _)
      rw [symm_one] }⟩ h0

theorem main_u (α β : Circle) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    ∃ H : C(I × loopCircle, saSet T (T.children 1 u).1),
      (∀ θ, saVal T (T.children 1 u).1 (H (0, θ)) = TorusNeighborhood.innerTorPoint T (T.children 1 u).1
        (T.children 1 u).2 (α * phaseCoordinate θ ^ (-epsZ (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) * k),
          β * phaseCoordinate θ ^ k)) ∧
      ∀ θ, H (1, θ) = H (1, 0) := by
  obtain ⟨y, ⟨Hm⟩⟩ := child_line_null T u α β k hk
  exact ⟨Hm.toContinuousMap, fun θ => (congrArg (saVal T _) (Hm.apply_zero θ)).trans (torAt_one T _ _ _),
    fun θ => (Hm.apply_one θ).trans (Hm.apply_one 0).symm⟩

end assembly

/-- **Second frozen target.** -/
theorem interiorChildLineNullity_holds : interiorChildLineNullityTarget := by
  intro T _ v j α β k hk
  have hu : T.children 1 ((T.children 1).symm ⟨v, j⟩) = ⟨v, j⟩ := Equiv.apply_symm_apply _ _
  have h := main_u T ((T.children 1).symm ⟨v, j⟩) α β k hk
  rw [hu] at h
  exact h

end Poincare4D.ActualCassonMarkedNullityNextSpec
