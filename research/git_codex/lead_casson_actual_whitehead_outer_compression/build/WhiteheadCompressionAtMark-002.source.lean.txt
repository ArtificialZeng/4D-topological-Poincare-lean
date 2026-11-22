import WhiteheadOuterCompression
import ActualUnaryOuterGroup

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum

open Set Topology CategoryTheory DifferentialGeometry.Topology

open DifferentialGeometry.Topology.PiecewiseLinear

local instance (priority := 2000) {N : ℕ} : DecidableEq (EuclideanSpace ℝ (Fin N)) :=
  Classical.decEq _

/-- The marked outside and the produced PL disk use the same presentation. -/
theorem WhiteheadExteriorTriangulation.outerMark_isPolyhedron {b : Bool}
    (T : WhiteheadExteriorTriangulation b) :
    IsPolyhedron (Subtype.val '' (T.homeo ⁻¹' range (actualOuterBoundary b))) := by
  have he : Subtype.val '' (T.homeo ⁻¹' range (actualOuterBoundary b)) = T.Outer := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (T.outer_iff x).mpr ((range_actualOuterBoundary b).subset hx)
    · intro hy
      let x : T.K.space := ⟨y, T.outer_subset hy⟩
      exact ⟨x, (range_actualOuterBoundary b).superset ((T.outer_iff x).mp hy), rfl⟩
  let : Finite T.K.faces := T.finite_faces
  let : Finite T.Bd.faces := (boundaryComplex_faces_finite 3 T.K).to_subtype
  let : Finite (connectedComponentComplex T.Bd T.markedComponent).faces :=
    (connectedComponentComplex_faces_finite T.Bd T.markedComponent).to_subtype
  rw [he]
  exact isPolyhedron_space (connectedComponentComplex T.Bd T.markedComponent)

private def pathIso {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y := (Groupoid.isoEquivHom ..).symm ⟦p⟧

private theorem map_baseChange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (p : Path x y) (u : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x u) := by
  have he : (FundamentalGroupoid.map f).mapIso (pathIso p) = pathIso (p.map f.continuous) := by
    apply Iso.ext
    rfl
  change (FundamentalGroupoid.map f).mapEnd _ ((pathIso p).conj u) =
    (pathIso (p.map f.continuous)).conj ((FundamentalGroupoid.map f).mapEnd _ u)
  rw [← he]
  apply End.ext
  change (FundamentalGroupoid.map f).map ((pathIso p).inv ≫ u.asHom ≫ (pathIso p).hom) =
    (FundamentalGroupoid.map f).map (pathIso p).inv ≫
      (FundamentalGroupoid.map f).map u.asHom ≫ (FundamentalGroupoid.map f).map (pathIso p).hom
  simp only [Functor.map_comp]

/-- The actual disk trace becomes a nonzero power of the specified meridian
at the original basepoint, along any path from the trace basepoint. -/
theorem actualOuterCompression_meridian_at_mark {b : Bool}
    {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk, prototypeExterior b)}
    (hd : IsActualOuterCompression b T d) :
    ∃ γ : freeLoop OuterPhases, (actualOuterBoundary b).comp γ = diskTrace d ∧
      ∀ p : Path (γ 0) innerPeripheralPhaseBase, ∃ k : ℤ, k ≠ 0 ∧
        FundamentalGroup.fundamentalGroupMulEquivOfPath p (outerBoundaryLoopClass γ) =
          innerMeridianClass ^ k ∧ actualOuterMeridian b ^ k = 1 := by
  obtain ⟨-, -, -, -, -, γ, -, htrace, hlong, hmer⟩ := hd
  refine ⟨γ, htrace, fun p => ?_⟩
  let u := outerBoundaryLoopClass γ
  let a := FundamentalGroup.fundamentalGroupMulEquivOfPath p u
  have hnot : a ≠ 1 := by
    intro h
    apply hmer
    have hu : u = 1 := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective
      (h.trans (map_one _).symm)
    rw [show outerBoundaryLoopClass γ = 1 from hu, map_one]
  have he : FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase a = 1 := by
    change FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) = 1
    rw [map_baseChange]
    have hnull : ((actualOuterBoundary b).comp γ).Nullhomotopic := by
      rw [htrace]
      exact diskTrace_nullhomotopic d
    rw [show FundamentalGroup.map (actualOuterBoundary b) (γ 0) u = 1 from
      map_outerBoundaryLoopClass_eq_one (actualOuterBoundary b) γ hnull, map_one]
  let k := (secondPhaseWind innerPeripheralPhaseBase a).toAdd
  obtain ⟨h₁, h₂⟩ := (actualOuterBoundary_null_iff b a).mp he
  have ha := innerPeripheral_generators a
  rw [h₁] at ha
  have ha' : a = innerMeridianClass ^ k := by simpa using ha
  refine ⟨k, ?_, ha', h₂⟩
  intro hk
  exact hnot (by simpa [hk] using ha')

end Poincare4D.ActualDesignDatum

namespace Poincare4D.ActualFrontier

open Set Topology DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualDesignDatum

/-- The exact common outer mark of the original unary shell uses the
same signed prototype kernel and the same exterior disk. -/
theorem adjacentSignedShellOuterMark_compression (h252 : BoundaryLoop252)
    (T : LevelTree) (b : End T) (n : ℕ)
    (hn : T.kinkCount n (b.val n) = 1) (hn' : T.kinkCount (n+1) (b.val (n+1)) = 1)
    (P : WhiteheadExteriorTriangulation (xor (signedBranchPortSign T b (n+1)) true))
    (h : ¬ Function.Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b n hn) innerPeripheralBase)) :
    ∃ d : C(closedDisk, prototypeExterior (xor (signedBranchPortSign T b (n+1)) true)),
      IsActualOuterCompression (xor (signedBranchPortSign T b (n+1)) true) P d := by
  apply actualOuterCompression_of_not_injective h252 _ P
  rwa [actualOuterBoundary_pi1_injective_iff,
    ← adjacentSignedShellOuterMark_pi1_injective_iff T b n hn hn']


/-- The resulting disk in the physical unary shell uses the common outer mark
of the adjacent shells, with the same parent and deleted child. -/
theorem adjacentSignedShellOuterMark_physical_disk (h252 : BoundaryLoop252)
    (T : LevelTree) (b : End T) (n : ℕ)
    (hn : T.kinkCount n (b.val n) = 1) (hn' : T.kinkCount (n+1) (b.val (n+1)) = 1)
    (P : WhiteheadExteriorTriangulation (xor (signedBranchPortSign T b (n+1)) true))
    (h : ¬ Function.Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b n hn) innerPeripheralBase)) :
    ∃ d : C(closedDisk, signedClosedShell T b (n+1)),
      IsEmbedding (fun z : closedDisk => (d z).val) ∧
      (∀ z : closedDisk, d z ∈ range (adjacentSignedShellOuterMark T b n hn) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∃ γ : freeLoop InnerBoundaryParameters, Function.Injective γ ∧
        (adjacentSignedShellOuterMark T b n hn).comp γ = diskTrace d ∧ ¬ γ.Nullhomotopic := by
  obtain ⟨d₀, hd₀, -, hbd, -, -, γ₀, hγ₀, htrace, -, hmer⟩ :=
    adjacentSignedShellOuterMark_compression h252 T b n hn hn' P h
  let s := xor (signedBranchPortSign T b (n+1)) true
  let E := signedClosedShellHomeomorph T b (n+1) hn'
  let M := adjacentOuterPhaseChart (signedBranchPortSign T b n)
  let φ : C(_, signedClosedShell T b (n+1)) := ⟨E, E.continuous⟩
  let d := φ.comp d₀
  let ψ : C(OuterPhases, InnerBoundaryParameters) := ⟨M.symm, M.symm.continuous⟩
  let γ := ψ.comp γ₀
  have hfac := adjacentSignedShellOuterMark_factors T b n hn hn'
  have hd : IsEmbedding (fun z : closedDisk => (d z).val) := by
    apply ((continuous_subtype_val.comp d.continuous).isClosedEmbedding ?_).isEmbedding
    intro x y he
    apply hd₀.injective
    have e := E.injective (Subtype.ext he)
    exact congrArg (Subtype.val : prototypeExterior s → _) e
  refine ⟨d, hd, ?_, γ, M.symm.injective.comp hγ₀, ?_, ?_⟩
  · intro z
    rw [← hbd z, ← range_actualOuterBoundary]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨M q, E.injective ?_⟩
      have hh := congrArg (fun f : C(InnerBoundaryParameters, signedClosedShell T b (n+1)) => f q) hfac
      exact hh.symm.trans hq
    · rintro ⟨q, hq⟩
      refine ⟨M.symm q, ?_⟩
      have hh := congrArg (fun f : C(InnerBoundaryParameters, signedClosedShell T b (n+1)) => f (M.symm q)) hfac
      change _ = E (actualOuterBoundary s (M (M.symm q))) at hh
      rw [M.apply_symm_apply] at hh
      exact hh.trans (congrArg E hq)
  · apply ContinuousMap.ext
    intro θ
    rw [hfac]
    change E (actualOuterBoundary s (M (M.symm (γ₀ θ)))) = E (d₀ (diskBoundary θ))
    rw [M.apply_symm_apply]
    exact congrArg E (congrArg (fun f : freeLoop (prototypeExterior s) => f θ) htrace)
  · intro hγ
    let m : C(InnerBoundaryParameters, OuterPhases) := ⟨M, M.continuous⟩
    have he : m.comp γ = γ₀ := ContinuousMap.ext (fun θ => M.apply_symm_apply (γ₀ θ))
    have hnul := hγ.comp_right m
    rw [he] at hnul
    apply hmer
    rw [(outerBoundaryLoopClass_eq_one_iff γ₀).mpr hnul, map_one]

end Poincare4D.ActualFrontier
