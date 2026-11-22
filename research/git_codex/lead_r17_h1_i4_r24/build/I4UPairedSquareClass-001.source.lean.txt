import I4UHalfCorePreserve
import I4TArchConnecting
import I4SPairedSquare
import I4SFullBoundaryDisk

/-!
# Connected-Frontier Paired Squares & Band-Confined Relative Disks (`I4UPairedSquareClass`)

Proves UNCONDITIONALLY (zero open hypotheses, standard axioms only):
1. `connected_frontier_class_has_frontier_loop`: on ANY closed neat compact-complement arch-free
   tail `X` with connected `frontier X` and a corner basepoint `x₀ ∈ frontierSide (minusSide n) X`,
   EVERY class `g : H₂(X, ∂⁻_n X; ℤ)` (including a cyclic generator of order `p₁ ⋯ p_k` for
   arbitrarily many primes!) lifts to a SINGLE frontier loop `γ : Path x₀ x₀` in `frontier X`
   whose homology class in `H₁(∂⁻_n X)` equals `∂ g` and whose image in `H₁(X)` vanishes.
2. `band_disk_of_paired_square`: ANY paired square `H : I × I → X` staying inside `B₂` with top
   edge `γ ⊆ frontier X`, bottom edge `δ ⊆ X ∩ B₂ ∩ V_s`, and vertical edges constant at `x₀`
   produces a SINGLE band-confined relative 2-disk `f : C(UnitDisk, X)` with `∀ z, (f z).val ∈ B₂`,
   boundary in `∂⁻_n X`, and relative homology class EXACTLY `g`!
3. `connected_frontier_class_has_band_paired_square_and_disk`: combines (1), `I4SPairedSquare`,
   and (2) under `BandRelPi1From (minusSide n) B₁ B₂ X`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I4T I5X
open Poincare4D.CircleHomologyWinding.HurewiczCompat
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem integralSingularHomologyMap_congr' {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (k : ℕ) {f g : C(A, B)} (h : f = g) :
    integralSingularHomologyMap k f = integralSingularHomologyMap k g := by
  subst h; rfl

private theorem loop_class_cast' {T : Type*} [TopologicalSpace T] {x y : T}
    (h : y = x) (g : Path x x) :
    integralLoopHomologyClass (g.cast h h) = integralLoopHomologyClass g := by
  subst y; rw [Path.cast_rfl_rfl]

/-- On a connected-frontier arch-free neat tail with a corner point `x₀`, EVERY class
`g ∈ H₂(X, ∂⁻_n X; ℤ)` lifts to a SINGLE loop `γ` in `frontier X` based at `x₀` whose homology
class in `H₁(∂⁻_n X)` equals `∂ g` and whose homology class in `H₁(X)` is `0`. -/
theorem connected_frontier_class_has_frontier_loop (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (hAF : I4ArchFree (minusSide n) X)
    (hConn : Subsingleton (ConnectedComponents (frontier X)))
    (x₀ : frontierSide (minusSide n) X)
    (g : integralRelativeHomology 2 (minusBoundary n X)) :
    let xF : frontier X := ⟨x₀.val, x₀.property.1⟩
    let iFMB : C(frontier X, minusBoundary n X) :=
      ⟨fun w => ⟨⟨w.val, (neat_isClosed N).frontier_subset w.property⟩, Or.inl w.property⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    let iFX : C(frontier X, X) :=
      ⟨fun w => ⟨w.val, (neat_isClosed N).frontier_subset w.property⟩,
        continuous_subtype_val.subtype_mk _⟩
    ∃ γ : Path xF xF,
      integralLoopHomologyClass (γ.map iFMB.continuous) =
        integralRelativeConnecting 1 (minusBoundary n X) g ∧
      integralLoopHomologyClass (γ.map iFX.continuous) = 0 := by
  intro xF iFMB iFX
  obtain ⟨b, hb⟩ := frontier_to_minusBoundary_surjective_of_archFree R n N hK hAF g
  let eFF : frontier X ≃ₜ frontierIn X :=
    { toFun := fun x => ⟨⟨x.val, (neat_isClosed N).frontier_subset x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let zIn := integralRelativeConnecting 1 (frontierIn X) b
  let z := integralSingularHomologyMap 1 ⟨eFF.symm, eFF.symm.continuous⟩ zIn
  have hz_MB : integralSingularHomologyMap 1 iFMB z =
      integralRelativeConnecting 1 (minusBoundary n X) g := by
    have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 (ContinuousMap.id X)
      (frontierIn_subset_minusBoundary n X)) b
    simp only [LinearMap.comp_apply] at hnat
    rw [hb] at hnat; rw [← hnat]; dsimp only [z, zIn]
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact LinearMap.congr_fun (integralSingularHomologyMap_congr' 1 (ContinuousMap.ext fun _ => rfl)) _
  have hz_X : integralSingularHomologyMap 1 iFX z = 0 := by
    have h0 : integralSingularHomologyMap 1 (singularSubspaceInclusion (frontierIn X)) zIn = 0 :=
      (integralRelative_exact_subspace 1 (frontierIn X) zIn).mpr ⟨b, rfl⟩
    dsimp only [z]; rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    rw [integralSingularHomologyMap_congr' 1 (ContinuousMap.ext fun _ => rfl :
      iFX.comp ⟨eFF.symm, eFF.symm.continuous⟩ = singularSubspaceInclusion (frontierIn X)), h0]
  let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
  let : PathConnectedSpace (frontier X) :=
    ⟨⟨xF⟩, fun u v => (connectedComponent_eq_iff_joined u v).mp
      (ConnectedComponents.coe_eq_coe.mp (hConn.allEq (ConnectedComponents.mk u) (ConnectedComponents.mk v)))⟩
  obtain ⟨α, hα⟩ := hurewiczOne_surjective xF (Multiplicative.ofAdd z)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep α.toPath
  have hγ_class : integralLoopHomologyClass γ = z := by
    have he : α = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
      congrArg FundamentalGroup.fromPath hγ.symm
    have hh := congrArg Multiplicative.toAdd hα; rwa [he, hurewiczOne_apply] at hh
  refine ⟨γ, ?_, ?_⟩
  · rw [← integralLoopHomologyClass_map, hγ_class, hz_MB]
  · rw [← integralLoopHomologyClass_map, hγ_class, hz_X]

/-- Any paired square `H : I × I → X` staying inside `B₂` (top edge `γ ⊆ frontier X` representing
`∂ g`, bottom edge in `X ∩ B₂ ∩ sideSet U (minusSide n)`, vertical edges constant at `x₀`)
produces a SINGLE continuous 2-disk `f : C(UnitDisk, X)` staying inside `B₂` with boundary in
`∂⁻_n X` and relative homology class EXACTLY `g`! -/
theorem band_disk_of_paired_square (R : OriginalRealization U) (n : ℕ)
    {X B₂ : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (x₀ : frontierSide (minusSide n) X)
    (g : integralRelativeHomology 2 (minusBoundary n X))
    (γ : Path (⟨x₀.val, x₀.property.1⟩ : frontier X) ⟨x₀.val, x₀.property.1⟩)
    (hγ_MB : integralLoopHomologyClass (γ.map (⟨fun w => ⟨⟨w.val, (neat_isClosed N).frontier_subset w.property⟩,
      Or.inl w.property⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩ :
      C(frontier X, minusBoundary n X)).continuous) =
        integralRelativeConnecting 1 (minusBoundary n X) g)
    (hγ_X : integralLoopHomologyClass (γ.map (⟨fun w => ⟨w.val, (neat_isClosed N).frontier_subset w.property⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(frontier X, X)).continuous) = 0)
    (H : C(unitInterval × unitInterval, X))
    (hHB : ∀ z, (H z).val ∈ B₂) (hH0 : ∀ t, (H (0, t)).val = (γ t).val)
    (hH1 : ∀ t, (H (1, t)).val ∈ sideSet U (minusSide n))
    (hHt0 : ∀ t, (H (t, 0)).val = x₀.val) (hHt1 : ∀ t, (H (t, 1)).val = x₀.val) :
    ∃ (f : C(UnitDisk, X)) (hf : MapsTo f unitDiskBoundary (minusBoundary n X))
      (c : integralRelativeHomology 2 unitDiskBoundary),
      (∀ z, (f z).val ∈ B₂) ∧ integralRelativeHomologyMap 2 f hf c = g := by
  let A := minusBoundary n X
  let S := tailMinusSide n X
  let XB := (X ∩ B₂ : Set (W U))
  let p₀ : S := ⟨⟨x₀.val, (neat_isClosed N).frontier_subset x₀.property.1⟩, x₀.property.2⟩
  let baseA : A := sideInMinus n X p₀
  let iFMB : C(frontier X, A) :=
    ⟨fun w => ⟨⟨w.val, (neat_isClosed N).frontier_subset w.property⟩, Or.inl w.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let iFX : C(frontier X, X) :=
    ⟨fun w => ⟨w.val, (neat_isClosed N).frontier_subset w.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let δ : Path p₀ p₀ :=
    ⟨⟨fun t => ⟨H (1, t), hH1 t⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      Subtype.ext (Subtype.ext (hHt0 1)), Subtype.ext (Subtype.ext (hHt1 1))⟩
  let jS : C(S, X) := singularSubspaceInclusion S
  have hγδ_X : (γ.map iFX.continuous).Homotopic (δ.map jS.continuous) :=
    ⟨{ toFun := fun q => H q, continuous_toFun := H.continuous
       map_zero_left := fun t => Subtype.ext (hH0 t), map_one_left := fun _ => rfl
       prop' := fun a t ht => by
         rcases ht with rfl | rfl
         · exact Subtype.ext ((hHt0 a).trans (by change x₀.val = (γ 0).val; rw [γ.source]))
         · exact Subtype.ext ((hHt1 a).trans (by change x₀.val = (γ 1).val; rw [γ.target])) }⟩
  have hδ_X : integralSingularHomologyMap 1 jS (integralLoopHomologyClass δ) = 0 := by
    rw [integralLoopHomologyClass_map, ← integralLoopHomologyClass_eq_of_homotopic hγδ_X, hγ_X]
  let δA := δ.map (sideInMinus n X).continuous
  have hδA_zero : integralLoopHomologyClass δA = 0 := by
    change integralLoopHomologyClass (δ.map (sideInMinus n X).continuous) = 0
    rw [← integralLoopHomologyClass_map]; exact side_h1_kernel_vanishes_in_minus R n N hK _ hδ_X
  have hδA_symm : integralLoopHomologyClass δA.symm = 0 := by
    have h0 := integralLoopHomologyClass_eq_of_homotopic (Path.Homotopic.trans_symm δA)
    rw [integralLoopHomologyClass_trans, hδA_zero, zero_add, integralLoopHomologyClass_refl] at h0
    exact h0
  let γA : Path baseA baseA := γ.map iFMB.continuous
  let lam : Path baseA baseA := γA.trans δA.symm
  have hlam_class : integralLoopHomologyClass lam = integralRelativeConnecting 1 A g := by
    rw [integralLoopHomologyClass_trans, hγ_MB, hδA_symm, add_zero]
  let xB : XB := ⟨x₀.val, (neat_isClosed N).frontier_subset x₀.property.1,
    by have h0 := hHB (0, 0); rwa [hHt0 0] at h0⟩
  have hγB_mem (t : unitInterval) : (γ t).val ∈ B₂ := by have h0 := hHB (0, t); rwa [hH0 t] at h0
  let γB : Path xB xB :=
    ⟨⟨fun t => ⟨(γ t).val, (neat_isClosed N).frontier_subset (γ t).property, hγB_mem t⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : frontier X => w.val) γ.source),
      Subtype.ext (congrArg (fun w : frontier X => w.val) γ.target)⟩
  let δB : Path xB xB :=
    ⟨⟨fun t => ⟨(H (1, t)).val, (H (1, t)).property, hHB (1, t)⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      Subtype.ext (hHt0 1), Subtype.ext (hHt1 1)⟩
  have hγδ_B : γB.Homotopic δB :=
    ⟨{ toFun := fun q => ⟨(H q).val, (H q).property, hHB q⟩
       continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
       map_zero_left := fun t => Subtype.ext (hH0 t), map_one_left := fun _ => Subtype.ext rfl
       prop' := fun a t ht => Subtype.ext (by
         rcases ht with rfl | rfl
         · exact (hHt0 a).trans (congrArg (fun w : frontier X => w.val) γ.source).symm
         · exact (hHt1 a).trans (congrArg (fun w : frontier X => w.val) γ.target).symm) }⟩
  obtain ⟨Hnull⟩ := (hγδ_B.hcomp (Path.Homotopic.refl δB.symm)).trans (Path.Homotopic.trans_symm δB)
  let A_B : Set XB := {w | w.val ∈ frontier X ∪ (X ∩ sideSet U (minusSide n))}
  let incAB : C(A_B, XB) := singularSubspaceInclusion A_B
  let toA : C(A_B, A) := ⟨fun w => ⟨⟨w.val.val, w.val.property.1⟩, w.property⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  let baseAB : A_B := ⟨xB, Or.inl x₀.property.1⟩
  let γAB : Path baseAB baseAB :=
    ⟨⟨fun t => ⟨γB t, Or.inl (γ t).property⟩, γB.continuous.subtype_mk _⟩,
      Subtype.ext γB.source, Subtype.ext γB.target⟩
  let δAB : Path baseAB baseAB :=
    ⟨⟨fun t => ⟨δB t, Or.inr ⟨(H (1, t)).property, hH1 t⟩⟩, δB.continuous.subtype_mk _⟩,
      Subtype.ext δB.source, Subtype.ext δB.target⟩
  let lamAB : Path baseAB baseAB := γAB.trans δAB.symm
  have hlam_eq : lamAB.map toA.continuous = lam := Path.ext (funext fun t => by
    change toA ((γAB.trans δAB.symm) t) = (γA.trans δA.symm) t
    simp only [Path.trans_apply, Path.symm_apply]; split_ifs <;> rfl)
  obtain ⟨gC, hgC⟩ := path_factors_through_collarTurn lamAB
  have hmap_eq : lamAB.map incAB.continuous = γB.trans δB.symm := Path.ext (funext fun t => by
    change incAB ((γAB.trans δAB.symm) t) = (γB.trans δB.symm) t
    simp only [Path.trans_apply, Path.symm_apply]; split_ifs <;> rfl)
  have Hnull' : (lamAB.map incAB.continuous).Homotopy (Path.refl xB) := hmap_eq.symm ▸ Hnull
  obtain ⟨J, _⟩ := free_circle_homotopy_of_based Hnull' (incAB.comp gC)
    (fun t => congrArg incAB (hgC t))
  let E : C(CollarCircle, CollarSphere) := ⟨collarCircleToSphere, collarCircleToSphere.continuous⟩
  let E' : C(CollarSphere, CollarCircle) :=
    ⟨collarCircleToSphere.symm, collarCircleToSphere.symm.continuous⟩
  let gS := gC.comp E'
  obtain ⟨fB, hfBS⟩ := fill_collar_sphere_of_homotopy (J.compContinuousMap E')
  let iBX : C(XB, X) := ⟨fun w => ⟨w.val, w.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let f : C(UnitDisk, X) := iBX.comp fB
  have hf : MapsTo f unitDiskBoundary A := fun z hz => by
    have h := hfBS ⟨z.val, hz⟩
    change fB z = incAB (gS ⟨z.val, hz⟩) at h
    change (iBX (fB z)) ∈ A; rw [h]; exact (gS ⟨z.val, hz⟩).property
  let bS : C(CollarSphere, unitDiskBoundary) :=
    ⟨fun z => ⟨sphereIntoDisk z, z.property⟩, sphereIntoDisk.continuous.subtype_mk _⟩
  let turn := collarTurnLoop.map E.continuous
  obtain ⟨c, hc⟩ := arch_exists_relative_h2_disk_class (integralLoopHomologyClass turn)
  have hc' : integralRelativeConnecting 1 unitDiskBoundary c =
      integralSingularHomologyMap 1 bS (integralLoopHomologyClass turn) := hc
  have hRes : (singularPairRestriction f hf).comp bS = toA.comp gS := by
    apply ContinuousMap.ext; intro z; apply Subtype.ext; apply Subtype.ext
    change (fB (sphereIntoDisk z)).val = (gS z).val.val; exact congrArg Subtype.val (hfBS z)
  have hcon := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf) c
  simp only [LinearMap.comp_apply] at hcon
  change integralSingularHomologyMap 1 (singularPairRestriction f hf)
      (integralRelativeConnecting 1 unitDiskBoundary c) =
    integralRelativeConnecting 1 A (integralRelativeHomologyMap 2 f hf c) at hcon
  rw [hc'] at hcon
  have h1 := LinearMap.congr_fun
    (integralSingularHomologyMap_comp 1 bS (singularPairRestriction f hf))
    (integralLoopHomologyClass turn)
  simp only [LinearMap.comp_apply] at h1; rw [hRes, integralLoopHomologyClass_map] at h1
  have hloop : (turn.map gS.continuous).cast
      (show baseAB = gS (E (collarTurn 0)) from
        (congrArg gC (collarCircleToSphere.symm_apply_apply (collarTurn 0))).trans
          ((hgC 0).trans lamAB.source) |>.symm)
      (show baseAB = gS (E (collarTurn 0)) from
        (congrArg gC (collarCircleToSphere.symm_apply_apply (collarTurn 0))).trans
          ((hgC 0).trans lamAB.source) |>.symm) = lamAB := by
    apply Path.ext; funext t
    change gC (collarCircleToSphere.symm (collarCircleToSphere (collarTurn t))) = lamAB t
    rw [collarCircleToSphere.symm_apply_apply]; exact hgC t
  have hLoopClass : integralLoopHomologyClass (turn.map (toA.comp gS).continuous) =
      integralLoopHomologyClass lam := by
    rw [← hlam_eq]
    have hcomp : turn.map (toA.comp gS).continuous = (turn.map gS.continuous).map toA.continuous :=
      Path.ext (funext fun _ => rfl)
    rw [hcomp, ← integralLoopHomologyClass_map (f := toA), ← integralLoopHomologyClass_map (f := toA)]
    exact congrArg (integralSingularHomologyMap 1 toA)
      ((loop_class_cast' _ (turn.map gS.continuous)).symm.trans
        (congrArg integralLoopHomologyClass hloop))
  refine ⟨f, hf, c, fun z => (fB z).property.2, minusBoundary_connecting_injective R n N hK ?_⟩
  rw [← hcon, ← h1, hLoopClass, hlam_class]

/-- HEADLINE (T1 connected-frontier prime-product defeat + T4 Step 1 homological closure):
on ANY connected-frontier arch-free tail with `frontier X ⊆ B₁` and `BandRelPi1From s B₁ B₂ X`,
EVERY relative class `g ∈ H₂(X, ∂⁻_n X; ℤ)` is represented by ONE SINGLE paired square `H` in `B₂`
and ONE SINGLE band-confined relative 2-disk `f : C(UnitDisk, X)` staying inside `B₂`. -/
theorem connected_frontier_class_has_band_paired_square_and_disk (R : OriginalRealization U)
    (n : ℕ) {X B₁ B₂ : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (hF : frontier X ⊆ B₁) (hAF : I4ArchFree (minusSide n) X)
    (hConn : Subsingleton (ConnectedComponents (frontier X)))
    (hPi : BandRelPi1From (minusSide n) B₁ B₂ X)
    (x₀ : frontierSide (minusSide n) X)
    (g : integralRelativeHomology 2 (minusBoundary n X)) :
    ∃ (γ : Path (⟨x₀.val, x₀.property.1⟩ : frontier X) ⟨x₀.val, x₀.property.1⟩)
      (H : C(unitInterval × unitInterval, X))
      (f : C(UnitDisk, X)) (hf : MapsTo f unitDiskBoundary (minusBoundary n X))
      (c : integralRelativeHomology 2 unitDiskBoundary),
      (∀ z, (H z).val ∈ B₂) ∧ (∀ t, (H (0, t)).val = (γ t).val) ∧
      (∀ t, (H (1, t)).val ∈ sideSet U (minusSide n)) ∧
      (∀ t, (H (t, 0)).val = x₀.val) ∧ (∀ t, (H (t, 1)).val = x₀.val) ∧
      (∀ z, (f z).val ∈ B₂) ∧ integralRelativeHomologyMap 2 f hf c = g := by
  obtain ⟨γ, hγMB, hγX⟩ := connected_frontier_class_has_frontier_loop R n N hK hAF hConn x₀ g
  obtain ⟨H, hHB, hH0, hH1, hHt0, hHt1⟩ :=
    frontier_loop_has_band_relative_square (neat_isClosed N) hF hPi ⟨x₀.val, x₀.property.1⟩ x₀.property.2 γ
  obtain ⟨f, hf, c, hfB, hfg⟩ :=
    band_disk_of_paired_square R n N hK x₀ g γ hγMB hγX H hHB hH0 hH1 hHt0 hHt1
  exact ⟨γ, H, f, hf, c, hHB, hH0, hH1, hHt0, hHt1, hfB, hfg⟩

end Poincare4D.H1.Handle.I4U
