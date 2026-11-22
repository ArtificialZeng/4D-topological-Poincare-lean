import I4UHalfPrepR2

/-! Reduces `I4Stage2ConnectedHalfPrepLeafR2` & frozen `i4GeometryWR22` to `I4HomotopicHalfArcLeaf` (`I4UHomotopicHalfArc`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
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

private theorem loop_class_cast'' {T : Type*} [TopologicalSpace T] {x y : T}
    (h : y = x) (g : Path x x) :
    integralLoopHomologyClass (g.cast h h) = integralLoopHomologyClass g := by
  subst y; rw [Path.cast_rfl_rfl]

theorem nonempty_frontierSide_of_ne_zero (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (hAF : I4ArchFree (minusSide n) X) (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    {g : integralRelativeHomology 2 (minusBoundary n X)} (hg : g ≠ 0) :
    (frontierSide (minusSide n) X).Nonempty := by
  by_contra hne
  have hfr_empty : frontier X = ∅ := by
    by_contra hneF; obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hneF
    obtain ⟨w, hw_cc, _, hws⟩ := hFront z hz; exact hne ⟨w, connectedComponentIn_subset _ _ hw_cc, hws⟩
  have hEmpty : IsEmpty (frontierIn X) := ⟨fun z => by have h : z.val.val ∈ frontier X := z.property; rw [hfr_empty] at h; exact h⟩
  have : Subsingleton (frontierIn X) := isEmpty_iff.mp hEmpty |> fun h => ⟨fun a => (h a).elim⟩
  have hH1 : Subsingleton (integralSingularHomology 1 (frontierIn X)) :=
    integralSingularHomology_subsingleton_of_totallyDisconnected 1 (by decide) (frontierIn X)
  obtain ⟨b, hb⟩ := frontier_to_minusBoundary_surjective_of_archFree R n N hK hAF g
  apply hg; apply minusBoundary_connecting_injective R n N hK; rw [map_zero, ← hb]
  have hnat := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 (ContinuousMap.id X) (frontierIn_subset_minusBoundary n X)) b
  simp only [LinearMap.comp_apply] at hnat
  rw [← hnat, hH1.allEq (integralRelativeConnecting 1 (frontierIn X) b) 0, map_zero]

/-- Paired-square filling disk with explicit boundary containment in `frontier X ∪ D`. -/
theorem band_disk_in_core_of_paired_square (R : OriginalRealization U) (n : ℕ)
    {X B₂ D : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (hD_side : D ⊆ sideSet U (minusSide n)) (x₀ : frontierSide (minusSide n) X)
    (g : integralRelativeHomology 2 (minusBoundary n X))
    (γ : Path (⟨x₀.val, x₀.property.1⟩ : frontier X) ⟨x₀.val, x₀.property.1⟩)
    (hγ_MB : integralLoopHomologyClass (γ.map (⟨fun w => ⟨⟨w.val, (neat_isClosed N).frontier_subset w.property⟩,
      Or.inl w.property⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩ :
      C(frontier X, minusBoundary n X)).continuous) = integralRelativeConnecting 1 (minusBoundary n X) g)
    (hγ_X : integralLoopHomologyClass (γ.map (⟨fun w => ⟨w.val, (neat_isClosed N).frontier_subset w.property⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(frontier X, X)).continuous) = 0)
    (H : C(unitInterval × unitInterval, X)) (hHB : ∀ z, (H z).val ∈ B₂)
    (hH0 : ∀ t, (H (0, t)).val = (γ t).val)
    (hH1 : ∀ t, (H (1, t)).val ∈ sideSet U (minusSide n))
    (hH1D : ∀ t, (H (1, t)).val ∈ frontier X ∪ D)
    (hHt0 : ∀ t, (H (t, 0)).val = x₀.val) (hHt1 : ∀ t, (H (t, 1)).val = x₀.val) :
    ∃ (f : C(UnitDisk, X)) (hf : MapsTo f unitDiskBoundary (minusBoundary n X))
      (c : integralRelativeHomology 2 unitDiskBoundary),
      (∀ z, (f z).val ∈ B₂) ∧
      (∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f z).val ∈ frontier X ∪ D) ∧
      integralRelativeHomologyMap 2 f hf c = g := by
  let A := minusBoundary n X
  let S := tailMinusSide n X
  let XB := (X ∩ B₂ : Set (W U))
  let p₀ : S := ⟨⟨x₀.val, (neat_isClosed N).frontier_subset x₀.property.1⟩, x₀.property.2⟩
  let baseA : A := sideInMinus n X p₀
  let iFMB : C(frontier X, A) := ⟨fun w => ⟨⟨w.val, (neat_isClosed N).frontier_subset w.property⟩, Or.inl w.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let iFX : C(frontier X, X) := ⟨fun w => ⟨w.val, (neat_isClosed N).frontier_subset w.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let δ : Path p₀ p₀ := ⟨⟨fun t => ⟨H (1, t), hH1 t⟩, (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    Subtype.ext (Subtype.ext (hHt0 1)), Subtype.ext (Subtype.ext (hHt1 1))⟩
  let jS : C(S, X) := singularSubspaceInclusion S
  have hγδ_X : (γ.map iFX.continuous).Homotopic (δ.map jS.continuous) :=
    ⟨{ toFun := fun q => H q, continuous_toFun := H.continuous, map_zero_left := fun t => Subtype.ext (hH0 t)
       map_one_left := fun _ => rfl, prop' := fun a _ ht => by
         rcases ht with rfl | rfl
         · exact Subtype.ext ((hHt0 a).trans (by change x₀.val = (γ 0).val; rw [γ.source]))
         · exact Subtype.ext ((hHt1 a).trans (by change x₀.val = (γ 1).val; rw [γ.target])) }⟩
  have hδ_X : integralSingularHomologyMap 1 jS (integralLoopHomologyClass δ) = 0 := by
    rw [integralLoopHomologyClass_map]
    exact (integralLoopHomologyClass_eq_of_homotopic hγδ_X).symm.trans hγ_X
  let δA := δ.map (sideInMinus n X).continuous
  have hδA_zero : integralLoopHomologyClass δA = 0 := by
    change integralLoopHomologyClass (δ.map (sideInMinus n X).continuous) = 0
    rw [← integralLoopHomologyClass_map]; exact side_h1_kernel_vanishes_in_minus R n N hK _ hδ_X
  have hδA_symm : integralLoopHomologyClass δA.symm = 0 := by
    have h0 := integralLoopHomologyClass_eq_of_homotopic (Path.Homotopic.trans_symm δA)
    rwa [integralLoopHomologyClass_trans, hδA_zero, zero_add, integralLoopHomologyClass_refl] at h0
  let γA : Path baseA baseA := γ.map iFMB.continuous
  let lam : Path baseA baseA := γA.trans δA.symm
  have hlam_class : integralLoopHomologyClass lam = integralRelativeConnecting 1 A g := by
    rw [integralLoopHomologyClass_trans, hδA_symm, add_zero]; exact hγ_MB
  let xB : XB := ⟨x₀.val, (neat_isClosed N).frontier_subset x₀.property.1, by have h0 := hHB (0, 0); rwa [hHt0 0] at h0⟩
  have hγB_mem (t : unitInterval) : (γ t).val ∈ B₂ := by have h0 := hHB (0, t); rwa [hH0 t] at h0
  let γB : Path xB xB := ⟨⟨fun t => ⟨(γ t).val, (neat_isClosed N).frontier_subset (γ t).property, hγB_mem t⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
    Subtype.ext (congrArg (fun w : frontier X => w.val) γ.source), Subtype.ext (congrArg (fun w : frontier X => w.val) γ.target)⟩
  let δB : Path xB xB := ⟨⟨fun t => ⟨(H (1, t)).val, (H (1, t)).property, hHB (1, t)⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
    Subtype.ext (hHt0 1), Subtype.ext (hHt1 1)⟩
  have hγδ_B : γB.Homotopic δB :=
    ⟨{ toFun := fun q => ⟨(H q).val, (H q).property, hHB q⟩, continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
       map_zero_left := fun t => Subtype.ext (hH0 t), map_one_left := fun _ => Subtype.ext rfl
       prop' := fun a _ ht => Subtype.ext (by
         rcases ht with rfl | rfl
         · exact (hHt0 a).trans (congrArg (fun w : frontier X => w.val) γ.source).symm
         · exact (hHt1 a).trans (congrArg (fun w : frontier X => w.val) γ.target).symm) }⟩
  obtain ⟨Hnull⟩ := (hγδ_B.hcomp (Path.Homotopic.refl δB.symm)).trans (Path.Homotopic.trans_symm δB)
  let A_B : Set XB := {w | w.val ∈ frontier X ∪ D}
  let incAB : C(A_B, XB) := singularSubspaceInclusion A_B
  let toA : C(A_B, A) := ⟨fun w => ⟨⟨w.val.val, w.val.property.1⟩,
    w.property.elim Or.inl fun hd => Or.inr ⟨w.val.property.1, hD_side hd⟩⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  let baseAB : A_B := ⟨xB, Or.inl x₀.property.1⟩
  let γAB : Path baseAB baseAB := ⟨⟨fun t => ⟨γB t, Or.inl (γ t).property⟩, γB.continuous.subtype_mk _⟩, Subtype.ext γB.source, Subtype.ext γB.target⟩
  let δAB : Path baseAB baseAB := ⟨⟨fun t => ⟨δB t, hH1D t⟩, δB.continuous.subtype_mk _⟩, Subtype.ext δB.source, Subtype.ext δB.target⟩
  let lamAB : Path baseAB baseAB := γAB.trans δAB.symm
  have hlam_eq : lamAB.map toA.continuous = lam := Path.ext (funext fun t => by
    change toA ((γAB.trans δAB.symm) t) = (γA.trans δA.symm) t
    simp only [Path.trans_apply, Path.symm_apply]; split_ifs <;> rfl)
  obtain ⟨gC, hgC⟩ := path_factors_through_collarTurn lamAB
  have hmap_eq : lamAB.map incAB.continuous = γB.trans δB.symm := Path.ext (funext fun t => by
    change incAB ((γAB.trans δAB.symm) t) = (γB.trans δB.symm) t
    simp only [Path.trans_apply, Path.symm_apply]; split_ifs <;> rfl)
  have Hnull' : (lamAB.map incAB.continuous).Homotopy (Path.refl xB) := hmap_eq.symm ▸ Hnull
  obtain ⟨J, _⟩ := free_circle_homotopy_of_based Hnull' (incAB.comp gC) (fun t => congrArg incAB (hgC t))
  let E : C(CollarCircle, CollarSphere) := ⟨collarCircleToSphere, collarCircleToSphere.continuous⟩
  let E' : C(CollarSphere, CollarCircle) := ⟨collarCircleToSphere.symm, collarCircleToSphere.symm.continuous⟩
  let gS := gC.comp E'
  obtain ⟨fB, hfBS⟩ := fill_collar_sphere_of_homotopy (J.compContinuousMap E')
  let iBX : C(XB, X) := ⟨fun w => ⟨w.val, w.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let f : C(UnitDisk, X) := iBX.comp fB
  have hfD : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f z).val ∈ frontier X ∪ D := fun z hz => by
    have h : fB z = incAB (gS ⟨z.val, hz⟩) := hfBS ⟨z.val, hz⟩
    change (fB z).val ∈ frontier X ∪ D; rw [h]; exact (gS ⟨z.val, hz⟩).property
  have hf : MapsTo f unitDiskBoundary A := fun z hz =>
    (hfD z hz).elim Or.inl fun hd => Or.inr ⟨(f z).property, hD_side hd⟩
  let bS : C(CollarSphere, unitDiskBoundary) := ⟨fun z => ⟨sphereIntoDisk z, z.property⟩, sphereIntoDisk.continuous.subtype_mk _⟩
  let turn := collarTurnLoop.map E.continuous
  obtain ⟨c, hc⟩ := arch_exists_relative_h2_disk_class (integralLoopHomologyClass turn)
  have hc' : integralRelativeConnecting 1 unitDiskBoundary c = integralSingularHomologyMap 1 bS (integralLoopHomologyClass turn) := hc
  have hRes : (singularPairRestriction f hf).comp bS = toA.comp gS := ContinuousMap.ext fun z =>
    Subtype.ext (Subtype.ext (by change (fB (sphereIntoDisk z)).val = (gS z).val.val; exact congrArg Subtype.val (hfBS z)))
  have hcon := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf) c
  change integralSingularHomologyMap 1 (singularPairRestriction f hf) (integralRelativeConnecting 1 unitDiskBoundary c) =
    integralRelativeConnecting 1 A (integralRelativeHomologyMap 2 f hf c) at hcon
  rw [hc'] at hcon
  have h1 := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 bS (singularPairRestriction f hf)) (integralLoopHomologyClass turn)
  simp only [LinearMap.comp_apply] at h1; rw [hRes, integralLoopHomologyClass_map] at h1
  have hloop : (turn.map gS.continuous).cast
      ((congrArg gC (collarCircleToSphere.symm_apply_apply (collarTurn 0))).trans ((hgC 0).trans lamAB.source)).symm
      ((congrArg gC (collarCircleToSphere.symm_apply_apply (collarTurn 0))).trans ((hgC 0).trans lamAB.source)).symm = lamAB :=
    Path.ext (funext fun t => by
      change gC (collarCircleToSphere.symm (collarCircleToSphere (collarTurn t))) = lamAB t
      rw [collarCircleToSphere.symm_apply_apply]; exact hgC t)
  have hLoopClass : integralLoopHomologyClass (turn.map (toA.comp gS).continuous) = integralLoopHomologyClass lam := by
    have hcomp : turn.map (toA.comp gS).continuous = (turn.map gS.continuous).map toA.continuous := Path.ext (funext fun _ => rfl)
    rw [hcomp]
    exact (integralLoopHomologyClass_map toA (turn.map gS.continuous)).symm.trans
      ((congrArg (integralSingularHomologyMap 1 toA)
        ((loop_class_cast'' _ (turn.map gS.continuous)).symm.trans (congrArg integralLoopHomologyClass hloop))).trans
        ((integralLoopHomologyClass_map toA lamAB).trans (congrArg integralLoopHomologyClass hlam_eq)))
  refine ⟨f, hf, c, fun z => (fB z).property.2, hfD, minusBoundary_connecting_injective R n N hK ?_⟩
  rw [← hcon, ← h1, hLoopClass, hlam_class]

/-- Minimal 4-manifold smoothing leaf: approximate any side loop `δ` in `X ∩ band R m b₂ ∩ V_s`
based at `x₀ ∈ frontierSide` up to homotopy by a loop in `frontier X ∪ (S 0).disk` for ONE `.half` 1-handle. -/
def I4HomotopicHalfArcLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m n b₂ : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    ConnectedStage2Core R m n X → ∀ (hState : Stage2FixedBandState R m n b₂ X),
    ∀ (x₀ : frontierSide (minusSide n) X),
      let xS : (X ∩ band R m b₂ ∩ sideSet U (minusSide n) : Set (W U)) :=
        ⟨x₀.val, ⟨(neat_isClosed N).frontier_subset x₀.property.1, hState.2.2.1 x₀.property.1⟩, x₀.property.2⟩
      ∀ (δ : Path xS xS),
        ∃ (S : Fin 1 → HandleSiteR2 X N .subtract),
          (S 0).placement = .half (minusSide n) ∧ (S 0).k = 1 ∧
          ∃ O : Set (W U), IsOpen O ∧ (S 0).disk ⊆ O ∧ closure O ⊆ band R m b₂ ∧
            ∃ δ' : Path xS xS, (∀ t, (δ' t).val ∈ frontier X ∪ (S 0).disk) ∧ Path.Homotopic δ δ'

/-- **T4 FULL ASSEMBLY**: reduces `I4Stage2ConnectedHalfPrepLeafR2 R` to `I4HomotopicHalfArcLeaf R`. -/
theorem i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc (R : OriginalRealization U)
    (hArc : I4HomotopicHalfArcLeaf R) : I4Stage2ConnectedHalfPrepLeafR2 R := by
  intro m n b₂ hn X N hCore hState g hg0
  have hK : IsCompact (compactCompl X) := isCompact_compactCompl_of_deep R (h := b₂) hState.1
  obtain ⟨x₀, hx₀⟩ := nonempty_frontierSide_of_ne_zero R n N hK hState.2.1 hCore.2.2.2.2.1 hg0
  obtain ⟨γ, hγMB, hγX⟩ :=
    connected_frontier_class_has_frontier_loop R n N hK hState.2.1 hCore.2.2.2.2.2 ⟨x₀, hx₀⟩ g
  obtain ⟨H, hHB, hH0, hH1, hHt0, hHt1⟩ :=
    frontier_loop_has_paired_square_of_frontierRelPi1InBand hCore.1 hState.2.2 ⟨x₀, hx₀⟩ γ
  let xS : (X ∩ band R m b₂ ∩ sideSet U (minusSide n) : Set (W U)) :=
    ⟨x₀, ⟨hCore.1.frontier_subset hx₀.1, hState.2.2.1 hx₀.1⟩, hx₀.2⟩
  let δ : Path xS xS :=
    ⟨⟨fun t => ⟨(H (1, t)).val, ⟨(H (1, t)).property, hHB (1, t)⟩, hH1 t⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      Subtype.ext (hHt0 1), Subtype.ext (hHt1 1)⟩
  obtain ⟨S, hp, hk, O, hO, hSO, hOcl, δ', hδ'D, ⟨Hside⟩⟩ :=
    hArc m n b₂ hn X N hCore hState ⟨x₀, hx₀⟩ δ
  have hhalf : ∀ i : Fin 1, (S i).placement = .half (minusSide n) := fun i => Subsingleton.elim i 0 ▸ hp
  have hD_side : (S 0).disk ⊆ sideSet U (minusSide n) := by
    have h := (S 0).in_stratum; unfold HandleSiteR2.disk; rw [hp] at h ⊢; exact h
  -- Concatenate `H` (from `γ` to `δ`) and `Hside` (from `δ` to `δ'`) vertically in `X ∩ band R m b₂`
  let Hcat_fun (q : unitInterval × unitInterval) : X :=
    if hle : (q.1 : ℝ) ≤ 1 / 2 then
      H (⟨2 * (q.1 : ℝ), by linarith [q.1.property.1], by linarith⟩, q.2)
    else
      ⟨(Hside (⟨2 * (q.1 : ℝ) - 1, by linarith, by linarith [q.1.property.2]⟩, q.2)).val,
        (Hside _).property.1.1⟩
  have hHcat_cont : Continuous Hcat_fun := by
    let A1 : Set (unitInterval × unitInterval) := {q | (q.1 : ℝ) ≤ 1 / 2}
    let A2 : Set (unitInterval × unitInterval) := {q | 1 / 2 ≤ (q.1 : ℝ)}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun q => le_total (q.1 : ℝ) (1 / 2) : A1 ∪ A2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)))
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun q : A1 => (⟨2 * (q.val.1 : ℝ), by linarith [q.val.1.property.1], by linarith [show (q.val.1 : ℝ) ≤ 1 / 2 from q.property]⟩ : unitInterval)) :=
        (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
      exact (H.continuous.comp (h1.prodMk (continuous_snd.comp continuous_subtype_val))).congr fun q => by
        change H _ = Hcat_fun q.val; dsimp only [Hcat_fun]; rw [dite_eq_left (show (q.val.1 : ℝ) ≤ 1 / 2 from q.property)]; rfl
    · rw [continuousOn_iff_continuous_domRestrict]
      have h2 : Continuous (fun q : A2 => (⟨2 * (q.val.1 : ℝ) - 1, by linarith [show (1 / 2 : ℝ) ≤ q.val.1 from q.property], by linarith [q.val.1.property.2]⟩ : unitInterval)) :=
        ((continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub continuous_const).subtype_mk _
      exact ((continuous_subtype_val.comp (Hside.continuous.comp (h2.prodMk (continuous_snd.comp continuous_subtype_val)))).subtype_mk fun q => (Hside _).property.1.1).congr
        fun q => by
          change _ = Hcat_fun q.val; dsimp only [Hcat_fun]; split_ifs with hle
          · have hhalf_q : (q.val.1 : ℝ) = 1 / 2 := le_antisymm hle q.property
            have hq0 : (⟨2 * (q.val.1 : ℝ) - 1, by linarith [show (1 / 2 : ℝ) ≤ q.val.1 from q.property], by linarith [q.val.1.property.2]⟩ : unitInterval) = 0 :=
              Subtype.ext (by dsimp; linarith)
            have hq1 : (⟨2 * (q.val.1 : ℝ), by linarith [q.val.1.property.1], by linarith [hle]⟩ : unitInterval) = 1 :=
              Subtype.ext (by dsimp; linarith)
            exact Subtype.ext ((congrArg (fun u => (Hside (u, q.val.2)).val) hq0).trans
              ((congrArg Subtype.val (Hside.apply_zero q.val.2)).trans
                (congrArg (fun u => (H (u, q.val.2)).val) hq1.symm)))
          · exact Subtype.ext (congrArg (fun p => (Hside p).val) (Prod.ext (Subtype.ext rfl) rfl))
  let H' : C(unitInterval × unitInterval, X) := ⟨Hcat_fun, hHcat_cont⟩
  obtain ⟨f₀, hf₀M, c, hf₀B, hf₀D, hf₀g⟩ := band_disk_in_core_of_paired_square R n (B₂ := band R m b₂) N hK hD_side ⟨x₀, hx₀⟩ g γ hγMB hγX H'
    (fun q => by change (Hcat_fun q).val ∈ band R m b₂; dsimp only [Hcat_fun]; split_ifs; exact hHB _; exact (Hside _).property.1.2)
    (fun t => by
      change (Hcat_fun (0, t)).val = (γ t).val; dsimp only [Hcat_fun]
      rw [dite_eq_left (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2)]
      have heq : (⟨2 * ((0 : unitInterval) : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 0 := Subtype.ext (by simp)
      exact (congrArg (fun u => (H (u, t)).val) heq).trans (hH0 t))
    (fun t => by
      change (Hcat_fun (1, t)).val ∈ sideSet U (minusSide n); dsimp only [Hcat_fun]
      rw [dite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]; exact (Hside _).property.2)
    (fun t => by
      change (Hcat_fun (1, t)).val ∈ frontier X ∪ (S 0).disk; dsimp only [Hcat_fun]
      rw [dite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
      have h1u : (⟨2 * ((1 : unitInterval) : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
      have heq : (Hside (⟨2 * ((1 : unitInterval) : ℝ) - 1, by norm_num, by norm_num⟩, t)).val = (δ' t).val :=
        (congrArg (fun u => (Hside (u, t)).val) h1u).trans (congrArg Subtype.val (Hside.apply_one t))
      exact heq.symm ▸ hδ'D t)
    (fun t => by change (Hcat_fun (t, 0)).val = x₀; dsimp only [Hcat_fun]; split_ifs; exact hHt0 _; exact (congrArg Subtype.val (Hside.eq_fst _ (Or.inl rfl))).trans (hHt0 1))
    (fun t => by change (Hcat_fun (t, 1)).val = x₀; dsimp only [Hcat_fun]; split_ifs; exact hHt1 _; exact (congrArg Subtype.val (Hside.eq_fst _ (Or.inr rfl))).trans (hHt1 1))
  have hOB : O ⊆ band R m b₂ := subset_closure.trans hOcl
  refine ⟨1, S, hhalf, fun i => Subsingleton.elim i 0 ▸ hk,
    fun i i' h => False.elim (h (Subsingleton.elim i i')), O, hO, fun i => Subsingleton.elim i 0 ▸ hSO, hOB,
    fun Res => ?_⟩
  have hdeepY : originalTail R b₂ ⊆ Res.tail := fun x hx => by
    have hxO : x ∈ X \ O := ⟨hState.1 hx, fun ho => not_lt_of_ge hx (hOB ho).2⟩
    rw [← Res.outside] at hxO; exact hxO.1
  have hKY : IsCompact (compactCompl Res.tail) := isCompact_compactCompl_of_deep R (h := b₂) hdeepY
  obtain ⟨hCoreY, hAFY, _⟩ :=
    connectedStage2Core_and_archFree_of_single_half_one R N hCore hState.2.1 hState.1 hp hk hOB Res
  have hFPiY := frontierRelPi1InBand_of_single_half_one N (I4C.isOpen_band R m b₂) hState.2.2 hp hk hOcl Res
  obtain ⟨f', hfF', hf'BI, hf'eq⟩ :=
    half_retract_disk_to_interior_frontier R n N hK (I4C.isOpen_band R m b₂) hState.2.2.1 hhalf hk hOcl Res hKY f₀ hf₀B hf₀D c
  refine ⟨hCoreY, ⟨hdeepY, hAFY, hFPiY⟩, hdeepY, f', hf'BI, hfF', c, ?_⟩
  exact hf'eq.trans (congrArg _ hf₀g)

theorem i4GeometryWR22_of_homotopic_half_arc (R : OriginalRealization U) :
    I4HomotopicHalfArcLeaf R → I4C.i4GeometryWR22 R := fun hArc =>
  i4GeometryWR22_of_half_prep_leaf_R2 R (i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc R hArc)

theorem exists_anchored_r24_homotopic_half_arc
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
          I4T.I4Stage1ConnectedR24 R ∧
          (i3GeometryW R → I4HomotopicHalfArcLeaf R → i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, init, meets, hS1, hasm⟩ := exists_anchored_r24_half_prep_R2 h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, hS1, fun h3 hArc h5 =>
    hasm h3 (i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc R hArc) h5⟩

end Poincare4D.H1.Handle.I4U
