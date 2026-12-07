import Poincare4DModern.Outer.BKKPR20_Step2_A5_StridedRounds5D
import Poincare4DModern.Outer.BKKPR20_Step2_BlockMatrixActions5D
import Poincare4DModern.Outer.BKKPR20_Step2_MiddleRadius5D
import Poincare4DModern.Outer.BKKPR20_Step2_GenericHalfControl5D
import Poincare4DModern.Outer.BKKPR20_Step2_PreparedProductReduction5D

/-! Realize the two prescribed block operations on a single prepared, genuinely
slab-controlled regular 2/3-handle cobordism. First slide the dual lower half
using F; then keep those new belt spheres fixed and slide the upper half using
G. Both operations preserve the middle embeddings and the bottom marking. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

/-- Transversality and the finite signed intersection sum are unchanged when
exchanging the two sphere families. -/
private theorem step2_swap_family_intersections
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type} (orient : SmoothOrientation4D M)
    (S : ι → AnnularCInfFramedSphere M ∅) (T : κ → AnnularCInfFramedSphere M ∅)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (S i).core q.1 = (T j).core q.2}.Finite)
    (htr : ∀ i j (q : SphereS2 × SphereS2), (S i).core q.1 = (T j).core q.2 →
      manifoldTransverseSign4D orient
        (annularLocalCoreMap4D (S i) q.1) (annularLocalCoreMap4D (T j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : ∀ j i, {q : SphereS2 × SphereS2 | (T j).core q.1 = (S i).core q.2}.Finite,
      (∀ j i (q : SphereS2 × SphereS2), (T j).core q.1 = (S i).core q.2 →
        manifoldTransverseSign4D orient
          (annularLocalCoreMap4D (T j) q.1) (annularLocalCoreMap4D (S i) q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      (∀ i j, annularAlgInter orient (T j) (S i) (hfin' j i) =
        annularAlgInter orient (S i) (T j) (hfin i j)) := by
  classical
  have hComm : ∀ j i, ∃ hf : {q : SphereS2 × SphereS2 | (T j).core q.1 = (S i).core q.2}.Finite,
      annularSphereAlgInter orient (T j) (S i) hf =
        annularSphereAlgInter orient (S i) (T j) (hfin i j) :=
    fun j i => annularSphereAlgInter_comm orient (S i) (T j) (hfin i j)
  choose hfin' hEq using hComm
  refine ⟨hfin', ?_, fun i j => hEq j i⟩
  intro j i q hq
  have he : annularLocalCoreMap4D (S i) q.2 (sphereLocalCoord4D q.2) =
      annularLocalCoreMap4D (T j) q.1 (sphereLocalCoord4D q.1) := by
    rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]
    exact hq.symm
  rw [manifoldTransverseSign4D_swap orient he]
  exact htr i j (q.2, q.1) hq.symm

set_option maxHeartbeats 1800000 in
theorem step2_preparedProduct_of_singleSlide
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5) :
    Step2RealizeControlledPreparedProduct5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ Wctrl M_mid _ _ _ c₂ c₃
    R ctrl C_path hC_path hPaths orient belt att hlo hhi
    hbelt_inj hatt_inj hbelt_reg hatt_reg hfin htrans D_bin hD_pos S_mat U₃ V₂ hmat
  let I₂ := Σ n : ℕ, Fin (c₂ n)
  let I₃ := Σ n : ℕ, Fin (c₃ n)
  let M₁ := (⟨U, hU⟩ : TopologicalSpace.Opens P)
  let e₂ := rebinSigmaEquiv D_bin hD_pos c₂
  let e₃ := rebinSigmaEquiv D_bin hD_pos c₃
  let a₂ := rebinRank D_bin c₂
  let a₃ := rebinRank D_bin c₃
  let F := step2FOriginalEquiv D_bin hD_pos c₂
  let G := step2GOriginalEquiv D_bin hD_pos c₃
  obtain ⟨opsF, hprodF0, hprodFs, hListF⟩ := exists_step2FBlockLists V₂
  obtain ⟨opsG, hprodG, hListG⟩ := exists_step2GBlockLists U₃

  -- Original upper data gives local finiteness of the fixed attaching cores
  -- needed in the upside-down lower-half operation.
  let A_orig : Step2UpperBlockState R.C.upper M₁ I₃ orient belt :=
    { H := R.toUpperHalf
      att := att
      scale := fun _ => 1 / 2
      scale_pos := fun _ => by norm_num
      scale_le := fun _ => le_rfl
      tube_eq := fun j θ v => hhi j θ v
      inj := hatt_inj
      regular := hatt_reg
      finite := hfin
      transverse := htrans }
  have hAttLF : LocallyFinite (fun j => Set.range (att j).core) :=
    A_orig.H.locallyFinite_hiTube.subset A_orig.core_subset_tube

  -- ROUND F: slide lower 2-handles through the dual upper-half description.
  obtain ⟨hfin_swap, htr_swap, hSwap⟩ :=
    step2_swap_family_intersections orient belt att hfin htrans
  let A_F : Step2UpperBlockState R.C.lower P I₂ orient att :=
    { H := R.toDualLowerHalf
      att := belt
      scale := fun _ => 1 / 2
      scale_pos := fun _ => by norm_num
      scale_le := fun _ => le_rfl
      tube_eq := fun i θ v => hlo i v θ
      inj := hbelt_inj
      regular := hbelt_reg
      finite := hfin_swap
      transverse := htr_swap }
  let radF : R.C.lower → ℝ := fun w => (Wctrl.r w.1).1
  let centerF : I₂ → ℝ := fun i => (i.1 : ℝ)
  have hradF : Continuous radF :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  have hH3F : ∀ i (q : ModelH3),
      |radF ((A_F.H.hi.h3Chart i).symm q).1 - centerF i| ≤ 2 * (ctrl.K : ℝ) := by
    intro i q
    exact (regular23_dualLowerHalf_h3_ctrl ctrl i q).trans (by linarith [Nat.cast_nonneg (α := ℝ) ctrl.K])
  have hColF : ∀ x (s : unitInterval),
      |radF (A_F.H.hi.collarHiHomeo.symm (x,s)).1 -
        radF (A_F.H.hi.collarHiHomeo.symm (x,0)).1| ≤ 2 * (ctrl.K : ℝ) :=
    regular23_dualLowerHalf_collar_ctrl ctrl
  have hCompactF : ∀ a b : ℝ, IsCompact ((radF ∘ A_F.H.hi.botEmb) ⁻¹' Icc a b) :=
    step2_lowerMiddleRadius_compact (Wctrl := Wctrl) R
  have hRadiusError : ∀ m : M_mid,
      |(radF ∘ A_F.H.hi.botEmb) m - regular23UpperMiddleRadius (Wctrl := Wctrl) R m| ≤
        (ctrl.K : ℝ) := by
    intro m
    rw [abs_sub_comm]
    change |(Wctrl.r (R.hi.botEmb m).1).1 - (Wctrl.r (R.lo.topEmb m).1).1| ≤ (ctrl.K : ℝ)
    rw [R.hi_bot_eq m, R.U_bot.uCol_zero_mem_collar m]
    exact ctrl.collarMid_ctrl m 1
  have hPathsF : HasControlledPaths (radF ∘ A_F.H.hi.botEmb) (C_path + 2 * (ctrl.K : ℝ)) :=
    HasControlledPaths.of_radius_error hPaths hRadiusError
  have hGradeF : ∀ k (r : Fin (step2FRank a₂ k)),
      |centerF (F ⟨k,r⟩) - ((2 * D_bin : ℕ) : ℝ) * (k : ℝ)| ≤ 2 * (D_bin : ℝ) := by
    intro k r
    have heq : ((2 * D_bin : ℕ) : ℝ) * (k : ℝ) = 2 * (k : ℝ) * (D_bin : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact step2FOriginalEquiv_radius D_bin hD_pos c₂ k r
  obtain ⟨B_F, hFbot, hFhigh, hFalg, K_F, hKF, hF3, hFC⟩ :=
    exists_step2_strided_block_ops_A5 hSlide A_F radF hradF centerF
      (2 * (ctrl.K : ℝ)) (C_path + 2 * (ctrl.K : ℝ))
      (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) ctrl.K])
      hH3F hColF (step2_lowerMiddleRadius_continuous (Wctrl := Wctrl) R)
      hCompactF hPathsF hAttLF (step2FRank a₂) F opsF
      (2 * D_bin) (by omega) (2 * (D_bin : ℝ)) (by positivity) hGradeF
  let R_F := R.replaceLowerHalf B_F.H hFbot
  let ctrl_F := regular23SlabControl_replaceLowerHalf_of_bounds ctrl
    B_F.H hFbot K_F hKF hF3 hFC hFhigh
  let beltF := B_F.att
  obtain ⟨hfinF, htrF, hSwapF⟩ :=
    step2_swap_family_intersections orient att beltF B_F.finite B_F.transverse

  -- The actual F-round matrix is S ∘ V, with no extra sign.
  let L_F := S_mat.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap
  have hF_initial : ∀ (x : Σ n, Fin (a₂ n)) (y : Σ n, Fin (a₃ n)),
      A_F.alg (e₃ y) (e₂ x) = pairingMatrixEntry S_mat.equiv.toLinearMap x y := fun x y =>
    (hSwap (e₂ x) (e₃ y)).trans (hmat x y).symm
  have hF_pair : ∀ (x : Σ n, Fin (a₂ n)) (y : Σ n, Fin (a₃ n)),
      annularAlgInter orient (beltF (e₂ x)) (att (e₃ y)) (hfinF _ _) =
        pairingMatrixEntry L_F x y := by
    intro x y
    obtain ⟨⟨k,r⟩, rfl⟩ := (step2FSigmaEquiv a₂).surjective x
    let x₀ := step2FSigmaEquiv a₂ ⟨k,r⟩
    calc
      annularAlgInter orient (beltF (e₂ x₀)) (att (e₃ y)) (hfinF _ _) =
          B_F.alg (e₃ y) (F ⟨k,r⟩) := hSwapF (e₃ y) (F ⟨k,r⟩)
      _ = ∑ q : Fin (step2FRank a₂ k), A_F.alg (e₃ y) (F ⟨k,q⟩) *
          ((opsF k).map ElemUnitStep.toMatrix).prod q r := hFalg (e₃ y) k r
      _ = ∑ q : Fin (step2FRank a₂ k),
          pairingMatrixEntry S_mat.equiv.toLinearMap (step2FSigmaEquiv a₂ ⟨k,q⟩) y *
            ((opsF k).map ElemUnitStep.toMatrix).prod q r := by
        apply Finset.sum_congr rfl
        intro q _
        congr 1
        exact hF_initial (step2FSigmaEquiv a₂ ⟨k,q⟩) y
      _ = pairingMatrixEntry L_F x₀ y := (hListF S_mat.equiv.toLinearMap y k r).symm

  -- ROUND G: the new lower belt family is fixed and the original upper
  -- half is still exactly present in the intermediate cobordism R_F.
  have hBeltLF : LocallyFinite (fun i => Set.range (beltF i).core) :=
    B_F.H.locallyFinite_hiTube.subset B_F.core_subset_tube
  let A_G : Step2UpperBlockState R_F.C.upper M₁ I₃ orient beltF :=
    { H := R_F.toUpperHalf
      att := att
      scale := fun _ => 1 / 2
      scale_pos := fun _ => by norm_num
      scale_le := fun _ => le_rfl
      tube_eq := fun j θ v => hhi j θ v
      inj := hatt_inj
      regular := hatt_reg
      finite := hfinF
      transverse := htrF }
  let radG : R_F.C.upper → ℝ := fun w => (Wctrl.r w.1).1
  let centerG : I₃ → ℝ := fun j => (j.1 : ℝ)
  have hradG : Continuous radG :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  have hH3G : ∀ j (q : ModelH3),
      |radG ((A_G.H.hi.h3Chart j).symm q).1 - centerG j| ≤ (ctrl_F.K : ℝ) :=
    ctrl_F.h3_ctrl
  have hColG : ∀ m (s : unitInterval),
      |radG (A_G.H.hi.collarHiHomeo.symm (m,s)).1 -
        radG (A_G.H.hi.collarHiHomeo.symm (m,0)).1| ≤ (ctrl_F.K : ℝ) :=
    ctrl_F.collarHi_ctrl
  have hCompactG : ∀ a b : ℝ, IsCompact ((radG ∘ A_G.H.hi.botEmb) ⁻¹' Icc a b) :=
    step2_upperMiddleRadius_compact (Wctrl := Wctrl) R_F
  have hPathsG : HasControlledPaths (radG ∘ A_G.H.hi.botEmb) C_path := hPaths
  have hGradeG : ∀ k (r : Fin (step2GRank a₃ k)),
      |centerG (G ⟨k,r⟩) - ((2 * D_bin : ℕ) : ℝ) * (k : ℝ)| ≤ 2 * (D_bin : ℝ) := by
    intro k r
    have heq : ((2 * D_bin : ℕ) : ℝ) * (k : ℝ) = 2 * (k : ℝ) * (D_bin : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact step2GOriginalEquiv_radius D_bin hD_pos c₃ k r
  obtain ⟨B_G, hGbot, _, hGalg, K_G, hKG, hG3, hGC⟩ :=
    exists_step2_strided_block_ops_A5 hSlide A_G radG hradG centerG
      (ctrl_F.K : ℝ) C_path
      (by positivity) hC_path
      hH3G hColG (step2_upperMiddleRadius_continuous (Wctrl := Wctrl) R_F)
      hCompactG hPathsG hBeltLF (step2GRank a₃) G opsG
      (2 * D_bin) (by omega) (2 * (D_bin : ℝ)) (by positivity) hGradeG
  let R_final := R_F.replaceUpperHalf B_G.H hGbot
  let ctrl_final := regular23SlabControl_replaceUpperHalf_of_bounds ctrl_F
    B_G.H hGbot K_G hG3 hGC
  let attG := B_G.att
  refine ⟨R_final, ctrl_final, beltF, attG, B_F.scale, B_F.scale_pos, B_F.scale_le,
    B_G.scale, B_G.scale_pos, B_G.scale_le, ?_, ?_,
    B_F.regular, B_G.regular, B_G.finite, B_G.transverse, ?_⟩
  · intro i u θ
    exact B_F.tube_eq i θ u
  · intro j θ v
    exact B_G.tube_eq j θ v
  · intro x y
    obtain ⟨⟨k,r⟩, rfl⟩ := (step2GSigmaEquiv a₃).surjective y
    let y₀ := step2GSigmaEquiv a₃ ⟨k,r⟩
    calc
      annularAlgInter orient (beltF (e₂ x)) (attG (e₃ y₀)) (B_G.finite _ _) =
          B_G.alg (e₂ x) (G ⟨k,r⟩) := rfl
      _ = ∑ q : Fin (step2GRank a₃ k), A_G.alg (e₂ x) (G ⟨k,q⟩) *
          ((opsG k).map ElemUnitStep.toMatrix).prod q r := hGalg (e₂ x) k r
      _ = ∑ q : Fin (step2GRank a₃ k),
          pairingMatrixEntry L_F x (step2GSigmaEquiv a₃ ⟨k,q⟩) *
            ((opsG k).map ElemUnitStep.toMatrix).prod q r := by
        apply Finset.sum_congr rfl
        intro q _
        congr 1
        exact hF_pair x (step2GSigmaEquiv a₃ ⟨k,q⟩)
      _ = pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp L_F) x y₀ :=
        (hListG L_F x k r).symm

#print axioms step2_preparedProduct_of_singleSlide

end Poincare4DModern.Outer
