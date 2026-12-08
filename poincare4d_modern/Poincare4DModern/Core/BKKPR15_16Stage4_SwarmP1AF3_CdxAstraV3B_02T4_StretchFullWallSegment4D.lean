import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D

/-! Stretch a full signed wall segment from an arbitrarily small coordinate
patch. Only the second chart coordinate changes. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- On a patch of source radius η the complete wall footprint is a segment
of normalized radius at most 1/R. The annulus of radii larger than 1/R is
clear across every normal fiber of norm at most η. -/
theorem cdxAstraV3B_realWall_stretch_full_segment
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {δ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius δ) K ι}
    (Qv : P1APreparedStage3Output_v5 δ P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (l : Qv.Q.S.κ) {θ θ₀ e η R L : ℝ}
    (hθ : |θ| ≤ 3/4) (he0 : e ≠ 0) (he : |e| ≤ 1/4) (hη : 0 < η) (hle : η ≤ 1/8)
    (hR : 1 < R) (hRL : R < L) (hL : L < 2) :
    let wall := swCaseAAltRealWallChart Qv l θ θ₀ e
    let B_finger := {z : Euc4 | z 0 ∈ Ioo (1 - 2*η) (1 + 2*η) ∧
      |z 1| < L ∧ |z 2| < 2*η ∧ |z 3| < 2*η}
    let source (u n : Euc 2) := wall (WithLp.toLp 2 ![1 + η*u 0,η*u 1,n 0,n 1])
    ∃ Φ : SmoothDiffeo4D M,
      (∀ y ∉ wall '' B_finger, Φ y = y) ∧ MapsTo Φ (wall '' B_finger) (wall '' B_finger) ∧
      ∀ (u n : Euc 2), ‖u‖ ≤ 1 → ‖n‖ ≤ η →
        Φ (source u n) = wall (WithLp.toLp 2 ![1+η*u 0,R*u 1,n 0,n 1]) ∧
        (Φ (source u n) ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (R*u 1)^2 + Real.sin θ ^ 2 ≤ 1) ∧
        (1 < R*‖u‖ → Φ (source u n) ∉ v6StepDKbB Qv) := by
  intro wall B_finger source
  let lam := η/R
  have hR0 : 0 < R := by linarith
  have hlam0 : 0 < lam := div_pos hη hR0
  have hlam1 : lam < 1 := by dsimp only [lam]; rw [div_lt_one hR0]; linarith
  obtain ⟨g,_,hFix,hAct⟩ := swP1LinkA_coord1_preWall_stretch_euc4
    (a₀ := 1-η) (b₀ := 1+η) (a₂ := -η) (b₂ := η) (a₃ := -η) (b₃ := η)
    hlam0 hlam1 hR0 hRL hη hη hη
  have hproj (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  let K_finger : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (1 - 2 * η) (1 + 2 * η) ∧ |z 1| ≤ L ∧ |z 2| ≤ 2 * η ∧ |z 3| ≤ 2 * η}
  have hB_open : IsOpen B_finger :=
    (isOpen_Ioo.preimage (hproj 0).continuous).inter
      ((isOpen_lt (hproj 1).continuous.abs continuous_const).inter
        ((isOpen_lt (hproj 2).continuous.abs continuous_const).inter
          (isOpen_lt (hproj 3).continuous.abs continuous_const)))
  have hK_cpt : IsCompact K_finger := by
    have hEq : K_finger = (EuclideanSpace.equiv (Fin 4) ℝ).symm '' Set.pi Set.univ (fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => Set.Icc (1 - 2 * η) (1 + 2 * η)
        | ⟨1, _⟩ => Set.Icc (-(L)) (L)
        | ⟨2, _⟩ => Set.Icc (-(2 * η)) (2 * η)
        | ⟨3, _⟩ => Set.Icc (-(2 * η)) (2 * η)) := by
      ext z; constructor
      · rintro ⟨h0, h1, h2, h3⟩
        refine ⟨fun i => z i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · exact h0
        · exact abs_le.mp h1
        · exact abs_le.mp h2
        · exact abs_le.mp h3
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hv 0 (mem_univ _), abs_le.mpr (hv 1 (mem_univ _)),
          abs_le.mpr (hv 2 (mem_univ _)), abs_le.mpr (hv 3 (mem_univ _))⟩
    rw [hEq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  have hBK : B_finger ⊆ K_finger := fun _ h =>
    ⟨Set.Ioo_subset_Icc_self h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hKU : K_finger ⊆ sub24Seal06WallBox := fun _ h =>
    ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  obtain ⟨hcd,hbij,hinj,_,_⟩ := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner l
    (θ₀ := θ₀) hθ he0 he
  have hgFix : ∀ z ∉ B_finger, g.toEquiv z = z := by
    intro z h
    apply hFix
    intro hz
    exact h ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2.1,
      abs_lt.mpr ⟨by linarith [hz.2.2.1.1],by linarith [hz.2.2.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hz.2.2.2.1],by linarith [hz.2.2.2.2]⟩⟩
  obtain ⟨Φ,hOn,hOff,hMaps⟩ := SwarmV5.exists_smoothDiffeo4D_of_compact_supported
    sub24Seal06WallBox_isOpen hB_open hK_cpt hBK hKU hcd hbij hinj g hgFix
  refine ⟨Φ,hOff,hMaps,?_⟩
  intro u n hu hn
  have hbu (i : Fin 2) : |u i| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u i).trans hu
  have hbn (i : Fin 2) : |n i| ≤ η := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n i).trans hn
  let z := (WithLp.toLp 2 ![1 + η*u 0,η*u 1,n 0,n 1] : Euc4)
  have hb0 : z 0 ∈ Icc (1-η) (1+η) := by
    change 1 - η ≤ 1+η*u 0 ∧ 1+η*u 0 ≤ 1 + η
    constructor <;> nlinarith [(abs_le.mp (hbu 0)).1, (abs_le.mp (hbu 0)).2]
  have hb1 : |z 1| ≤ lam * R := by
    change |η*u 1| ≤ _
    rw [abs_mul,abs_of_pos hη]
    dsimp [lam]; rw [div_mul_cancel₀ _ hR0.ne']; nlinarith [hbu 1]
  have hact := hAct z hb0 hb1 (abs_le.mp (hbn 0)) (abs_le.mp (hbn 1))
  have hzK : z ∈ K_finger := by
    exact ⟨⟨by linarith [hb0.1],by linarith [hb0.2]⟩,by dsimp [lam] at hb1; rw [div_mul_cancel₀ _ hR0.ne'] at hb1; linarith,
      by change |n 0| ≤ _; linarith [hbn 0],by change |n 1| ≤ _; linarith [hbn 1]⟩
  have hraw := hOn z hzK
  rw [hact] at hraw
  have heq : Φ (source u n) = wall (WithLp.toLp 2 ![1+η*u 0,R*u 1,n 0,n 1]) := by
    convert hraw using 1
    congr 2
    funext j
    fin_cases j <;> try rfl
    change R*u 1 = lam⁻¹*(η*u 1)
    dsimp [lam]; field_simp
  let v : ClosedD2 := ⟨n,mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hr : 0 < 1 + η * u 0 := by have h := hb0.1; change 1-η ≤ 1+η*u 0 at h; linarith
  have hr' : 1 + η * u 0 ≤ 3/2 := by have h := hb0.2; change 1+η*u 0 ≤ 1+η at h; linarith
  have hw : |R*u 1| ≤ 2 := by rw [abs_mul,abs_of_pos hR0]; nlinarith [hbu 1]
  have key := swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner l
    (θ₀ := θ₀) hθ he hr hr' hw v
  have radial : 1+η*u 0 = 1 ↔ u 0 = 0 := by
    constructor
    · intro h; exact (mul_eq_zero.mp (show η*u 0 = 0 by linarith)).resolve_left hη.ne'
    · intro h; rw [h,mul_zero,add_zero]
  have hWall : Φ (source u n) ∈ v6StepDKbB Qv ↔
      u 0 = 0 ∧ (R*u 1)^2 + Real.sin θ ^ 2 ≤ 1 := by
    rw [heq]
    exact key.trans (and_congr_left fun _ => radial)
  refine ⟨heq,hWall,?_⟩
  intro hnorm hmem
  obtain ⟨hzero,hsq⟩ := hWall.mp hmem
  have hnormsq : ‖u‖ ^ 2 = (u 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,hzero]
    simp [Real.norm_eq_abs,sq_abs]
  have heqSq : (R*‖u‖)^2 = (R*u 1)^2 := by rw [mul_pow,mul_pow,hnormsq]
  nlinarith [sq_nonneg (Real.sin θ), mul_pos (sub_pos.mpr hnorm)
    (by linarith : 0 < R*‖u‖+1)]

#print axioms cdxAstraV3B_realWall_stretch_full_segment
end Poincare4DModern.Core
