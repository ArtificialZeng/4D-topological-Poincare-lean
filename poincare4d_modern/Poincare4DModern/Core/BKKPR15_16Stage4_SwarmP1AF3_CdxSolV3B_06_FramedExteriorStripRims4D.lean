import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02A_RawExteriorBaseAnnulus4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# Exact framed endpoints for the exterior retained-base tube

The earlier raw annulus theorem hides the strip and transverse widths,
and exports only the core-circle identities. Here the actual smooth
retained strip and its positive widths are retained, so the entire
normal disk at either endpoint is available for a seam comparison.
The compact exterior-room estimate is imported, not reconstructed.

The endpoint frames are in the original retained-base coordinates.
They still have to be matched to the actual flank/neck and donor
receiving charts; coincident core circles do not assert such a match.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private raw_exterior_room from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02A_RawExteriorBaseAnnulus4D

/-- Exact coordinate formula on a complete framed radius, not merely
its zero normal coordinate. -/
theorem cdxSolV3B_exterior_strip_radius
    (Ψ : SmoothEucDiffeo 2) (y d R e : ℝ)
    {s : ℝ} (hs : 0 < s) (q : attachingRegion) :
    cdx25B_baseAnnulusCoord Ψ y d R e
      (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
      euc2ProdToEuc4
        (Ψ.toEquiv (WithLp.toLp 2 ![s-5/4,y+d*q.1.2.1 0]),
          (R+e*q.1.2.1 1) • q.1.1.1) := by
  have hfst : euc4FstCLM (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
      s • q.1.1.1 := by ext i; fin_cases i <;> rfl
  have hsnd : euc4SndCLM (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
      q.1.2.1 := by ext i; fin_cases i <;> rfl
  have hn : ‖s • q.1.1.1‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,mem_sphere_zero_iff_norm.mp q.2,mul_one]
  unfold cdx25B_baseAnnulusCoord
  simp only [hfst,hsnd,hn,smul_smul]
  rw [div_mul_cancel₀ _ hs.ne']

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Make a regular exterior annulus with explicit full framed endpoint
coordinates on the actual retained base. The positive excess and both
normal widths are quantified in the output; the entire closed annulus
lies in the stated exterior shell and avoids all Stage-1 bodies and Z. -/
theorem cdxSolV3B_raw_base_annulus_full_rims
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} (budget : ℝ) (hbudget : 0 < budget)
    {a b : Euc 2} (hab : a ≠ b)
    (ha : ‖a‖ < 1/2) (hb : ‖b‖ < 1/2)
    (hac : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖a-(S1.C k).u j‖)
    (hbc : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖b-(S1.C k).u j‖)
    {Z : Set M} (hZ : IsClosed Z) (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let Fstr := (S1.B.base k).F (S1.ρ k)
    ∃ (Ψ : SmoothEucDiffeo 2) (y d R e : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < d ∧ 0 < e ∧ 1 < R-e ∧ R+e < 1+budget ∧
      Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) = a ∧
      Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = b ∧
      A.F = Fstr ∘ cdx25B_baseAnnulusCoord Ψ y d R e ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        Fstr (euc2ProdToEuc4
          (Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y+d*q.1.2.1 0]),
            (R+e*q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        Fstr (euc2ProdToEuc4
          (Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y+d*q.1.2.1 0]),
            (R+e*q.1.2.1 1) • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        R-e ≤ ‖(euc4ToEuc2Prod (cdx25B_baseAnnulusCoord Ψ y d R e z)).2‖ ∧
        ‖(euc4ToEuc2Prod (cdx25B_baseAnnulusCoord Ψ y d R e z)).2‖ ≤ R+e) ∧
      Disjoint (A.F '' cdx25B_annulus) (Z ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) := by
  intro Fstr
  obtain ⟨Ψ,y,d,hd,ha',hb',hstrip⟩ :=
    cdx25B_exists_smooth_retainedStrip (by norm_num : 0 < (1/2 : ℝ))
      ((S1.C k).size_pos (S1.δ k)) ((S1.C k).size_half (S1.δ k))
      ((S1.C k).size_gap (S1.δ k)) hab ha hb hac hbc
  let B : Set (Euc 2) := {p | |p 0| ≤ 1/4+d ∧ |p 1-y| ≤ d}
  let S : Set (Euc 2) := Ψ.toEquiv '' B
  have hBcl : IsClosed B :=
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const).abs continuous_const)
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : Euc 2) (1/4+2*d+|y|)).of_isClosed_subset hBcl ?_
    intro p hp
    rw [mem_closedBall_zero_iff]
    have hp0 : |p 0| ≤ 1/4+d := hp.1
    have hp1 : |p 1| ≤ d+|y| := by
      have h := abs_add_le (p 1-y) y
      rw [sub_add_cancel] at h
      linarith [hp.2]
    have hs : ‖p‖^2 = (p 0)^2+(p 1)^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
    have h1 : ‖p‖ ≤ |p 0|+|p 1| := by
      nlinarith [norm_nonneg p,abs_nonneg (p 0),abs_nonneg (p 1),sq_abs (p 0),sq_abs (p 1),
        mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    linarith
  have hS : IsCompact S := hB.image Ψ.contDiff_toFun.continuous
  have hStrict (u : Euc 2) (hu : u ∈ S) :
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖ := by
    rcases hu with ⟨p,hp,rfl⟩
    obtain ⟨h₁,h₂⟩ := hstrip p hp.1 hp.2
    exact ⟨h₁.trans (by norm_num),h₂⟩
  obtain ⟨ε,V,hε,hεle,hV,hFcd,hFbij,hFinj,hExt⟩ :=
    raw_exterior_room (S1 := S1) k hS hStrict hZ hClear budget hbudget
  let R := 1+ε/2
  let e := ε/4
  have he : 0 < e := by dsimp [e]; positivity
  have hRlo : 1 < R-e := by dsimp [R,e]; linarith
  have hRhi : R+e < 1+budget := by dsimp [R,e]; linarith
  let L := cdx25B_baseAnnulusCoord Ψ y d R e
  let U₀ := cdx25B_baseAnnulusDom R e
  obtain ⟨hLinj,hLbij⟩ := cdx25B_baseAnnulus_regular Ψ y hd.ne' he.ne'
  have hAnn (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      z ∈ U₀ ∧ euc4FstCLM (L z) ∈ S ∧
      R-e ≤ ‖euc4SndCLM (L z)‖ ∧ ‖euc4SndCLM (L z)‖ ≤ R+e := by
    have hu : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu' : ‖euc4FstCLM z‖ ≤ 3/2 := hz.2.1
    have hw (i : Fin 2) : |(euc4SndCLM z) i| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) i).trans hz.2.2
    have hlo : R-e ≤ R+e*(euc4SndCLM z) 1 := by
      nlinarith [mul_nonneg he.le (show 0 ≤ (euc4SndCLM z) 1+1 by linarith [(abs_le.mp (hw 1)).1])]
    have hhi : R+e*(euc4SndCLM z) 1 ≤ R+e := by
      nlinarith [mul_nonneg he.le (show 0 ≤ 1-(euc4SndCLM z) 1 by linarith [(abs_le.mp (hw 1)).2])]
    have hzU : z ∈ U₀ := ⟨norm_ne_zero_iff.mp (by linarith),by linarith⟩
    refine ⟨hzU,?_,?_,?_⟩
    · let p : Euc 2 := WithLp.toLp 2 ![‖euc4FstCLM z‖-5/4, y+d*(euc4SndCLM z) 0]
      have hp : p ∈ B := by
        change |‖euc4FstCLM z‖-5/4| ≤ 1/4+d ∧ |y+d*(euc4SndCLM z) 0-y| ≤ d
        constructor
        · exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [add_sub_cancel_left,abs_mul,abs_of_pos hd]
          exact mul_le_of_le_one_right hd.le (hw 0)
      refine ⟨p,hp,?_⟩
      change Ψ.toEquiv p = (euc4ToEuc2Prod (euc2ProdToEuc4 (Ψ.toEquiv p,_))).1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [cdx25B_baseAnnulus_norm Ψ y d R e hzU]; exact hlo
    · rw [cdx25B_baseAnnulus_norm Ψ y d R e hzU]; exact hhi
  let U := U₀ ∩ L ⁻¹' V
  have hExt' (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      L z ∈ V ∧ Fstr (L z) ∉ Z ∪ ⋃ l, (S1.T l).stage.toThickened.thickening := by
    obtain ⟨_,hs,hlo,hhi⟩ := hAnn z hz
    have hεhi : R+e ≤ 1+ε := by dsimp [R,e]; linarith
    have h := hExt _ hs _ (hRlo.trans_le hlo) (hhi.trans hεhi)
    change euc2ProdToEuc4 (euc4ToEuc2Prod (L z)) ∈ V ∧
      Fstr (euc2ProdToEuc4 (euc4ToEuc2Prod (L z))) ∉ _ at h
    simpa only [euc2ProdToEuc4_euc4ToEuc2Prod] using h
  have hSub : cdx25B_annulus ⊆ U :=
    fun z hz => ⟨(hAnn z hz).1,(hExt' z hz).1⟩
  obtain ⟨hU,hCD,hBij⟩ := cdx25B2_precomp_regular
    (cdx25B_baseAnnulusDom_open R e) hV hFcd hFbij
    (cdx25B_baseAnnulus_contDiffOn Ψ y d R e) hLbij
  let A : Cdx25B2RegularAnnulus M :=
    ⟨U,Fstr ∘ L,hU,hSub,hCD,hBij,
      fun z hz w hw heq => hLinj (hSub hz).1 (hSub hw).1
        (hFinj (hSub hz).2 (hSub hw).2 heq)⟩
  refine ⟨Ψ,y,d,R,e,A,hd,he,hRlo,hRhi,ha',hb',rfl,?_,?_,?_,?_⟩
  · intro q
    change Fstr (L (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [← one_smul ℝ q.1.1.1,show L = cdx25B_baseAnnulusCoord Ψ y d R e from rfl,
      cdxSolV3B_exterior_strip_radius Ψ y d R e zero_lt_one,
      show (1 : ℝ)-5/4 = -(1/4) by norm_num]
    rw [one_smul]
  · intro q
    change Fstr (L _) = _
    rw [show L = cdx25B_baseAnnulusCoord Ψ y d R e from rfl,
      cdxSolV3B_exterior_strip_radius Ψ y d R e (by norm_num : (0:ℝ)<3/2),
      show (3/2 : ℝ)-5/4 = 1/4 by norm_num]
  · intro z hz
    exact (hAnn z hz).2.2
  · exact disjoint_left.mpr (by rintro _ ⟨z,hz,rfl⟩; exact (hExt' z hz).2)

end Actual
#print axioms cdxSolV3B_exterior_strip_radius
#print axioms cdxSolV3B_raw_base_annulus_full_rims
end Poincare4DModern.Core
