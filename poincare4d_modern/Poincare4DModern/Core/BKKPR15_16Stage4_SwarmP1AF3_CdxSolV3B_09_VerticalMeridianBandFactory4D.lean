import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_06_FramedExteriorStripRims4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04A_ExteriorShellBaseBridge4D

/-!
# Retained-side vertical-to-vertical framed meridian bands

The raw exterior room construction is used on the compact strip
together with a small receiving disk. Unlike a core-only annulus,
the resulting band has both normal coordinates tangent to the base
plane at each endpoint. The two radii and the outer normal width are
independently selectable in one exact safe room.

This retained-side version does not require a separate neck-split
premise. It reaches the prescribed pole in the base coordinates but
does not identify that meridian with a donor-chord collar.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff
open private raw_exterior_room from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02A_RawExteriorBaseAnnulus4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- All sufficiently small positive exterior radial bands and all small
receiving widths have regular four-dimensional meridian annuli. At the
outer endpoint the full normal disk is a *flat base disk*, not a radial
strip in the normal plane. The image is contained in the one fixed base
chart, enabling exact disjointness of distinct radial bands. -/
theorem cdxSolV3B_raw_vertical_meridian_band_factory
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {a b : Euc 2} (hab : a ≠ b)
    (ha : ‖a‖ < 1/2) (hb : ‖b‖ < 1/2)
    (hac : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖a-(S1.C k).u j‖)
    (hbc : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖b-(S1.C k).u j‖)
    (cut : ℝ) (hcut : 0 < cut)
    {Z : Set M} (hZ : IsClosed Z) (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let F := (S1.B.base k).F (S1.ρ k)
    ∃ (ε ρ_max : ℝ) (V : Set Euc4),
      0 < ε ∧ ε ≤ 1/8 ∧ 0 < ρ_max ∧ IsOpen V ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V ∧
      (∀ w ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F w) ∘ F) w)) ∧
      InjOn F V ∧
      ∀ {R_lo R_hi ρ : ℝ}, 1 < R_lo → R_lo < R_hi → R_hi < 1+ε →
        0 < ρ → ρ ≤ ρ_max → ∀ flipW : Bool,
        ∃ (a_exit : Euc 2) (δ_out : ℝ) (A : Cdx25B2RegularAnnulus M),
          0 < δ_out ∧ closedBall a_exit δ_out ⊆ ball a cut ∧
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) = F (euc2ProdToEuc4
              (a_exit+δ_out • tgReflY2D flipW q.1.2.1,R_lo • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = F
              (euc2ProdToEuc4 (b+ρ • tgReflY2D flipW q.1.2.1,R_hi • q.1.1.1))) ∧
          A.F '' cdx25B_annulus ⊆
            F '' (V ∩ {w | R_lo ≤ ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ R_hi}) ∧
          Disjoint (A.F '' cdx25B_annulus) (Z ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) := by
  intro F
  obtain ⟨Ψ,y,d,hd,hΨa,hΨb,hstrip⟩ :=
    cdx25B_exists_smooth_retainedStrip (by norm_num : 0 < (1/2 : ℝ))
      ((S1.C k).size_pos (S1.δ k)) ((S1.C k).size_half (S1.δ k))
      ((S1.C k).size_gap (S1.δ k)) hab ha hb hac hbc
  let B : Set (Euc 2) := {p | |p 0| ≤ 1/4+d ∧ |p 1-y| ≤ d}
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
      nlinarith [norm_nonneg p,abs_nonneg (p 0),abs_nonneg (p 1),
        sq_abs (p 0),sq_abs (p 1),mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    linarith
  let Ret : Set (Euc 2) := {u | ‖u‖ < 1 ∧
    ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖}
  have hRet : IsOpen Ret := by
    have hEq : Ret = ball 0 1 ∩ ⋂ j : Fin (S1.C k).g,
      {u | (S1.δ k).1 j < ‖u-(S1.C k).u j‖} := by
      ext u; simp [Ret]
    rw [hEq]
    exact isOpen_ball.inter (isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  have hbRet : b ∈ Ret := ⟨hb.trans (by norm_num),hbc⟩
  obtain ⟨ρ₀,hρ₀,hρsub⟩ := Metric.isOpen_iff.mp hRet b hbRet
  let ρ_max := ρ₀/2
  have hρmax : 0 < ρ_max := half_pos hρ₀
  let S : Set (Euc 2) := closedBall b ρ_max ∪ Ψ.toEquiv '' B
  have hS : IsCompact S := (isCompact_closedBall _ _).union (hB.image Ψ.contDiff_toFun.continuous)
  have hSRet : S ⊆ Ret := by
    intro u hu
    rcases hu with hu | ⟨p,hp,rfl⟩
    · exact hρsub (closedBall_subset_ball (half_lt_self hρ₀) hu)
    · obtain ⟨h₁,h₂⟩ := hstrip p hp.1 hp.2
      exact ⟨h₁.trans (by norm_num),h₂⟩
  obtain ⟨ε,V,hε,hεle,hV,hFcd,hFbij,hFinj,hExt⟩ :=
    raw_exterior_room (S1 := S1) k hS (fun u hu => hSRet hu) hZ hClear (1/8) (by norm_num)
  refine ⟨ε,ρ_max,V,hε,hεle,hρmax,hV,hFcd,hFbij,hFinj,?_⟩
  intro R_lo R_hi ρ hlo hlt hhi hρ hρle flip
  obtain ⟨a_exit,δ_out,A_euc,hδ,_,hExit,hIn,hOut,hRange⟩ :=
    sub24Prot_04A_euc_vertical_to_vertical_bridge Ψ y hd hρ hcut hlo hlt flip
  have hMem (w : Euc4) (hw : w ∈ cdx25B_annulus) :
      (euc4ToEuc2Prod (A_euc.F w)).1 ∈ S ∧
      1 < ‖(euc4ToEuc2Prod (A_euc.F w)).2‖ ∧
      ‖(euc4ToEuc2Prod (A_euc.F w)).2‖ ≤ 1+ε := by
    obtain ⟨hu,hr₁,hr₂⟩ := hRange w hw
    refine ⟨?_,hlo.trans_le hr₁,hr₂.trans hhi.le⟩
    rcases hu with hp | hs
    · rw [hΨb] at hp
      exact Or.inl (closedBall_subset_closedBall hρle hp)
    · exact Or.inr hs
  have hV' (w : Euc4) (hw : w ∈ cdx25B_annulus) :
      A_euc.F w ∈ V ∧ F (A_euc.F w) ∉ Z ∪ ⋃ l, (S1.T l).stage.toThickened.thickening := by
    obtain ⟨hu,h1,h2⟩ := hMem w hw
    have h := hExt _ hu _ h1 h2
    change euc2ProdToEuc4 (euc4ToEuc2Prod (A_euc.F w)) ∈ V ∧
      F (euc2ProdToEuc4 (euc4ToEuc2Prod (A_euc.F w))) ∉ _ at h
    simpa only [euc2ProdToEuc4_euc4ToEuc2Prod] using h
  let A := cdx25B2_postcomp_regular A_euc hV hFcd hFbij hFinj
    (show A_euc.F '' cdx25B_annulus ⊆ V from image_subset_iff.mpr fun w hw => (hV' w hw).1)
  have hF_eq (w : Euc4) : A.F w = F (A_euc.F w) := rfl
  refine ⟨a_exit,δ_out,A,hδ,?_,?_,?_,?_,?_⟩
  · rwa [hΨa] at hExit
  · intro q
    rw [hF_eq,hIn]
  · intro q
    rw [hF_eq,hOut,hΨb]
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨A_euc.F w,⟨(hV' w hw).1,(hRange w hw).2⟩,rfl⟩
  · exact disjoint_left.mpr (by rintro _ ⟨w,hw,rfl⟩; exact (hV' w hw).2)

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
/-- In a single injective base chart, bands with strictly separated
normal radii are disjoint including all their closed rims. -/
theorem cdxSolV3B_vertical_bands_disjoint {F : Euc4 → M} {V : Set Euc4}
    (hInj : InjOn F V) {A B : Set M} {r₁ r₂ s₁ s₂ : ℝ}
    (hsep : r₂ < s₁)
    (hA : A ⊆ F '' (V ∩ {z | r₁ ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r₂}))
    (hB : B ⊆ F '' (V ∩ {z | s₁ ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ s₂})) :
    Disjoint A B := by
  rw [disjoint_left]
  intro m hm hn
  obtain ⟨x,hx,hx'⟩ := hA hm
  obtain ⟨y,hy,hy'⟩ := hB hn
  have he : x = y := hInj hx.1 hy.1 (hx'.trans hy'.symm)
  rw [he] at hx
  exact (not_le_of_gt hsep) (hy.2.1.trans hx.2.2)

#print axioms cdxSolV3B_raw_vertical_meridian_band_factory
#print axioms cdxSolV3B_vertical_bands_disjoint
end Poincare4DModern.Core
