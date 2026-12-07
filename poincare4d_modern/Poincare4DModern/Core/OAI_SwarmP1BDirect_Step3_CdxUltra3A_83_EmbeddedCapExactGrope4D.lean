import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_03B_CollarGlueAndHeight4To24D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_Helpers4D

/-!
# Embedded caps to arbitrary-height gropes with exact germ

If an embedded cap already lies off the prohibited set except for its
boundary, its positive-height grope upgrade can be performed in any
open room containing the whole cap away from that boundary. A genuinely
inner cut provides a seam off the prohibited set; gluing restores the
actual cap's ambient extended map near the attaching circle.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1800000 in
theorem cdxUltra3A_embeddedCap_exactGrope
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    (a : ℕ) (R : Set M) (hRo : IsOpen R)
    (hRK : Disjoint R K)
    (hR : range C.disc.framing \ range b.map ⊆ R) :
    ∃ G : SmoothModelGrope4D b (a + 1), ∃ R_col : ℝ,
      R_col < 1 ∧
      (∀ z : Euc4, R_col < ‖(euc4ToEuc2Prod z).1‖ →
        G.stage.baseMap z = C.disc.extMap z) ∧
      G.carrier \ range b.map ⊆ R ∧
      G.carrier ⊆ range C.disc.framing ∪ R := by
  let r₀ : ℝ := 3 / 4
  have hr₀ : 0 < r₀ := by norm_num [r₀]
  have hr₁ : r₀ < 1 := by norm_num [r₀]
  let Rcut := step1_l17_5_restrictCap C hInj hr₀ hr₁
  let b_in := Rcut.1
  let C_in := Rcut.2.1
  let mkP (p : StandardHandle) : StandardHandle :=
    (⟨r₀ • p.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      nlinarith [hr₀, hr₁, norm_nonneg p.1.1, mem_closedBall_zero_iff.mp p.1.2])⟩, p.2)
  have hFrame (p : StandardHandle) : C_in.disc.framing p = C.disc.framing (mkP p) :=
    Rcut.2.2.2 p
  have hNorm (p : StandardHandle) : ‖(mkP p).1.1‖ = r₀ * ‖p.1.1‖ := by
    simp [mkP, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
  have hIp : Injective mkP := by
    intro p q he
    have h2 : (mkP p).2 = (mkP q).2 := congrArg Prod.snd he
    change p.2 = q.2 at h2
    exact Prod.ext (Subtype.ext (smul_right_injective Euc2 hr₀.ne'
      (congrArg (fun p : StandardHandle => p.1.1) he))) h2
  have hCinInj : Injective C_in.disc.framing := fun p q he =>
    hIp (hInj ((hFrame p).symm.trans (he.trans (hFrame q))))
  have hCin_sub : range C_in.disc.framing ⊆ range C.disc.framing := by
    rintro _ ⟨p, rfl⟩
    exact ⟨mkP p, (hFrame p).symm⟩
  have hCin_R : range C_in.disc.framing ⊆ R := by
    rintro _ ⟨p,rfl⟩
    apply hR
    refine ⟨hCin_sub (mem_range_self p), ?_⟩
    rintro ⟨q,hq⟩
    have he : q.1 = mkP p := hInj ((C.disc.agrees_boundary q).trans (hq.trans (hFrame p)))
    have hqnorm : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hpnorm : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    rw [he,hNorm] at hqnorm
    nlinarith [mul_le_mul_of_nonneg_left hpnorm hr₀.le]
  have hSeam_in : range b_in.map ⊆ range C_in.disc.framing := by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.1,C_in.disc.agrees_boundary p⟩
  have hb_in (p : attachingRegion) :
      b_in.map p = C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1)) := by
    rw [← Rcut.2.2.1, C_in.disc.extMap_eq, C_in.disc.agrees_boundary]
  obtain ⟨G_in, hGc, hGb, hGcap⟩ := upgrade_embedded_cap_to_height_succ a C_in hCinInj
  let Ann := C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}
  have hInnerAnn : Disjoint (C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Ann := by
    rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    have he' : q = mkP p := hInj (he.trans (hFrame p))
    have hpn : ‖p.1.1‖ < 1 := mem_ball_zero_iff.mp hp
    change r₀ ≤ ‖q.1.1‖ at hq
    rw [he',hNorm] at hq
    nlinarith [mul_lt_mul_of_pos_left hpn hr₀]
  have hGcapAnn : Disjoint G_in.capsCarrier Ann :=
    hInnerAnn.mono_left (hGcap.trans (image_mono fun _ hp => hp.1))
  have hBAnn : range b_in.map ⊆ Ann := by
    rintro _ ⟨p,rfl⟩
    refine ⟨mkP p.1, ?_, ?_⟩
    · change r₀ ≤ ‖(mkP p.1).1.1‖
      rw [hNorm, mem_sphere_zero_iff_norm.mp p.2, mul_one]
    · exact (hFrame p.1).symm.trans (C_in.disc.agrees_boundary p)
  have hGbodyAnn : G_in.bodyCarrier ∩ Ann = range b_in.map := by
    refine Subset.antisymm (fun x hx => ?_) (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_in) hBAnn)
    by_contra h
    exact disjoint_left.mp hInnerAnn (hGb ⟨hx.1,h⟩) hx.2
  have hGopenAnn : Disjoint G_in.openCapsCarrier Ann :=
    hGcapAnn.mono_left (step1_grope_openCaps_sub_caps G_in)
  let V := R \ G_in.capsCarrier
  have hVopen : IsOpen V := hRo.sdiff (SmoothModelGrope4D.isCompact_capsCarrier _).isClosed
  have hVbdy : range b_in.map ⊆ V := by
    intro x hx
    exact ⟨hCin_R (hSeam_in hx), fun hcap => disjoint_left.mp hGcapAnn hcap (hBAnn hx)⟩
  have hV_K : Disjoint V K := hRK.mono_left sdiff_subset
  have hV_caps : Disjoint V G_in.openCapsCarrier :=
    disjoint_sdiff_self_left.mono_right (step1_grope_openCaps_sub_caps G_in)
  obtain ⟨G,R_col,hRcol,hGmap,hBody,hCapEq,_⟩ :=
    p1bStep3_uniEng_grope_attach_outerCapCollar C hInj (by norm_num [r₀]) hr₁
      hb_in G_in hGbodyAnn hGopenAnn V hVopen hVbdy hV_K hV_caps
  have hBodySub : G.bodyCarrier ⊆ range C.disc.framing ∪ R := by
    refine hBody.trans (union_subset (union_subset ?_ ?_) ?_)
    · exact subset_union_left.trans (hGc.trans (hCin_sub.trans subset_union_left))
    · exact (image_subset_range _ _).trans subset_union_left
    · exact sdiff_subset.trans subset_union_right
  have hCapSub : G.capsCarrier ⊆ range C.disc.framing ∪ R := by
    rw [hCapEq]
    exact subset_union_right.trans (hGc.trans (hCin_sub.trans subset_union_left))
  have hSub := union_subset hBodySub hCapSub
  refine ⟨G,R_col,hRcol,hGmap,?_,hSub⟩
  intro x hx
  rcases hSub hx.1 with hC | hR'
  · exact hR ⟨hC,hx.2⟩
  · exact hR'

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_embeddedCap_exactGrope
