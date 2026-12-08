import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_33_VerticalSlabObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1A_ChildATaperV3_4D

/-! Uniform radial room needed by the compact slab on a fixed literal body. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep}

/-- Fix a retained branch, a radial floor and a positive slab width.
One cutoff strictly below one sees a retained point in every vertical slab
whose centre lies in the standard interval. -/
theorem cdxAstra25_fixed_body_uniform_slab_hit
    (Body : Extra05ESub25BodyData G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {a d : ℝ} (ha : a < 1) (hd : 0 < d) :
    ∃ R : ℝ, R < 1 ∧ ∀ t ∈ Set.Icc (-1/4 : ℝ) (1/4),
      ∃ q : Euc4, a < ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ R ∧
        ‖euc4SndCLM q‖ < 15/16 ∧ |(euc4SndCLM q) 0 - t| < d ∧
        (G.C y).disc.extMap q ∈ (Body.branch y).bodyEnv := by
  classical
  obtain ⟨C',b,hb,hSub,hKeep⟩ := cdx25p1_body_retains_outer_tail Body y
  let I := Set.Icc (-1/4 : ℝ) (1/4)
  have hit (t : I) : ∃ q : Euc4, a < ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ < 1 ∧
      ‖euc4SndCLM q‖ < 15/16 ∧ |(euc4SndCLM q) 0 - t.val| < d ∧
      (G.C y).disc.extMap q ∈ (Body.branch y).bodyEnv := by
    let v : Euc 2 := WithLp.toLp 2 ![t.val, 0]
    have hv : ‖v‖ ≤ 1/4 := by
      have hs : ‖v‖^2 = t.val^2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v, Real.norm_eq_abs]
      nlinarith [t.property.1, t.property.2,
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr t.property.1)]
    let w : ClosedD2 := ⟨v,mem_closedBall_zero_iff.mpr (hv.trans (by norm_num))⟩
    let U := {q : Euc4 | a < ‖euc4FstCLM q‖} ∩
      ({q : Euc4 | ‖euc4SndCLM q‖ < 15/16} ∩
        {q : Euc4 | |(euc4SndCLM q) 0 - t.val| < d})
    have hU : IsOpen U := (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          euc4SndCLM.continuous).sub continuous_const).abs continuous_const))
    have coords (p : StandardHandle) :
        euc4FstCLM (handleToEuc4 p) = (p.1 : Euc 2) ∧
        euc4SndCLM (handleToEuc4 p) = (p.2 : Euc 2) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _ ∧
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨rfl,rfl⟩
    have hAtt (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ = 1) (hpw : p.2 = w) :
        handleToEuc4 p ∈ U := by
      change a < ‖euc4FstCLM _‖ ∧ ‖euc4SndCLM _‖ < 15/16 ∧ |(euc4SndCLM _) 0 - t.val| < d
      rw [(coords p).1,(coords p).2,hp,hpw]
      refine ⟨ha,hv.trans_lt (by norm_num),?_⟩
      simpa only [show (w.val) 0 = t.val from rfl,sub_self,abs_zero] using hd
    obtain ⟨p,q,hp,hq,hqU,he⟩ :=
      cdx25p1_subcap_meets_interior_of_boundary_neighborhood (G.C y) C' hSub hb w U hU hAtt
    refine ⟨handleToEuc4 q,hqU.1,(coords q).1.symm ▸ hq,hqU.2.1,hqU.2.2,?_⟩
    rw [(G.C y).disc.extMap_eq q,he]
    exact hKeep p hp
  choose q hq using hit
  let V (i : I) := {t : ℝ | |(euc4SndCLM (q i)) 0 - t| < d}
  have hV (i : I) : IsOpen (V i) :=
    isOpen_lt (continuous_const.sub continuous_id).abs continuous_const
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover V hV (fun t ht =>
    mem_iUnion.mpr ⟨⟨t,ht⟩,(hq ⟨t,ht⟩).2.2.2.1⟩)
  let A := insert 0 ((fun i : I => ‖euc4FstCLM (q i)‖) '' (s : Set I))
  have hc : IsCompact A := ((s.finite_toSet.image _).insert 0).isCompact
  obtain ⟨R,hR,hmax⟩ := hc.exists_isMaxOn ⟨0,mem_insert _ _⟩ continuous_id.continuousOn
  have hR1 : R < 1 := by
    rcases hR with h | ⟨i,_,rfl⟩
    · simpa only [h] using (zero_lt_one : (0 : ℝ) < 1)
    · exact (hq i).2.1
  refine ⟨R,hR1,?_⟩
  intro t ht
  obtain ⟨i,hi,hit'⟩ := mem_iUnion₂.mp (hs ht)
  exact ⟨q i,(hq i).1,hmax (mem_insert_of_mem _ ⟨i,hi,rfl⟩),(hq i).2.2.1,hit',(hq i).2.2.2.2⟩

/-- On one literal body, with a fixed upper bound on the radial floor and
a fixed positive lower bound on the slab width, admissible V3 compression
parameters are bounded away from zero. The offset may vary freely. -/
theorem cdxAstra25_fixed_body_v3_compression_floor
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus)
    {a d : ℝ} (ha : a < 1) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : R2BSub25ChildAShellSpecV3 Body,
      S.r_near x j ≤ a → d ≤ S.δ_τ x j → c < (S.entryBundle x j).c_Lam := by
  let y := s2bOppBranch ((Body.branch x).target j)
  obtain ⟨R,hR,h⟩ := cdxAstra25_fixed_body_uniform_slab_hit Body y ha hd
  refine ⟨64*(1-R),by linarith,?_⟩
  intro S hNear hWidth
  have ht : 8 * S.τ_star x j ∈ Set.Icc (-1/4 : ℝ) (1/4) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (S.hτ_tight x j)
    constructor <;> linarith
  obtain ⟨q,hl,hu,hw,htq,hm⟩ := h _ ht
  by_contra! hle
  exact S.hCompactSlab_clear_body x j q (hNear.trans_lt hl) (by linarith) hw
    (htq.trans_le hWidth) (mem_iUnion.mpr ⟨y,hm⟩)

/-- Every V3 longitude requires a point of the opposite generic framing to
be omitted by the entire body. Its base radius is the compact slab endpoint.
In particular, a body which keeps the opposite generic cap in full cannot
support this longitude. -/
theorem cdxAstra25_specV3_requires_opposite_cap_thinning
    (Body : Extra05ESub25BodyData G) (S : R2BSub25ChildAShellSpecV3 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
    let y := s2bOppBranch ((Body.branch x).target j)
    ∃ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 - (S.entryBundle x j).c_Lam / 64 ∧
      ((p.2 : Euc 2) 0 = 8 * S.τ_star x j) ∧
      (G.C y).disc.framing p ∉ ⋃ z, (Body.branch z).bodyEnv := by
  let C := S.entryBundle x j
  let b := 1 - C.c_Lam / 64
  have hnear : S.r_near x j < b := by
    dsimp only [b]
    linarith [C.hc_le_gap,(S.hr_cor_hi x j).2,C.hc_pos]
  have hb0 : 0 < b := by dsimp only [b]; linarith [C.hc_le_half]
  have hb1 : b ≤ 1 := by dsimp only [b]; linarith [C.hc_pos]
  let u : Euc 2 := b • torusBaseE0
  have hu : ‖u‖ = b := by
    dsimp only [u]
    rw [norm_smul,Real.norm_of_nonneg hb0.le,norm_torusBaseE0,mul_one]
  let w : Euc 2 := WithLp.toLp 2 ![8 * S.τ_star x j,0]
  have hw : ‖w‖ ≤ 1/4 := by
    have hs : ‖w‖^2 = (8 * S.τ_star x j)^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [w,Real.norm_eq_abs,abs_of_pos (S.hτ_pos x j)]
    obtain ⟨hl,hr⟩ := abs_le.mp (S.hτ_tight x j)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr (hu ▸ hb1)⟩,
    ⟨w,mem_closedBall_zero_iff.mpr (hw.trans (by norm_num))⟩)
  have coords : euc4FstCLM (handleToEuc4 p) = u ∧ euc4SndCLM (handleToEuc4 p) = w := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _ ∧ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨rfl,rfl⟩
  refine ⟨p,hu,rfl,?_⟩
  rw [← (G.C _).disc.extMap_eq p]
  apply S.hCompactSlab_clear_body x j
  · rwa [coords.1,hu]
  · rw [coords.1,hu]
  · rw [coords.2]; exact hw.trans_lt (by norm_num)
  · rw [coords.2,show w 0 = 8 * S.τ_star x j from rfl,sub_self,abs_zero]
    exact (mul_pos (by norm_num : (0:ℝ)<8) (S.hp_params x j).hεt1_pos).trans (S.hδτ_gt x j)

#print axioms cdxAstra25_fixed_body_uniform_slab_hit
#print axioms cdxAstra25_fixed_body_v3_compression_floor

#print axioms cdxAstra25_specV3_requires_opposite_cap_thinning

end Poincare4DModern.Core
