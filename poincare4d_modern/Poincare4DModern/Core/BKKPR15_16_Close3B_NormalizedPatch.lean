import Poincare4DModern.Core.BKKPR15_16_Close3B_PrivatePatch
import Poincare4DModern.Core.BKKPR15_16Stage4V3NormalizationWitness4D

/-!
# Private-hit patch in the literal normalized stage coordinates

Once actual torus pieces have been selected, the existing normalization
witness transfers the private hit into a strictly retained coordinate disk.
The full normal fiber is preserved. No closing sphere is asserted here.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Generic

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {U : Set M}

/-- Witness the normalization actually chosen by Stage1PuncturedTubing. -/
theorem close3b_stage1_normalization (T : Stage1PuncturedTubing b U) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ x : Euc2, 1 ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (∀ j : Fin T.g, ∀ w : Euc2, ‖w‖ ≤ 1 →
        ψ.toEquiv (punctureCenter T.g j + punctureRadius T.g • w) = T.u j + T.δ j • w) ∧
      (∀ x v : Euc2, T.stage.baseMap (euc2ProdToEuc4 (x,v)) =
        T.F (euc2ProdToEuc4 (ψ.toEquiv x,v))) := by
  obtain ⟨ψ,hfix,hpun,hmap⟩ :=
    SmoothModelSurfaceStage4D.ofMultiPuncturedBase_exists_normalization_v3
      T.hg T.u T.δ T.hδ0 T.hu_in T.hu_disj T.F T.UF T.hUF_open T.hF_cd T.hF_bij T.hF_dom T.hF_inj
      T.hF_K T.hF_b T.torusMap T.torusOpenDom T.htor_open T.htor_cd T.htor_bij T.htor_dom T.htor_inj
      T.htor_pw T.htor_K T.seamParam T.hseam_glue T.hbase_inter_torus T.hseam_open
  refine ⟨ψ,hfix,hpun,?_⟩
  intro x v
  change (SmoothModelSurfaceStage4D.ofMultiPuncturedBase
    T.hg T.u T.δ T.hδ0 T.hu_in T.hu_disj T.F T.UF T.hUF_open T.hF_cd T.hF_bij T.hF_dom T.hF_inj
    T.hF_K T.hF_b T.torusMap T.torusOpenDom T.htor_open T.htor_cd T.htor_bij T.htor_dom T.htor_inj
    T.htor_pw T.htor_K T.seamParam T.hseam_glue T.hbase_inter_torus T.hseam_open).val.baseMap
    (euc2ProdToEuc4 (x,v)) = _
  rw [hmap]
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- For the actual normalizing diffeomorphism, any strictly retained
central point has a positive normalized patch radius. The image under
normalization can be required to stay in any specified open subset of
the original strictly retained base. -/
theorem close3b_normalized_room (T : Stage1PuncturedTubing b U)
    (V : Set Euc2) (hV : IsOpen V) (x : Euc2) (hx : x ∈ V)
    (hxunit : ‖x‖ < 1) (hxpun : ∀ j, T.δ j < ‖x - T.u j‖) :
    ∃ (ψ : SmoothEucDiffeo 2) (c : Euc2) (s : ℝ),
      ψ.toEquiv c = x ∧ 0 < s ∧ ‖c‖ + s < 1 ∧
      (∀ j : Fin T.g, punctureRadius T.g + s < ‖c - punctureCenter T.g j‖) ∧
      (∀ w : ClosedD2, ψ.toEquiv (c + s • w.1) ∈ V) ∧
      (∀ y v : Euc2, T.stage.baseMap (euc2ProdToEuc4 (y,v)) =
        T.F (euc2ProdToEuc4 (ψ.toEquiv y,v))) := by
  classical
  obtain ⟨ψ,hfix,hpun,hmap⟩ := close3b_stage1_normalization T
  let c := ψ.toEquiv.symm x
  have hc : ψ.toEquiv c = x := ψ.toEquiv.apply_symm_apply x
  have hcu : ‖c‖ < 1 := by
    by_contra hn
    have heq := hfix c (le_of_not_gt hn)
    rw [hc] at heq
    exact hn (heq ▸ hxunit)
  have hcp (j : Fin T.g) : punctureRadius T.g < ‖c - punctureCenter T.g j‖ := by
    by_contra hn
    have hrad := punctureRadius_pos T.hg
    let w := (punctureRadius T.g)⁻¹ • (c - punctureCenter T.g j)
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hrad.le),
        inv_mul_le_iff₀ hrad,mul_one]
      exact le_of_not_gt hn
    have hwc : punctureCenter T.g j + punctureRadius T.g • w = c := by
      dsimp only [w]
      rw [smul_smul,mul_inv_cancel₀ hrad.ne',one_smul,add_sub_cancel]
    have heq := hpun j w hw
    rw [hwc,hc] at heq
    have hh := hxpun j
    rw [heq,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (T.hδ0 j).le] at hh
    exact (not_lt_of_ge (mul_le_of_le_one_right (T.hδ0 j).le hw)) hh
  have hVo : IsOpen (ψ.toEquiv ⁻¹' V) :=
    hV.preimage ψ.contDiff_toFun.continuous
  have hmem : c ∈ ψ.toEquiv ⁻¹' V := by change ψ.toEquiv c ∈ V; rw [hc]; exact hx
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hVo c hmem
  let I := Finset.univ (α := Fin T.g)
  have hI : I.Nonempty := ⟨⟨0,Nat.lt_of_succ_le T.hg⟩,Finset.mem_univ _⟩
  let d (j : Fin T.g) := ‖c - punctureCenter T.g j‖ - punctureRadius T.g
  obtain ⟨j₀,_,hmin⟩ := Finset.exists_min_image I d hI
  have hd : 0 < d j₀ := sub_pos.mpr (hcp j₀)
  let s := min (min ε (1 - ‖c‖)) (d j₀) / 2
  have hs : 0 < s := half_pos (lt_min (lt_min hε (sub_pos.mpr hcu)) hd)
  have hsε : s < ε := by
    have h := (min_le_left (min ε (1 - ‖c‖)) (d j₀)).trans (min_le_left _ _)
    dsimp only [s] at hs ⊢
    linarith only [hs,h]
  have hsu : ‖c‖ + s < 1 := by
    have h := (min_le_left (min ε (1 - ‖c‖)) (d j₀)).trans (min_le_right _ _)
    dsimp only [s] at hs ⊢
    linarith only [hs,h]
  have hsp (j : Fin T.g) : punctureRadius T.g + s < ‖c - punctureCenter T.g j‖ := by
    have h := min_le_right (min ε (1 - ‖c‖)) (d j₀)
    have h' := hmin j (Finset.mem_univ j)
    dsimp only [s,d] at hs ⊢ h h'
    linarith only [hs,h,h']
  refine ⟨ψ,c,s,hc,hs,hsu,hsp,?_,hmap⟩
  intro w
  apply hεV
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hs.le]
  exact (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp w.2)).trans_lt hsε

end Generic

section Prepared

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Q : P1APreparedStage3Output_piece η P}
  {C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k}
  {δ : ∀ k : Q.S.κ, (C k).Sizes}
  (B : P1ASeparatedBaseFamilies_piece Q C δ)
  (ρ : ∀ k : Q.S.κ, (B.base k).Thinning)

/-- At every private hit of a literal prepared input, after any compatible
torus selection, the literal normalized stage admits a full-width product
patch entirely in the retained base, missing all outer collars.
This proves the local geometric room for the fresh dual, but not its
closing part or a sphere parametrization. -/
theorem close3b_normalized_private_patch (k : Q.S.κ)
    (t : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))) :
    let T := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) t
    ∃ (c : Euc2) (s : ℝ), 0 < s ∧ ‖c‖ + s < 1 ∧
      (∀ j : Fin T.stage.toThickened.genus,
        punctureRadius T.stage.toThickened.genus + s <
          ‖c - punctureCenter T.stage.toThickened.genus j‖) ∧
      T.stage.baseMap (euc2ProdToEuc4 (c,0)) = Q.q k ∧
      (∀ u v : ClosedD2, T.stage.baseMap (euc2ProdToEuc4 (c+s • v.1,u.1)) ∈
        interior (B.N k)) ∧
      (∀ (u v : ClosedD2) (l : Q.S.κ),
        T.stage.baseMap (euc2ProdToEuc4 (c+s • v.1,u.1)) ∉ range (Q.S.outerCollar l).collarMap) := by
  classical
  let T := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) t
  obtain ⟨x,hx,_,hxroom,_⟩ := Q.private_hit_room k
  have hxgap (j : Fin (C k).g) : (δ k).1 j < ‖(x : Euc2) - (C k).u j‖ :=
    ((δ k).2 j).2.trans_lt ((C k).private_hit_clear x hx j)
  let V : Set Euc2 := {z | ‖z‖ < Q.bandStart k} ∩
    ⋂ j : Fin (C k).g, {z | (δ k).1 j < ‖z - (C k).u j‖}
  have hV : IsOpen V :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  have hxV : (x : Euc2) ∈ V := ⟨hxroom,mem_iInter.mpr hxgap⟩
  have hxunit : ‖(x : Euc2)‖ < 1 := hxroom.trans ((Q.bandStart_lt_half k).trans (by norm_num))
  obtain ⟨ψ,c,s,hc,hs,hsu,hsp,hVpatch,hmap⟩ :=
    close3b_normalized_room T V hV x.1 hxV hxunit hxgap
  have hcenter : T.stage.baseMap (euc2ProdToEuc4 (c,0)) = Q.q k := by
    rw [hmap,hc]
    exact (close3b_base_core_eq B ρ k x).trans hx
  have hPar (u v : ClosedD2) :
      ∃ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1/2 ∧
        (∀ j, (δ k).1 j ≤ ‖(p.1 : Euc2)-(C k).u j‖) ∧
        T.stage.baseMap (euc2ProdToEuc4 (c+s • v.1,u.1)) =
          (B.base k).F (ρ k) (handleToEuc4 p) := by
    let y := ψ.toEquiv (c+s • v.1)
    have hy : y ∈ V := hVpatch v
    have hyhalf : ‖y‖ < 1/2 := hy.1.trans (Q.bandStart_lt_half k)
    let p : StandardHandle := (⟨y,mem_closedBall_zero_iff.mpr
      (hyhalf.trans (by norm_num)).le⟩,u)
    refine ⟨p,hyhalf,fun j => (mem_iInter.mp hy.2 j).le,?_⟩
    rw [hmap]
    rfl
  refine ⟨c,s,hs,hsu,hsp,hcenter,?_,?_⟩
  · intro u v
    obtain ⟨p,_,hret,hEq⟩ := hPar u v
    rw [hEq]
    exact B.base_sub k (ρ k) ⟨handleToEuc4 p,⟨p,hret,rfl⟩,rfl⟩
  · intro u v l
    obtain ⟨p,hsmall,hret,hEq⟩ := hPar u v
    rw [hEq]
    exact close3b_central_retained_avoids_collars B ρ k l p hsmall hret

end Prepared

#print axioms close3b_stage1_normalization
#print axioms close3b_normalized_room
#print axioms close3b_normalized_private_patch
end Poincare4DModern.Core
