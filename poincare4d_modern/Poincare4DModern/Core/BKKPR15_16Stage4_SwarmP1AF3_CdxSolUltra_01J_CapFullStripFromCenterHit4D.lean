import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01H_FullStripDockExpansion4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z1_FramedPatchDisks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_LocalPert4D
import Batteries.Tactic.OpenPrivate

/-! A literal full-width strip on a cap after it reaches the chosen
wall point. This replaces an arbitrary regular coordinate germ at the
selected parameter by the explicit full-disc model on a positive disk. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private dockAffine_cd dockAffine_bij dockAffine_mem_box strip_vector_bound from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01H_FullStripDockExpansion4D
open private flipCoord4 from Poincare4DModern.Outer.BKKPR20_Step3_PartnerOrientation5D

private def flipBase (σ : Bool) (u : Euc2) : Euc2 :=
  WithLp.toLp 2 ![if σ then -u 0 else u 0,u 1]

private theorem flipBase_norm (σ : Bool) (u : Euc2) : ‖flipBase σ u‖ = ‖u‖ := by
  have h : ‖flipBase σ u‖^2 = ‖u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    cases σ <;> simp [flipBase, Real.norm_eq_abs]
  nlinarith [norm_nonneg (flipBase σ u),norm_nonneg u]

private theorem flipBase_coord (σ : Bool) (u n : Euc2) :
    cdxAstraV3B_coordinateFlip 0 σ (euc2ProdToEuc4 (u,n)) =
      euc2ProdToEuc4 (flipBase σ u,n) := by
  ext i
  cases σ <;> fin_cases i <;> rfl

/-- For a cap already transported to the center of a regular empty-band
wall dock, the full signed-wall chart can be installed over a positive
source disk while preserving its framed boundary. The only possible
new image points are inside that same dock. Outside both the source
room and the dock the original framed map is fixed. 
The two orientation choices are recorded, not assumed. -/
theorem cdxSolUltra_cap_fullStrip_of_center_hit
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (c₀ : ClosedD2) {ρ : ℝ}
    (hρ : 0 < ρ) (hInt : ‖c₀.1‖+ρ < 1)
    (F : Euc4 → M)
    (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F sub24Seal06WallBox)
    (hbij : ∀ z ∈ sub24Seal06WallBox, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hinj : InjOn F sub24Seal06WallBox) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hit : C.disc.core c₀ = F (WithLp.toLp 2 ![1,0,0,0]))
    (hAvoid : Disjoint (F '' sub24Seal07Box δ) (K ∪ range b.map)) :
    ∃ (D : SmoothCap4D b) (a : ℝ) (σ : Bool),
      0 < a ∧ a * (6/7) < ρ/2 ∧
      range D.disc.framing ⊆ range C.disc.framing ∪ F '' sub24Seal07Box δ ∧
      (∀ q : StandardHandle, ρ ≤ ‖q.1.1-c₀.1‖ →
        C.disc.framing q ∉ F '' sub24Seal07Box δ → D.disc.framing q = C.disc.framing q) ∧
      ∀ (u : Euc2) (v : ClosedD2), ‖u‖ ≤ 6/7 →
        D.disc.extMap (euc2ProdToEuc4 (c₀.1+a • u,v.1)) =
          F (WithLp.toLp 2 ![1+δ*(if σ then -u 0 else u 0), (7/4)*u 1,v.1 0/16,v.1 1/16]) := by
  let L := cdxSolUltra_dockAffine δ
  let H := F ∘ L
  let B := F '' sub24Seal07Box δ
  let U := L ⁻¹' sub24Seal06WallBox
  have hL := dockAffine_cd δ
  have hU : IsOpen U := sub24Seal06WallBox_isOpen.preimage hL.continuous
  have h0U : 0 ∈ U := (dockAffine_mem_box hδ hδ' (mem_closedBall_self zero_le_one)).2
  have hHcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H U :=
    hcd.comp hL.contMDiff.contMDiffOn (fun _ hz => hz)
  have hHbij : Bijective (fderiv ℝ (chartAt Euc4 (H 0) ∘ H) 0) := by
    have hm := hcd.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds h0U)
    have hd : DifferentiableAt ℝ (chartAt Euc4 (F (L 0)) ∘ F) (L 0) := by
      have hc := (contMDiffAt_iff.mp hm).2
      simpa [extChartAt,modelWithCornersSelf_coe] using
        (hc.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
    have heq : fderiv ℝ (chartAt Euc4 (H 0) ∘ H) 0 =
        (fderiv ℝ (chartAt Euc4 (F (L 0)) ∘ F) (L 0)).comp (fderiv ℝ L 0) :=
      fderiv_comp 0 hd (hL.differentiable (by simp) 0)
    rw [heq]
    exact (hbij _ h0U).comp (dockAffine_bij hδ.ne' 0)
  let q : StandardHandle := (c₀,⟨0,mem_closedBall_self zero_le_one⟩)
  have hL0 : L 0 = WithLp.toLp 2 ![1,0,0,0] := by
    ext i
    fin_cases i <;> norm_num [L,cdxSolUltra_dockAffine]
  have hHit : C.disc.extMap (handleToEuc4 q) = H 0 := by
    rw [C.disc.extMap_eq]
    change C.disc.core c₀ = F (L 0)
    rw [hL0,hit]
  obtain ⟨d₀,A,hd₀,hA0,hAcd,hAbij,hAeq⟩ :=
    cdxAstraV3B_cap_centered_regular_germ C q hU h0U hHcd hHbij hHit
  let c : Fin 1 → Euc2 := fun _ => c₀.1
  let rad : Fin 1 → ℝ := fun _ => ρ
  have ha : ∀ i, 0 < rad i := fun _ => hρ
  have hc : ∀ i, ‖c i‖+rad i < 1 := fun _ => hInt
  have hpw : Pairwise fun i j : Fin 1 => Disjoint (ball (c i) (rad i)) (ball (c j) (rad j)) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have hpw' : Pairwise fun i j : Fin 1 => rad i + rad j < ‖c i-c j‖ :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have hsub (i : Fin 1) : ball (c i) (rad i) ⊆ OpenD2 := by
    intro z hz
    have h := mem_ball.mp hz
    rw [dist_eq_norm] at h
    apply mem_ball_zero_iff.mpr
    have ht := norm_sub_norm_le z (c i)
    linarith [hc i]
  have hG (i : Fin 1) : ∃ (d : ℝ) (A : Euc4 → Euc4), 0 < d ∧ A 0 = 0 ∧
      ContDiffOn ℝ ∞ A (ball 0 d) ∧ Bijective (fderiv ℝ A 0) ∧
      ∀ z ∈ ball 0 d, C.disc.extMap (euc2ProdToEuc4 (c i,0) + A z) = H z := by
    refine ⟨d₀,A,hd₀,hA0,hAcd,hAbij,?_⟩
    intro z hz
    simpa only [q,handleToEuc4,c,zero_add] using hAeq z hz
  obtain ⟨C',σ,d,s,hds,hCsub,hOutside,hPatch⟩ :=
    cdxAstraV3B_prescribe_framed_patch_disks C c rad ha hsub hpw (fun _ => H) hG
  let t := min (d 0) (s 0)
  have ht : 0 < t := lt_min (hds 0).1 (hds 0).2.2.1
  obtain ⟨a,Φ,ha0,ha1,hat,hFix,hMap,_hRoom,hExpand,hExpandStrip⟩ :=
    cdxSolUltra_regular_dock_fullStrip_expansion F hcd hbij hinj hδ hδ' ht
  have had : a*(7/8) < d 0 := hat.trans_le (min_le_left _ _)
  have has : a*(7/8) < s 0 := hat.trans_le (min_le_right _ _)
  have hs : 0 < s 0 := (hds 0).2.2.1
  let ν := a/(8*s 0)
  have hν : 0 < ν := div_pos ha0 (by positivity)
  have hν1 : ν ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*s 0)).mpr
    linarith
  let T := C'.thinOnDisjointBalls c rad ha hc hpw' hν hν1
  have hTsub : range T.disc.framing ⊆ range C.disc.framing :=
    (C'.thinOnDisjointBalls_range_subset c rad ha hc hpw' hν hν1).trans hCsub
  have hΦsub : Φ '' range T.disc.framing ⊆ range C.disc.framing ∪ B := by
    rintro _ ⟨m,hm,rfl⟩
    by_cases h : m ∈ B
    · exact Or.inr (hMap h)
    · rw [hFix _ h]
      exact Or.inl (hTsub hm)
  have hK : Disjoint (Φ '' range T.disc.framing) K :=
    (C.disc.disjoint_K.union_left (hAvoid.mono_right subset_union_left)).mono_left hΦsub
  have hBdry : ∀ x : attachingRegion, Φ (b.map x) = b.map x := fun x =>
    hFix _ (fun hm => disjoint_left.mp hAvoid hm (Or.inr ⟨x,rfl⟩))
  let D := T.mapDiffeoRel Φ hK hBdry
  have hD_eq (z : Euc4) : D.disc.extMap z = Φ (T.disc.extMap z) := rfl
  have hRadius : a*(6/7) < ρ/2 := by linarith [(hds 0).2.1]
  refine ⟨D,a,σ 0,ha0,hRadius,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hΦsub ⟨T.disc.framing x,⟨x,rfl⟩,rfl⟩
  · intro x hx hBx
    rw [← D.disc.extMap_eq,hD_eq,T.disc.extMap_eq,
      C'.thinOnDisjointBalls_eq_outside c rad ha hc hpw' hν hν1 x (fun _ => hx),
      hOutside x (fun _ => hx), hFix _ hBx]
  · intro u v hu
    have hAU : ‖a • u‖ ≤ a*(6/7) := by
      rw [norm_smul,Real.norm_of_nonneg ha0.le]
      exact mul_le_mul_of_nonneg_left hu ha0.le
    have hloc : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (c₀.1+a • u,v.1))).1-c 0‖ ≤ rad 0/2 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change ‖c₀.1+a • u-c₀.1‖ ≤ ρ/2
      rw [add_sub_cancel_left]
      exact hAU.trans hRadius.le
    have hthin := C'.thinOnDisjointBalls_ext_inside c rad ha hc hpw' hν hν1 (i₀ := 0) _ hloc
    change T.disc.extMap _ = _ at hthin
    have hscaled : scaleV4D ν (euc2ProdToEuc4 (c₀.1+a • u,v.1)) =
        euc2ProdToEuc4 (c₀.1+a • u,ν • v.1) := by
      simp [scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hscaled] at hthin
    have hNV : ‖ν • v.1‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg hν.le]
      calc
        ν * ‖v.1‖ ≤ 1 * ‖v.1‖ := mul_le_mul_of_nonneg_right hν1 (norm_nonneg _)
        _ = ‖v.1‖ := one_mul _
        _ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hUsmall : ‖a • u‖ ≤ d 0 := hAU.trans (by linarith)
    have hEq := hPatch 0 (a • u) (ν • v.1) hUsmall hNV
    have hsc : s 0 * ν = a*(1/8) := by
      dsimp [ν]
      field_simp [hs.ne']
    have hvec : cdxAstraV3B_coordinateFlip 0 (σ 0)
        (euc2ProdToEuc4 (a • u,s 0 • (ν • v.1))) =
        a • euc2ProdToEuc4 (flipBase (σ 0) u,(1/8 : ℝ) • v.1) := by
      rw [smul_smul,hsc,mul_smul]
      have he : euc2ProdToEuc4 (a • u,a • ((1/8 : ℝ) • v.1)) =
          a • euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1) := by
        ext i
        fin_cases i <;> rfl
      rw [he,map_smul,flipBase_coord]
    change C'.disc.extMap (euc2ProdToEuc4 (c₀.1+a • u,ν • v.1)) = _ at hEq
    rw [hD_eq,hthin,hEq,hvec]
    have huF : ‖flipBase (σ 0) u‖ ≤ 6/7 := by rwa [flipBase_norm]
    exact hExpandStrip (flipBase (σ 0) u) huF v

#print axioms cdxSolUltra_cap_fullStrip_of_center_hit

end Poincare4DModern.Core
