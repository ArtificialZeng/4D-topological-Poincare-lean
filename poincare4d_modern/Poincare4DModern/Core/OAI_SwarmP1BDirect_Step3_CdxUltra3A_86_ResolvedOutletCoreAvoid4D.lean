import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_85_ResolvedOutletLocalization4D

/-!
# Old and replacement body avoidance for resolved height-one children

The two resolved shifted children at each Stage-3 outlet miss the
entire combined Stage-3–5 old and replacement Stage-6 obstacle, not
just each local Stage-4/5 body. This compact middle lemma separates the
dependent outlet-index reasoning from the outer-grope reconstruction.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section CoreAvoid

attribute [local irreducible] SmoothModelGrope4D.subGrope SmoothModelGrope4D.subGropeRot
  SmoothModelGrope4D.shrinkOuterCollar

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}


set_option maxHeartbeats 1800000 in
theorem cdxUltra3A_resolved_outlets_avoid_core
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    (hZSraw_disj_Uminus : Disjoint Z_Sraw_core U_minus)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv)
    (x : Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let Z_core := Z_Sraw_core ∪ T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d ∪
      T6.Φ '' (dec.r₂ i₁).surface.image ∪
      ⋃ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support
    Disjoint (O.out x).chNeg_h1.carrier Z_core ∧
    Disjoint (O.out x).chPos_h1.carrier Z_core := by
  intro i₂d Z_core
  let r₃d := dec.r₃ i₁ i₂d
  let α_ext := routeB07C1_αExt
  let ρ_ext := routeB07C1_ρExt
  obtain ⟨_, _, hZnew_split, hBody5_split⟩ := p1Graft_body5_props B O
  let θ₀ : ℝ := Real.arcsin (8 * α_ext)
  have h8α_pos : 0 < 8 * α_ext := by have := routeB07C1_αExt_pos; positivity
  have h8α_le1 : 8 * α_ext ≤ 1 := by linarith only [routeB07C1_αExt_le16]
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr h8α_pos
  have hsin_θ₀ : Real.sin θ₀ = 8 * α_ext := Real.sin_arcsin (by linarith only [h8α_pos]) h8α_le1
  have hρext_sinθ : ρ_ext ≤ |Real.sin θ₀| / 4 := by
    rw [hsin_θ₀, abs_of_pos h8α_pos]
    have h1 : ρ_ext ≤ Real.sin α_ext / 16 := min_le_left _ _
    have h2 : Real.sin α_ext ≤ α_ext := Real.sin_le routeB07C1_αExt_pos.le
    linarith only [h1, h2, routeB07C1_αExt_pos]
  have hαneg_eq_θ : |routeB07C1_αNeg x| = θ₀ := by
    cases x with
    | inl _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, abs_neg, abs_of_pos hθ₀_pos]
    | inr _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, neg_neg, abs_of_pos hθ₀_pos]
  have hαpos_eq_θ : |routeB07C1_αPos x| = θ₀ := by
    cases x with
    | inl _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_of_pos hθ₀_pos]
    | inr _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_neg, abs_of_pos hθ₀_pos]
  have hchN_avoid := B.hGA_child_subGrope_avoid x (by rw [hαneg_eq_θ]; exact hθ₀_pos)
    (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos (by
      cases x with
      | inl _ =>
        dsimp [routeB07C1_αNeg]
        rw [mul_neg, Real.arcsin_neg, Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
        exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
      | inr _ =>
        dsimp [routeB07C1_αNeg]
        rw [mul_neg, Real.arcsin_neg, neg_neg, hsin_θ₀, abs_of_pos h8α_pos]
        exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
  have hchP_avoid := B.hGA_child_subGrope_avoid x (by rw [hαpos_eq_θ]; exact hθ₀_pos)
    (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos (by
      cases x with
      | inl _ =>
        dsimp [routeB07C1_αPos]; rw [hsin_θ₀, abs_of_pos h8α_pos]
        exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
      | inr _ =>
        dsimp [routeB07C1_αPos]; rw [Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
        exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
  have hGen : ∀ {b' : FramedDiskBoundary M OG.obstacleWExt} {Z_av : Set M} (H : SmoothModelGrope4D b' 1),
      H.carrier ⊆ B.V_room x →
      H.carrier \ Set.range b'.map ⊆ B.V_room x \
        (Z_av ∪ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪
          ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support)) →
      Disjoint (Set.range b'.map) (T6.Φ '' (r₃d.support ∪ (dec.h₃ i₁ i₂d (B.e_out x)).support)) →
      (∀ q : RouteB07C1MinusIdx dec i₁ i₂, Disjoint H.carrier (O.V_priv_raw q)) →
      Disjoint H.carrier Z_core := by
    intro b' Z_av H hH_V hH_car hb_disj hH_Vraw
    have hH_body5 : Disjoint H.carrier (T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d) := by
      rw [Set.disjoint_left]; rintro y hyH ⟨z, hz, rfl⟩
      rcases hBody5_split x hz with hr3d | h45 | ⟨x', hne', hx'⟩
      · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inl (Or.inl (Or.inl hr3d))))
      · by_cases hyb : T6.Φ z ∈ Set.range b'.map
        · refine Set.disjoint_left.mp hb_disj hyb ?_
          rcases h45 with ⟨z', hz', hEq'⟩
          have hz'_h3 : z' ∈ (dec.h₃ i₁ i₂d (B.e_out x)).support := by
            rcases hz' with h4 | h5
            · exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.stage _) h4
            · rcases mem_iUnion.mp h5 with ⟨i₄, hi₄⟩
              exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.child_subset _ i₄)
                ((dec.eq₅ i₁ i₂d (B.e_out x) i₄ ▸ Tower.stage _) hi₄)
          exact ⟨z', Or.inr hz'_h3, hEq'⟩
        · exact (hH_car ⟨hyH, hyb⟩).2 (Or.inr h45)
      · exact Set.disjoint_left.mp (B.hVroom_pw hne') hx' (hH_V hyH)
    rw [Set.disjoint_left]; intro y hyH hyZ
    rcases hyZ with ((hSraw | hb5) | hr2) | hNew
    · exact Set.disjoint_left.mp hZSraw_disj_Uminus hSraw (B.hVroom_sub x (hH_V hyH)).1
    · exact Set.disjoint_left.mp hH_body5 hyH hb5
    · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inr hr2))
    · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
      rcases hZnew_split q hq with hV | hb5
      · exact Set.disjoint_left.mp (hH_Vraw q) hyH hV
      · exact Set.disjoint_left.mp hH_body5 hyH hb5
  exact ⟨hGen (O.out x).chNeg_h1 (cdxUltra3A_resolved_outlets_sub_room B O x).1 ((O.out x).hNeg_car.trans sdiff_subset)
      (hchN_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier _))
      (fun q => (cdxUltra3A_resolved_outlets_disj_Vraw B O x q).1),
    hGen (O.out x).chPos_h1 (cdxUltra3A_resolved_outlets_sub_room B O x).2 ((O.out x).hPos_car.trans sdiff_subset)
      (hchP_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier _))
      (fun q => (cdxUltra3A_resolved_outlets_disj_Vraw B O x q).2)⟩

end CoreAvoid
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_resolved_outlets_avoid_core
