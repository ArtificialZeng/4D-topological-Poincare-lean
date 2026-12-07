import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16_SelectedLongitudePullback4D

/-! Relative global shell clearance for the selected Case-A route.
The old and modified global shell unions have identical membership at
every fixed-band point in a common injective Voronoi chart, despite
the change of their images away from that band. Foreign torus charts
are excluded by the actual pairwise disjoint Voronoi neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Exact global pointwise transfer, on arbitrary shell source subsets.
The bounds into the same Voronoi neighborhoods are explicit so this
does not assume a false equality of the entire modified and old shells. -/
theorem cdx25p1_global_fixedBand_shell_mem_iff
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    {Idx : Type}
    (t : Idx → SwarmV5.SwarmStage1ParPunctureIdx S1)
    (τ φ s ε_s ε_t0 ε_t1 : Idx → ℝ) (sgn : Idx → Bool)
    (D : Idx → Set Euc4)
    (hOld : ∀ p, Set.MapsTo (s2bShellPinched false (τ p) (φ p) (s p)
      (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) (D p) (V.V_inj (t p)))
    (hWide : ∀ p, Set.MapsTo (cdxUltra25_widePinchedA (τ p) (φ p) (s p)
      (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) (D p) (V.V_inj (t p)))
    (a : SwarmV5.SwarmStage1ParPunctureIdx S1)
    (q : Euc4) (hq : q ∈ V.V_inj a) (hband : |torusThickInvV q 1| ≤ 1 / 4) :
    let F := fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
      (S1.t t.1).torusMap t.2.1
    F a q ∈ (⋃ p, (F (t p) ∘ cdxUltra25_widePinchedA (τ p) (φ p) (s p)
      (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) '' D p) ↔
    F a q ∈ (⋃ p, (F (t p) ∘ s2bShellPinched false (τ p) (φ p) (s p)
      (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) '' D p) := by
  dsimp only
  let F := fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
    (S1.t t.1).torusMap t.2.1
  let L := fun p => s2bShellPinched false (τ p) (φ p) (s p)
    (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)
  let W := fun p => cdxUltra25_widePinchedA (τ p) (φ p) (s p)
    (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)
  change F a q ∈ (⋃ p, (F (t p) ∘ W p) '' D p) ↔
    F a q ∈ (⋃ p, (F (t p) ∘ L p) '' D p)
  have lift (p : Idx) (f : Euc4 → Euc4) (hf : Set.MapsTo f (D p) (V.V_inj (t p)))
      {w : Euc4} (hw : w ∈ D p) (heq : F (t p) (f w) = F a q) :
      t p = a ∧ f w = q := by
    have hta : t p = a := by
      by_contra hn
      have hp := V.hVinj_Utor (t p) ⟨f w, hf hw, rfl⟩
      have ha := V.hVinj_Utor a ⟨q, hq, rfl⟩
      change F a q ∈ V.U_tor a at ha
      rw [← heq] at ha
      exact Set.disjoint_left.mp (V.hUtor_pw hn) hp ha
    have hfw := hf hw
    rw [hta] at hfw
    have heq' := (congrArg (fun k => F k (f w)) hta).symm.trans heq
    exact ⟨hta, V.hVinj_inj a hfw hq heq'⟩
  constructor
  · intro hm
    obtain ⟨p, w, hw, heq⟩ := mem_iUnion.mp hm
    have ⟨hta, hz⟩ := lift p (W p) (hWide p) hw heq
    have hmem : q ∈ W p '' D p := ⟨w,hw,hz⟩
    have ⟨w', hw', hz'⟩ :=
      (cdx25p1_bumped_image_mem_iff_of_fixedBand (τ p) (φ p) (s p)
        (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p) (D p) q hband).2.mp hmem
    apply mem_iUnion.mpr
    refine ⟨p, w', hw', ?_⟩
    change F (t p) (L p w') = F a q
    change L p w' = q at hz'
    rw [hta, hz']
  · intro hm
    obtain ⟨p, w, hw, heq⟩ := mem_iUnion.mp hm
    have ⟨hta, hz⟩ := lift p (L p) (hOld p) hw heq
    have hmem : q ∈ L p '' D p := ⟨w,hw,hz⟩
    have ⟨w', hw', hz'⟩ :=
      (cdx25p1_bumped_image_mem_iff_of_fixedBand (τ p) (φ p) (s p)
        (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p) (D p) q hband).2.mpr hmem
    apply mem_iUnion.mpr
    refine ⟨p, w', hw', ?_⟩
    change F (t p) (W p w') = F a q
    change W p w' = q at hz'
    rw [hta, hz']

/-- The fixed-band transfer also permits unchanged kept-base and neck
obstacles. Any entry range disjoint from the old global envelope and
lying in the admissible fixed-band chart has full clearance from the
new envelope. -/
theorem cdx25p1_global_fixedBand_clear
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    {Idx : Type}
    (t : Idx → SwarmV5.SwarmStage1ParPunctureIdx S1)
    (τ φ s ε_s ε_t0 ε_t1 : Idx → ℝ) (sgn : Idx → Bool)
    (D : Idx → Set Euc4)
    (hOld : ∀ p, Set.MapsTo (s2bShellPinched false (τ p) (φ p) (s p)
      (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) (D p) (V.V_inj (t p)))
    (hWide : ∀ p, Set.MapsTo (cdxUltra25_widePinchedA (τ p) (φ p) (s p)
      (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) (D p) (V.V_inj (t p)))
    (a : SwarmV5.SwarmStage1ParPunctureIdx S1)
    (E : Set Euc4)
    (hE : E ⊆ V.V_inj a)
    (hBand : ∀ q ∈ E, |torusThickInvV q 1| ≤ 1 / 4)
    (Z : Set M)
    (hClear : Disjoint ((S1.t a.1).torusMap a.2.1 '' E)
      (Z ∪ ⋃ p, (((S1.t (t p).1).torusMap (t p).2.1) ∘
        s2bShellPinched false (τ p) (φ p) (s p)
          (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) '' D p)) :
    Disjoint ((S1.t a.1).torusMap a.2.1 '' E)
      (Z ∪ ⋃ p, (((S1.t (t p).1).torusMap (t p).2.1) ∘
        cdxUltra25_widePinchedA (τ p) (φ p) (s p)
          (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) '' D p) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q,hq,rfl⟩ (hZ | hW)
  · exact Set.disjoint_left.mp hClear ⟨q,hq,rfl⟩ (Or.inl hZ)
  · have h := cdx25p1_global_fixedBand_shell_mem_iff V t τ φ s ε_s ε_t0 ε_t1 sgn D
      hOld hWide a q (hE hq) (hBand q hq)
    exact Set.disjoint_left.mp hClear ⟨q,hq,rfl⟩ (Or.inr (h.mp hW))

/-- The coarse global shell parameter bounds (even including the wide
tilt inequality) do not imply the longitude pullback's unit-normal
condition. This is an exact scalar witness; it is not a counterexample
to the actual global selected-body construction. -/
theorem cdx25p1_coarse_params_do_not_imply_longitude_normal_bound :
    ∃ τ φ s ε_s ε_t0 ε_t1 : ℝ, S2BShellParams τ φ s ε_s ε_t0 ε_t1 ∧
      |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 ∧
      ∃ v : Euc 2, ‖v‖ ≤ 1 ∧ 1 < ‖childA_wIn τ s ε_t1 false v‖ := by
  refine ⟨0, 0, 1 / 16, 1 / 64, 1 / 1024, 1 / 1024, ?_, by norm_num,
    torusBaseE0, norm_torusBaseE0.le, ?_⟩
  · constructor <;> norm_num
  · have h1 : 1 < childA_wIn 0 (1 / 16) (1 / 1024) false torusBaseE0 1 := by
      rw [childA_wIn_apply1]
      change 1 < 8 * ((1 / 16 : ℝ) + (1 / 8 * 1 - 1 / 2 * Real.sin (1 / 8 * 1)))
      have hsin : Real.sin (1 / 8) < 1 / 8 := Real.sin_lt (by norm_num)
      simp only [mul_one]
      linarith
    have hcoord : |childA_wIn 0 (1 / 16) (1 / 1024) false torusBaseE0 1| ≤
        ‖childA_wIn 0 (1 / 16) (1 / 1024) false torusBaseE0‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)
    rw [abs_of_pos (zero_lt_one.trans h1)] at hcoord
    exact h1.trans_le hcoord

#print axioms cdx25p1_global_fixedBand_shell_mem_iff
#print axioms cdx25p1_global_fixedBand_clear
#print axioms cdx25p1_coarse_params_do_not_imply_longitude_normal_bound
end Poincare4DModern.Core
