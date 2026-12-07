import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeStatement5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorEnds5D

/-! Necessary chamber connectivity for a strict pure-middle-index field.
The bottom component partition cannot be merged in a backward-trapping
radial chamber by critical points of indices 2 and 3. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Every clopen partition of the bottom of a backward-trapping compact
chamber extends to the entire chamber if there are no index-one criticals.
In particular no two separate bottom components can be joined in it. -/
theorem w2_wallTrapped_bottom_color_extends_of_no1
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hno1 : ∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
      x.1 ∈ slabWindow S n R → (S.critIdx x).1 ≠ 1)
    (Q : Set {x : P // cappedBottom U x ∈ slabWindow S n R}) (hQ : IsClopen Q) :
    ∃ E : Set (slabWindow S n R), IsClopen E ∧
      ∀ (x : P) (hx : cappedBottom U x ∈ slabWindow S n R),
        (⟨cappedBottom U x,hx⟩ : slabWindow S n R) ∈ E ↔
        (⟨x,hx⟩ : {x : P // cappedBottom U x ∈ slabWindow S n R}) ∈ Q := by
  let K := slabWindow S n R
  have hK : IsCompact K :=
    (S.sublevel_compact (n+R)).of_isClosed_subset (isClosed_slabWindow S n R) (fun _ h => h.2)
  let Bad := K ∩ C.V₀ᶜ
  have hBad : IsCompact Bad := hK.inter_right C.hV₀_open.isClosed_compl
  have hnotbot (w : CappedCylinder U) (hw : w ∈ Bad) : -(1/2:ℝ) < S.F_self w := by
    have ht : (0:ℝ) < (w.1.2:ℝ) := by
      by_contra h
      have hz : (w.1.2:ℝ) = 0 := le_antisymm (le_of_not_gt h) w.1.2.2.1
      have he : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl (Subtype.ext hz))
      exact hw.2 (he ▸ C.hM₀_V₀ ⟨_,rfl⟩)
    by_cases htop : (w.1.2:ℝ) < 1
    · exact (S.F_self_int_bounds ⟨w,ht,htop⟩).1
    · have hz : w.1.2 = 1 := Subtype.ext (le_antisymm w.1.2.2.2 (le_of_not_gt htop))
      have hu : w.1.1 ∈ U := by
        rcases w.2 with hlt | hu
        · rw [hz] at hlt; norm_num at hlt
        · exact hu
      have he : w = cappedTop U ⟨w.1.1,hu⟩ := Subtype.ext (Prod.ext rfl hz)
      rw [he,S.F_self_top]; norm_num
  obtain ⟨a,ha,ha_lt,ha_col⟩ : ∃ a : ℝ, -(1/2:ℝ) < a ∧ a < -1/4 ∧
      w2SlabSublevel S n R a ⊆ C.V₀ := by
    by_cases hne : Bad.Nonempty
    · obtain ⟨w,hw,hmin⟩ := hBad.exists_isMinOn hne S.F_self_continuous.continuousOn
      obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (hnotbot w hw) (show -(1/2:ℝ) < -1/4 by norm_num))
      refine ⟨a,ha,ha'.trans_le (min_le_right _ _),fun z hz => ?_⟩
      by_contra hn
      have hh := hmin (show z ∈ Bad from ⟨hz.1,hn⟩)
      exact (not_lt_of_ge (hh.trans hz.2)) (ha'.trans_le (min_le_left _ _))
    · refine ⟨-3/8,by norm_num,by norm_num,fun z hz => ?_⟩
      by_contra hn
      exact hne ⟨z,hz.1,hn⟩
  let B := w2SlabSublevel S n R a
  let pr : B → {x : P // cappedBottom U x ∈ K} := fun w =>
    ⟨w.1.1.1,by
      have hr := C.hr_bot_indep w.1 (ha_col w.2)
      change (n ≤ R ∨ S.slabCut (n-R-1) ≤ S.r_sm (cappedBottom U w.1.1.1)) ∧
        S.r_sm (cappedBottom U w.1.1.1) ≤ S.slabCut (n+R)
      rw [← hr]
      exact w.2.1⟩
  have hpr : Continuous pr :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let QB : Set B := pr ⁻¹' Q
  have hQB : IsClopen QB := hQ.preimage hpr
  obtain ⟨b,hb,hbtop,_,π,hπ,_,hbotfix⟩ := exists_w2_top_clamp_for_slab S C n R p hp
  have ha_reg (x : CappedInterior U) (hx : IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
      (_ : x.1 ∈ K) : S.F_self x.1 ≠ a := by
    have hh := (S.self_indexed x hx).1
    have hn : (0:ℝ) ≤ (S.critIdx x).1 := by positivity
    linarith
  have hb_reg (x : CappedInterior U) (hx : IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
      (_ : x.1 ∈ K) : S.F_self x.1 ≠ b := by
    have hh := (S.self_indexed x hx).2
    have hn : (S.critIdx x).1 ≤ 5 := by omega
    have hn' : ((S.critIdx x).1:ℝ) ≤ 5 := by exact_mod_cast hn
    linarith
  rcases w2_sweep_slab_colors_or_merging_core S heven ha (show a ≤ b by linarith) hbtop
    ha_reg hb_reg QB hQB with ⟨E,hE,hExt⟩ | hmerge
  · refine ⟨π ⁻¹' E,hE.preimage hπ,fun x hx => ?_⟩
    have hxa : cappedBottom U x ∈ B := ⟨hx,by rw [S.F_self_bot]; exact ha.le⟩
    have hxb : cappedBottom U x ∈ w2SlabSublevel S n R b := ⟨hx,by rw [S.F_self_bot]; linarith⟩
    change π ⟨cappedBottom U x,hx⟩ ∈ E ↔ _
    rw [show π ⟨cappedBottom U x,hx⟩ = ⟨cappedBottom U x,hxb⟩ from Subtype.ext (hbotfix x hx)]
    exact (hExt _ hxa hxb).trans (show (⟨cappedBottom U x,hxa⟩ : B) ∈ QB ↔ _ from Iff.rfl)
  · obtain ⟨v,ε,q,e,_,_,_,hc,hi,_,he,_,hcore,_⟩ := hmerge
    have hqK : q.1 ∈ K := by
      rw [← he]
      exact (hcore ⟨0,Metric.mem_closedBall_self zero_le_one⟩).1
    exact (hno1 q hc hqK hi).elim

/-- Consequently a fixed strict radial chamber that joins two different
bottom colors rules out pure 2/3 with the very same radius and cuts. -/
theorem w2_no_pure23_same_walls_of_merging_bottom_colors
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n+R))
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (Q : Set {x : P // cappedBottom U x ∈ slabWindow S n R}) (hQ : IsClopen Q)
    (x y : {x : P // cappedBottom U x ∈ slabWindow S n R}) (hx : x ∈ Q) (hy : y ∉ Q)
    (hjoin : (⟨cappedBottom U y.1,y.2⟩ : slabWindow S n R) ∈
      connectedComponent (⟨cappedBottom U x.1,x.2⟩ : slabWindow S n R)) :
    ¬ ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ W2Pure23 T.toBoundedSpread := by
  rintro ⟨T,C,hr,hcut,hPure⟩
  have hK : slabWindow T n R = slabWindow S n R := by simp [slabWindow,hr,hcut]
  have hno1 (z : CappedInterior U) (hz : IsCriticalPt 5 (T.F_self ∘ Subtype.val) z)
      (_ : z.1 ∈ slabWindow T n R) : (T.critIdx z).1 ≠ 1 := by
    have hh := hPure z hz
    change (T.critIdx z).1 = 2 ∨ (T.critIdx z).1 = 3 at hh
    omega
  have hPT : p.1 ∈ slabWindow T n R := hK.symm ▸ hp
  let Q' : Set {x : P // cappedBottom U x ∈ slabWindow T n R} :=
    (fun z : {x : P // cappedBottom U x ∈ slabWindow T n R} =>
      (⟨z.1,hK ▸ z.2⟩ : {x : P // cappedBottom U x ∈ slabWindow S n R})) ⁻¹' Q
  have hQ' : IsClopen Q' := hQ.preimage (continuous_subtype_val.subtype_mk _)
  obtain ⟨E,hE,hEagree⟩ := w2_wallTrapped_bottom_color_extends_of_no1 T C heven p hPT hno1 Q' hQ'
  let f : slabWindow S n R → slabWindow T n R := fun z => ⟨z.1,hK.symm ▸ z.2⟩
  let E' : Set (slabWindow S n R) := f ⁻¹' E
  have hE' : IsClopen E' := hE.preimage (continuous_subtype_val.subtype_mk _)
  have hx' : (⟨cappedBottom U x.1,x.2⟩ : slabWindow S n R) ∈ E' :=
    (hEagree x.1 (hK.symm ▸ x.2)).mpr hx
  have hy' := hE'.connectedComponent_subset hx' hjoin
  exact hy ((hEagree y.1 (hK.symm ▸ y.2)).mp hy')

#print axioms w2_wallTrapped_bottom_color_extends_of_no1
#print axioms w2_no_pure23_same_walls_of_merging_bottom_colors
end Poincare4DModern.Outer
