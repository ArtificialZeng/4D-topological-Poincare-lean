import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyInsertionRoom4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_02A2_WGG4D
import Batteries.Tactic.OpenPrivate

/-! A regular domain-localized finger move inside the original Whitney
framing. Two prescribed nearby core parameters are identified. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private swarmV5_disc_core_mem_interior_framing from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_02A2_WGG4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

/-- The support of this slide has compact positive-width clearance from a
prescribed closed trace, including when the original joining path crosses it. -/
private theorem astraPushInRoom {U T : Set M} (ho : IsOpen U)
    (hc : IsClosed T) (htrace : IsSmooth2DTrace T)
    {p q : M} (hne : p ≠ q) (hp : p ∉ T) (hq : q ∉ T)
    (α : Path p q) (hα : ∀ i, α i ∈ U) :
    ∃ (S : Set M) (Φ : SmoothDiffeo4D M), IsClosed S ∧ S ⊆ U \ T ∧
      (∀ m ∉ S, Φ m = m ∧ Φ.toHomeomorph.symm m = m) ∧ Φ p = q := by
  obtain ⟨γ,hcd,h0,h1,hgood,_,_⟩ :=
    exists_smooth_embedded_arc_avoiding_2d_trace_4d ho hc htrace hne hp hq α hα
  let β : Path p q := {
    toFun := fun i => γ i.1
    continuous_toFun := hcd.continuousOn.comp_continuous continuous_subtype_val
      (fun i => ⟨by linarith [i.2.1], by linarith [i.2.2]⟩)
    source' := h0
    target' := h1 }
  obtain ⟨d,hd,hsub⟩ := (isCompact_range β.continuous).exists_cthickening_subset_open (ho.sdiff hc)
    (by rintro _ ⟨i,rfl⟩; exact hgood _ ⟨by linarith [i.2.1],by linarith [i.2.2]⟩)
  obtain ⟨Φ,V,_,hV,hfix,hmove⟩ := exists_guidingArcPushDiffeo (Z := ∅) (K := ∅)
    (Metric.isOpen_thickening (δ := d) (E := range β)) isClosed_empty isSmooth2DTrace_empty
    (disjoint_empty _) hne (notMem_empty _) (notMem_empty _) β
    (fun i => Metric.self_subset_thickening hd _ ⟨i,rfl⟩)
  refine ⟨Metric.cthickening d (range β),Φ,Metric.isClosed_cthickening,hsub,?_,hmove⟩
  intro m hm
  have h := hfix m (fun hv => hm (Metric.thickening_subset_cthickening _ _ (hV hv).1))
  exact ⟨h,(congrArg Φ.toHomeomorph.symm h.symm).trans (Φ.toHomeomorph.symm_apply_apply m)⟩

/-- A positive-radius area in any regular framed Whitney disk admits a
framed replacement inside its original image with a genuine two-preimage
Whitney-core collision. All changes to the core clear the chosen guard.
The conclusion does not impose transversality on the altered sheet. -/
theorem cdxAstra25_insert_regular_whitney_hit
    (W : CInfFramedDisc b) (hb : SwarmW04EDiscBij W)
    (u : ClosedD2) (hu : ‖(u : Euc2)‖ < 1) {δ : ℝ} (hδ : 0 < δ)
    {Z : Set M} (hZ : IsClosed Z) (hzu : W.core u ∉ Z) :
    ∃ W' : CInfFramedDisc b, SwarmW04EDiscBij W' ∧
      range W'.framing ⊆ range W.framing ∧
      (∀ p : StandardHandle, δ ≤ ‖p.1.1 - u.1‖ → W'.framing p = W.framing p) ∧
      (∀ v : ClosedD2, W'.core v = W.core v ∨ (W'.core v ∉ Z ∧ W.core v ∉ Z)) ∧
      ∃ v : ClosedD2, v ≠ u ∧ ‖v.1 - u.1‖ < δ ∧
        W.core u ≠ W.core v ∧ W'.core u = W.core v ∧ W'.core v = W.core v := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let U := interior (range W.framing) \ Z
  have hU : IsOpen U := isOpen_interior.sdiff hZ
  have huU : W.core u ∈ U := ⟨swarmV5_disc_core_mem_interior_framing W hb hu,hzu⟩
  let F := discCoreMap4D W
  have hF : Continuous F := W.contMDiff_extMap.continuous.comp
    (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  let embed : Euc2 → Euc4 := fun v => euc2ProdToEuc4 (v,0)
  have hinj : ∃ V ∈ 𝓝 u.1, InjOn F V := by
    obtain ⟨V,hV,hI⟩ := locally_inj_of_bijective_fderiv W.contMDiff_extMap.contMDiffAt
      (hb (u,⟨0,mem_closedBall_self zero_le_one⟩))
    have he : Continuous embed := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)
    refine ⟨embed ⁻¹' V,he.continuousAt.preimage_mem_nhds hV,?_⟩
    intro x hx y hy h
    have hh : embed x = embed y := hI hx hy h
    simpa [embed] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hh
  obtain ⟨V,hV,hI⟩ := hinj
  have hroom : (V ∩ F ⁻¹' U) ∩ OpenD2 ∈ 𝓝 u.1 := inter_mem (inter_mem hV
    ((hU.preimage hF).mem_nhds (by change discCoreMap4D W u.1 ∈ U; rwa [discCoreMap4D_eq_core])))
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
  obtain ⟨s,hs,hsRoom⟩ := Metric.mem_nhds_iff.mp hroom
  let a := min s δ / 8
  have ha : 0 < a := div_pos (lt_min hs hδ) (by norm_num)
  have has : 4*a < s := by dsimp [a]; linarith [min_le_left s δ, lt_min hs hδ]
  have had : 4*a < δ := by dsimp [a]; linarith [min_le_right s δ, lt_min hs hδ]
  have hloc (v : Euc2) (hv : ‖v-u.1‖ ≤ 3*a) : v ∈ (V ∩ F ⁻¹' U) ∩ OpenD2 :=
    hsRoom (mem_ball.mpr (by rw [dist_eq_norm]; linarith))
  let w := u.1 + (2*a) • torusBaseE0
  have hw : ‖w-u.1‖ = 2*a := by
    dsimp [w]; rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith),norm_torusBaseE0,mul_one]
  let v : ClosedD2 := ⟨w,ball_subset_closedBall (hloc w (by linarith)).2⟩
  have huv : u ≠ v := by
    intro h
    have he : u.1 = w := congrArg Subtype.val h
    rw [← he,sub_self,norm_zero] at hw; linarith
  have heqV (z : ClosedD2) : F z.1 = W.core z := discCoreMap4D_eq_core W z
  have hne : W.core u ≠ W.core v := by
    intro h
    apply huv
    exact Subtype.ext (hI (hloc _ (by simp; linarith)).1.1 (hloc w (by linarith)).1.1
      ((heqV u).trans (h.trans (heqV v).symm)))
  let A : Set ClosedD2 := {z | a/2 ≤ ‖z.1-u.1‖ ∧ ‖z.1-u.1‖ ≤ a}
  have hAc : IsCompact A := ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
    (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact
  have hAN (z : ClosedD2) (hz : ‖z.1-u.1‖ ≤ 3*a) (hn : z ∉ A) : W.core z ∉ W.core '' A := by
    rintro ⟨y,hy,h⟩
    apply hn
    have he : y = z := Subtype.ext (hI (hloc _ (hy.2.trans (by linarith))).1.1
      (hloc _ hz).1.1 ((heqV y).trans (h.trans (heqV z).symm)))
    rwa [← he]
  let lin (t : unitInterval) := u.1 + (t.1*(2*a)) • torusBaseE0
  let α : Path (W.core u) (W.core v) := {
    toFun := fun t => F (lin t)
    continuous_toFun := hF.comp (continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const))
    source' := by simp [lin,heqV]
    target' := by simpa [lin,v,w] using heqV v }
  have hα (i : unitInterval) : α i ∈ U := by
    apply (hloc (lin i) ?_).1.2
    rw [show lin i-u.1 = (i.1*(2*a)) • torusBaseE0 by simp [lin], norm_smul,
      Real.norm_of_nonneg (mul_nonneg i.2.1 (by linarith)),norm_torusBaseE0,mul_one]
    nlinarith [i.2.2]
  obtain ⟨S,Φ,hSc,hS,hfix,hmove⟩ := astraPushInRoom hU (hAc.image W.core.continuous).isClosed
    (isSmooth2DTrace_mono (image_subset_range _ _) W.isSmooth2DTrace_core) hne
    (hAN u (by simp; linarith) (fun h => by
      have hn : a/2 ≤ ‖u.1-u.1‖ := h.1
      rw [sub_self,norm_zero] at hn
      linarith))
    (hAN v (by change ‖w-u.1‖ ≤ _; linarith) (by
      intro h; have h' : ‖w-u.1‖ ≤ a := h.2; linarith)) α hα
  obtain ⟨q,hq,hq1,hAnn⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 W hAc hSc
    (fun y hy hs => (hS hs).2 ⟨y,hy,rfl⟩)
  let c : Fin 1 → Euc2 := fun _ => u.1
  let rad : Fin 1 → ℝ := fun _ => a
  have hpw (t : ℝ) : Pairwise fun i j : Fin 1 => Disjoint (ball (c i) t) (ball (c j) t) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have hbO : ball u.1 (2*a) ⊆ OpenD2 := fun z hz => (hloc z (by
    have hh := mem_ball.mp hz; rw [dist_eq_norm] at hh; linarith)).2
  obtain ⟨Wt,lam,_,_,_,hLam,hExt,hCore,hWtFram,hWtOut,hBij⟩ :=
    swarmW13_thin_disc_in_balls W hb c (fun _ => 2*a) (fun _ => q/2)
      (fun _ => by positivity) (fun _ => hbO) (hpw _) (fun _ => by positivity) (fun _ => by linarith)
  have hAnnOut (j : Fin 1) (z n : Euc2) (hz₁ : rad j / 2 < ‖z-c j‖)
      (hz₂ : ‖z-c j‖ < rad j) (hn : ‖n‖ < 3/2) :
      Wt.extMap (euc2ProdToEuc4 (z,n)) ∉ S := by
    change a/2 < ‖z-u.1‖ at hz₁
    change ‖z-u.1‖ < a at hz₂
    have hn' : ‖(q/2) • n‖ ≤ q := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]; nlinarith
    let g : StandardHandle := (⟨z,ball_subset_closedBall (hloc _ (by linarith)).2⟩,
      ⟨(q/2) • n,mem_closedBall_zero_iff.mpr (hn'.trans hq1)⟩)
    rw [hExt, show euc4FstCLM (euc2ProdToEuc4 (z,n)) = z by ext i; fin_cases i <;> rfl,
      show euc4SndCLM (euc2ProdToEuc4 (z,n)) = n by ext i; fin_cases i <;> rfl,
      hLam j z (by change ‖z-u.1‖ ≤ (2*a)/2; linarith)]
    change W.extMap (handleToEuc4 g) ∉ S
    rw [W.extMap_eq]
    exact fun hs => disjoint_left.mp hAnn ⟨g,⟨⟨hz₁.le,hz₂.le⟩,hn'⟩,rfl⟩ hs
  obtain ⟨W',_,hFo,hi,ho',hFr,hb'⟩ := swarmW13_piecewise_diffeo_disc Wt hBij c rad
    (fun _ => ha) (fun _ => (ball_subset_ball (by linarith : a ≤ 2*a)).trans hbO) (hpw a)
    (fun _ => S) (fun _ => Φ) (fun _ => hSc)
    (fun _ => W.disjoint_K.mono_left (fun _ h => interior_subset (hS h).1.1))
    (fun _ => hfix) hAnnOut
  have hkeep (s : ClosedD2) (hs : a ≤ ‖s.1-u.1‖) : W'.core s = W.core s := by
    rw [ho' s (fun _ => hs), hCore]
  have hnew (s : ClosedD2) (hs : ‖s.1-u.1‖ < a) : W'.core s = Φ (W.core s) := by
    rw [hi 0 s hs,hCore]
  refine ⟨W',hb',hFr.trans (union_subset hWtFram (iUnion_subset fun _ _ h => interior_subset (hS h).1.1)),
    fun p hp => (hFo p (fun _ => by dsimp [rad,c]; linarith)).trans (hWtOut p (fun _ => by dsimp [c]; linarith)),?_,
    v,Ne.symm huv,by change ‖w-u.1‖ < δ; linarith,hne,?_,hkeep v (by change a ≤ ‖w-u.1‖; linarith)⟩
  · intro s
    by_cases hs : a ≤ ‖s.1-u.1‖
    · exact Or.inl (hkeep s hs)
    · rw [hnew s (lt_of_not_ge hs)]
      by_cases hm : W.core s ∈ S
      · right
        refine ⟨?_,(hS hm).1.2⟩
        intro hz
        have hnS : Φ (W.core s) ∉ S := fun h => (hS h).1.2 hz
        exact hnS (Φ.injective (hfix _ hnS).1.symm ▸ hm)
      · exact Or.inl (hfix _ hm).1
  · rw [hnew u (by simp [ha]),hmove]

/-- A genuine changed Whitney framing on the Euclidean input has a pair
of coincident core values at two different parameters below the band.
The original values at those same parameters were distinct. -/
theorem cdxAstra25_euclidean_framed_whitney_hit :
    let η := stage4TwoRoundEta_v4 (constControlRadius 1 one_pos)
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFull η P Qv hLift ∧ ∃ (k : Qv.Q.S.κ)
        (W' : CInfFramedDisc (Qv.Q.S.b_W k)) (u v : ClosedD2) (d R : ℝ),
        0 < d ∧ 0 < R ∧ SwarmW04EDiscBij W' ∧
        range W'.framing ⊆ range (Qv.Q.S.whitney k).framing ∧
        HasControlDiameter (shellControlAt a4ShellRadius) (stage4PieceRadius_A3 η) (range W'.framing) ∧
        (∀ p : StandardHandle, d ≤ ‖p.1.1-u.1‖ →
          W'.framing p = (Qv.Q.S.whitney k).framing p) ∧
        (∀ p : StandardHandle, Qv.Q.bandStart k ≤ ‖p.1.1‖ →
          W'.framing p = (Qv.Q.S.whitney k).framing p) ∧
        Disjoint (closedBall ((Qv.Q.S.whitney k).core u) R)
          (cdxAstra25_whitneyInsertObs Qv k u (Qv.Q.bandStart k) d) ∧
        (∀ t : ClosedD2, W'.core t ≠ (Qv.Q.S.whitney k).core t →
          W'.core t ∈ ball ((Qv.Q.S.whitney k).core u) R ∧
          (Qv.Q.S.whitney k).core t ∈ ball ((Qv.Q.S.whitney k).core u) R) ∧
        ‖u.1‖ < Qv.Q.bandStart k ∧ ‖v.1‖ < Qv.Q.bandStart k ∧ u ≠ v ∧
        (Qv.Q.S.whitney k).core u ≠ (Qv.Q.S.whitney k).core v ∧
        W'.core u = (Qv.Q.S.whitney k).core v ∧ W'.core v = (Qv.Q.S.whitney k).core v := by
  intro η P
  obtain ⟨Qv,hLift,hFull,k,u,d,R,hd,hR,_,hhi,_,hobs⟩ :=
    cdxAstra25_euclidean_rebanded_whitney_room
  let W := Qv.Q.S.whitney k
  obtain ⟨W',hb,hs,hfix,hchange,v,hvu,hv,hold,h1,h2⟩ :=
    cdxAstra25_insert_regular_whitney_hit W (Qv.Q.S.whitney_bij_fderiv k) u
      (by linarith [Qv.Q.bandStart_lt_half k]) hd (isOpen_ball (x := W.core u) (ε := R)).isClosed_compl
      (fun h => h (mem_ball_self hR))
  refine ⟨Qv,hLift,hFull,k,W',u,v,d,R,hd,hR,hb,hs,(Qv.Q.S.whitney_small k).mono hs,hfix,?_,hobs,?_,by linarith,?_,hvu.symm,hold,h1,h2⟩
  · intro p hp
    exact hfix p (by linarith [norm_sub_norm_le p.1.1 u.1])
  · intro t h
    simpa only [mem_compl_iff,not_not] using (hchange t).resolve_left h
  · linarith [norm_sub_norm_le v.1 u.1]

#print axioms cdxAstra25_euclidean_framed_whitney_hit
#print axioms cdxAstra25_insert_regular_whitney_hit
end Poincare4DModern.Core
