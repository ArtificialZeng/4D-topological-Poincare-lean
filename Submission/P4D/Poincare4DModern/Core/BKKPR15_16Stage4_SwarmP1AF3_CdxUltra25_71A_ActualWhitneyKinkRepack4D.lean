import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69A_WhitneyBandCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69B_WhitneyKinkLocalization4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69C_WhitneyKinkStage3Repack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70C_NativeCapKink4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Construct an actual Whitney replacement with a genuine core double
point, on a selected regular Whitney disc of the original prepared data.
This modifies no transverse surfaces, collars, or prepared cap data. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P)
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

theorem cdxUltra25_exists_actual_whitney_kink_replacement
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) (k : Qv.Q.S.κ) :
    ∃ R : CdxUltra25WhitneyReplacement Qv,
      ∃ u v : ClosedD2, u ≠ v ∧ (R.W k).core u = (R.W k).core v := by
  classical
  let a := (Qv.Q.bandStart k + 1/2)/2
  have ha : Qv.Q.bandStart k < a := by dsimp [a]; linarith [Qv.Q.bandStart_lt_half k]
  have ha' : a < 1/2 := by dsimp [a]; linarith [Qv.Q.bandStart_lt_half k]
  obtain ⟨D,hDmap,hDcore,hDsub,hDband⟩ := cdxUltra25_whitney_band_cap Qv k ha ha'
  obtain ⟨u₀,t,b,d,U,ht,hab,huL,huR,hb,h2td,hd,hdL,hdR,huBad,
    _,hball,_,_,_,hRoom⟩ := cdxUltra25_whitney_kink_protected_room Qv hFull k ha ha'
  let W := Qv.Q.S.whitney
  let Z := cdxUltra25_whitneyKinkProtected Qv k b u₀ d
  have hZ : IsClosed Z := cdxUltra25_whitneyKinkProtected_closed Qv hFull k b u₀ d
  have huZ : (W k).core u₀ ∉ Z := by
    intro hz
    apply disjoint_left.mp hRoom ?_ hz
    refine ⟨euc2ProdToEuc4 (u₀.1,0),hball (mem_closedBall_self (by positivity)),?_⟩
    exact (W k).extMap_eq (u₀,⟨0,mem_closedBall_self zero_le_one⟩)
  have huopen : u₀.1 ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith : ‖u₀.1‖ < 1)
  have hDtr (u v : ClosedD2) (hne : u ≠ v) (he : D.disc.core u = D.disc.core v) :
      manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) u.1 v.1 ≠ 0 := by
    have he' : discCoreMap4D D.disc u.1 = discCoreMap4D D.disc v.1 := by
      rwa [discCoreMap4D_eq_core,discCoreMap4D_eq_core]
    apply (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient he').mpr
    rw [funext hDmap]
    exact Qv.crossGeneric_v4.1 k k u v (fun h => hne (congrArg Prod.snd h))
  have hDnt (u v w : ClosedD2) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (he : D.disc.core u = D.disc.core v) : D.disc.core u ≠ D.disc.core w := by
    simp only [hDcore] at he ⊢
    exact Qv.crossGeneric_v4.2 k k k u v w
      (fun h => huv (congrArg Prod.snd h)) (fun h => huw (congrArg Prod.snd h))
      (fun h => hvw (congrArg Prod.snd h)) he
  obtain ⟨ρ,E,hρ,_,hFrame,hCore,hOld,hNew,hSub,_,hTr,hFin,hNt,_,⟨u,v,huv,hHit⟩⟩ :=
    cdxUltra25_exists_cap_insert_balanced_2kink_4d P.orient D hDtr
      ((Qv.Q.S.whitney_finite_dp k).subset (fun p hp =>
        ⟨hp.1,by simpa only [hDcore] using hp.2⟩)) hDnt
      huopen (fun x hx he => huBad ⟨k,x,
        (fun h => hx (congrArg Subtype.val (congrArg Prod.snd h)).symm),by
          simpa only [hDcore] using he.symm⟩) hZ (by simpa only [hDcore] using huZ)
  let z : ClosedD2 := ⟨u₀.1+d • torusBaseE0,mem_closedBall_zero_iff.mpr (by
    have h := norm_add_le u₀.1 (d • torusBaseE0)
    rw [norm_smul,Real.norm_of_nonneg hd.le,norm_torusBaseE0,mul_one] at h
    linarith)⟩
  have hz : ‖z.1-u₀.1‖ = d := by
    change ‖u₀.1+d • torusBaseE0-u₀.1‖ = d
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le,norm_torusBaseE0,mul_one]
  have hρd : ρ < d := by
    by_contra! h
    apply hOld z (hz.le.trans h)
    rw [hDcore]
    exact Or.inr ⟨z,hz.ge,rfl⟩
  have hOutside (x : ClosedD2) (hx : ρ ≤ ‖x.1-u₀.1‖) : E.disc.core x = (W k).core x :=
    (hCore x hx).trans (hDcore x)
  have hOldFree (x : ClosedD2) (hx : ‖x.1-u₀.1‖ ≤ ρ) : (W k).core x ∉ Z := by
    rw [← hDcore x]; exact hOld x hx
  have hNearNorm (x : ClosedD2) (hx : ‖x.1-u₀.1‖ < d) : ‖x.1‖ < b := by
    have h := norm_add_le (x.1-u₀.1) u₀.1
    rw [sub_add_cancel] at h
    linarith
  have hHigh (p : StandardHandle) (hp : b ≤ ‖(p.1:Euc2)‖) :
      E.disc.framing p = (W k).framing p := by
    have h := norm_add_le ((p.1:Euc2)-u₀.1) u₀.1
    rw [sub_add_cancel] at h
    exact (hFrame p (by linarith)).trans (hDband p (hab.trans hp))
  have hGerm (x : ClosedD2) (hx : ρ < ‖x.1-u₀.1‖) (hx1 : ‖x.1‖ < 1) :
      discCoreMap4D (W k) =ᶠ[𝓝 x.1] discCoreMap4D E.disc := by
    let O : Set Euc2 := {z | ρ < ‖z-u₀.1‖} ∩ OpenD2
    have hO : IsOpen O := (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter isOpen_ball
    filter_upwards [hO.mem_nhds (show x.1 ∈ O from ⟨hx,mem_ball_zero_iff.mpr hx1⟩)] with y hy
    let w : ClosedD2 := ⟨y,ball_subset_closedBall hy.2⟩
    change discCoreMap4D (W k) w.1 = discCoreMap4D E.disc w.1
    rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core]
    exact (hOutside w hy.1.le).symm
  have hCrossK {l : Qv.Q.S.κ} (hl : l ≠ k) (x y : ClosedD2)
      (he : E.disc.core x = (W l).core y) :
      ρ < ‖x.1-u₀.1‖ ∧ (W k).core x = (W l).core y := by
    have hZy : (W l).core y ∈ Z := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (mem_iUnion.mpr ⟨⟨l,hl⟩,y,rfl⟩)))))
    have hx : ρ < ‖x.1-u₀.1‖ := by
      by_contra! hh
      by_cases hlt : ‖x.1-u₀.1‖ < ρ
      · apply hNew x hlt
        rwa [he]
      · apply hOldFree x hh
        rw [← hOutside x (le_of_not_gt hlt),he]
        exact hZy
    exact ⟨hx,(hOutside x hx.le).symm.trans he⟩
  have hSelfCentral (x y : ClosedD2) (hne : x ≠ y) (he : E.disc.core x = E.disc.core y) :
      ‖x.1‖ < 1/2 := by
    by_cases hx : ‖x.1-u₀.1‖ < ρ
    · exact (hNearNorm x (hx.trans hρd)).trans hb
    have hxOut := hOutside x (le_of_not_gt hx)
    by_cases hy : ‖y.1-u₀.1‖ < ρ
    · have hdxy : ‖x.1-u₀.1‖ < d := by
        by_contra! hh
        apply hNew y hy
        rw [← he,hxOut]
        exact Or.inr ⟨x,hh,rfl⟩
      exact (hNearNorm x hdxy).trans hb
    · exact Qv.badCentral k x ⟨k,y,fun h => hne (congrArg Prod.snd h),
        hxOut.symm.trans (he.trans (hOutside y (le_of_not_gt hy)))⟩
  let W' (l : Qv.Q.S.κ) : CInfFramedDisc (Qv.Q.S.b_W l) :=
    if h : l = k then h.symm ▸ E.disc else W l
  have hWk : W' k = E.disc := by simp [W']
  have hWne (l : Qv.Q.S.κ) (hl : l ≠ k) : W' l = W l := by simp [W',hl]
  have hCross (i j : Qv.Q.S.κ) (x y : ClosedD2) (hij : i ≠ j)
      (he : (W' i).core x = (W' j).core y) :
      (W' i).core x = (W i).core x ∧ (W' j).core y = (W j).core y := by
    by_cases hi : i = k
    · subst i
      rw [hWk,hWne j hij.symm] at he ⊢
      exact ⟨hOutside x (hCrossK hij.symm x y he).1.le,rfl⟩
    by_cases hj : j = k
    · subst j
      rw [hWne i hi,hWk] at he ⊢
      exact ⟨rfl,hOutside y (hCrossK hi y x he.symm).1.le⟩
    rw [hWne i hi,hWne j hj]
    exact ⟨rfl,rfl⟩
  have hCentral (i j : Qv.Q.S.κ) (x y : ClosedD2) (hne : (i,x) ≠ (j,y))
      (he : (W' i).core x = (W' j).core y) : ‖x.1‖ < 1/2 := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i = k
      · subst i
        rw [hWk] at he
        exact hSelfCentral x y (fun h => hne (by rw [h])) he
      · rw [hWne i hi] at he
        exact Qv.badCentral i x ⟨i,y,hne,he⟩
    · obtain ⟨h₁,h₂⟩ := hCross i j x y hij he
      exact Qv.badCentral i x ⟨j,y,hne,h₁.symm.trans (he.trans h₂)⟩
  have hCrossGerm (i j : Qv.Q.S.κ) (x y : ClosedD2) (hne : i ≠ j)
      (he : (W' i).core x = (W' j).core y) :
      discCoreMap4D (W i) =ᶠ[𝓝 x.1] discCoreMap4D (W' i) := by
    by_cases hi : i = k
    · subst i
      have hnx : ‖x.1‖ < 1 := (hCentral k j x y (fun h => hne (congrArg Prod.fst h)) he).trans (by norm_num)
      rw [hWk,hWne j hne.symm] at he
      rw [hWk]
      exact hGerm x (hCrossK hne.symm x y he).1 hnx
    rw [hWne i hi]
  have hqCarrier (l : Qv.Q.S.κ) : Qv.Q.q l ∈ (Qv.Q.transverseSurface l).carrier := by
    have hm : Qv.Q.q l ∈ (Qv.Q.transverseSurface l).body.coreSurface ∩ Set.range (W l).core := by
      rw [Qv.Q.body_hit l]; exact mem_singleton _
    exact Or.inl (Or.inl ((Qv.Q.transverseSurface l).body.coreSurface_subset hm.1))
  let R : CdxUltra25WhitneyReplacement Qv := {
    W := W'
    sub := fun i => by
      by_cases hi : i = k
      · subst i; rw [hWk]; exact hSub.trans hDsub
      · rw [hWne i hi]
    bij := fun i p => by
      by_cases hi : i = k
      · subst i; rw [hWk]; exact E.bij_fderiv p
      · rw [hWne i hi]; exact Qv.Q.S.whitney_bij_fderiv i p
    dp_open := fun i x y hne he => by
      have h : (i,x) ≠ (i,y) := fun h => hne (congrArg Prod.snd h)
      exact ⟨mem_ball_zero_iff.mpr ((hCentral i i x y h he).trans (by norm_num)),
        mem_ball_zero_iff.mpr ((hCentral i i y x h.symm he.symm).trans (by norm_num))⟩
    dp_fin := fun i => by
      by_cases hi : i = k
      · subst i; rw [hWk]; exact hFin
      · rw [hWne i hi]; exact Qv.Q.S.whitney_finite_dp i
    tr := fun i j x y hne => by
      by_cases hij : i = j
      · subst j
        by_cases hi : i = k
        · subst i
          rw [hWk]
          intro h
          have he : E.disc.core x = E.disc.core y := by
            rwa [discCoreMap4D_eq_core,discCoreMap4D_eq_core] at h
          exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient h).mp
            (hTr x y (fun h => hne (by rw [h])) he)) h
        · rw [hWne i hi]
          exact Qv.crossGeneric_v4.1 i i x y hne
      · intro h
        have he : (W' i).core x = (W' j).core y := by
          rwa [discCoreMap4D_eq_core,discCoreMap4D_eq_core] at h
        exact (isManifoldTransverseAt_congr_eventuallyEq (hCrossGerm i j x y hij he)
          (hCrossGerm j i y x (Ne.symm hij) he.symm) (Qv.crossGeneric_v4.1 i j x y hne)) h
    nt := fun i j l x y z hxy hxz hyz h1 h2 => by
      by_cases hij : i = j
      · subst j
        by_cases hil : i = l
        · subst l
          by_cases hi : i = k
          · subst i
            rw [hWk] at h1 h2
            exact hNt x y z (fun h => hxy (by rw [h])) (fun h => hxz (by rw [h]))
              (fun h => hyz (by rw [h])) h1 h2
          · rw [hWne i hi] at h1 h2
            exact Qv.crossGeneric_v4.2 i i i x y z hxy hxz hyz h1 h2
        · obtain ⟨heX,heZ⟩ := hCross i l x z hil h2
          obtain ⟨heY,_⟩ := hCross i l y z hil (h1.symm.trans h2)
          exact Qv.crossGeneric_v4.2 i i l x y z hxy hxz hyz
            (heX.symm.trans (h1.trans heY)) (heX.symm.trans (h2.trans heZ))
      · obtain ⟨heX,heY⟩ := hCross i j x y hij h1
        have heZ : (W' l).core z = (W l).core z := by
          by_cases hil : i = l
          · subst l
            exact (hCross j i y z (Ne.symm hij) (h1.symm.trans h2)).2
          · exact (hCross i l x z hil h2).2
        exact Qv.crossGeneric_v4.2 i j l x y z hxy hxz hyz
          (heX.symm.trans (h1.trans heY)) (heX.symm.trans (h2.trans heZ))
    badCentral := hCentral
    band := fun i => if i = k then b else Qv.Q.bandStart i
    band_ge := fun i => by
      by_cases hi : i = k
      · subst i; simpa using ha.le.trans hab
      · simp [hi]
    band_lt := fun i => by
      by_cases hi : i = k
      · subst i; simpa using hb
      · simpa [hi] using Qv.Q.bandStart_lt_half i
    band_eq := fun i p hp => by
      by_cases hi : i = k
      · subst i; rw [hWk]; exact hHigh p (by simpa using hp)
      · rw [hWne i hi]
    inner_germ := fun i x hx => by
      by_cases hi : i = k
      · subst i
        rw [hWk]
        have hdist := norm_add_le (u₀.1-x.1) x.1
        rw [sub_add_cancel,norm_sub_rev] at hdist
        exact hGerm x (by linarith) (hx.trans ((Qv.Q.bandStart_lt_half k).trans (by norm_num)))
      · rw [hWne i hi]
    changed_clear := fun i x h => by
      have hi : i = k := by
        by_contra hn; exact h (by rw [hWne i hn])
      subst i
      rw [hWk] at h ⊢
      have hx : ‖x.1-u₀.1‖ < ρ := lt_of_not_ge (fun hh => h (hOutside x hh))
      have hZx := hNew x hx
      refine ⟨fun l hm => hZx (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hm⟩))))),
        fun l hm => hZx (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hm⟩)))),
        fun l hm => hZx (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hm⟩)))))),
        fun l he => hZx (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,he ▸ hqCarrier l⟩))))),
        fun p hp he => hZx (Or.inl (Or.inr ⟨p,by simpa using hp,he.symm⟩))⟩ }
  exact ⟨R,u,v,huv,by change (W' k).core u = (W' k).core v; rwa [hWk]⟩

#print axioms cdxUltra25_exists_actual_whitney_kink_replacement
end Poincare4DModern.Core
