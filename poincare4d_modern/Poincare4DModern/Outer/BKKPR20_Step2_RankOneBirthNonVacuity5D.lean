import Poincare4DModern.Outer.BKKPR20_Step1_W2NonVacuityHeight5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2ObligationV2_5D
import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingManifoldBirth5D
import Poincare4DModern.Outer.BKKPR20_Step1_PerRegionBarrier5D
import Batteries.Tactic.OpenPrivate
import Poincare4DModern.Outer.BKKPR20_Step1_W2NonVacuitySource5D

/-! The rank-one form of the concrete Step 1B birth. The geometric birth and
height normalization are those in the compiled Step 1B proof; the additional
index-count proof records that its entire critical set consists of precisely
one point of each of indices 2 and 3. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

open private restrict_morse_chart_of_eventuallyEq_add_zf from
  Poincare4DModern.Outer.BKKPR20_Step1_W2IncidenceReordering5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- An increasing smooth scalar change multiplies the real derivative by
its positive one-dimensional derivative, on the actual smooth manifold. -/
private theorem w2_mfderivReal_height_comp
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M]
    [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : M)
    (v : TangentSpace (𝓘(ℝ,Euc5)) w) :
    mfderivReal 5 (φ ∘ g) w v = deriv φ (g w) * mfderivReal 5 g w v := by
  have hcomp : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (φ∘g) := hφ.contMDiff.comp hg
  rw [mfderivReal_eq_localRep ((hcomp w).mdifferentiableAt (by simp)),
    mfderivReal_eq_localRep ((hg w).mdifferentiableAt (by simp))]
  have hloc : localRep 5 (φ∘g) w = φ ∘ localRep 5 g w := rfl
  rw [hloc]
  let e := chartAt Euc5 w
  have hlocD : DifferentiableAt ℝ (localRep 5 g w) (extChartAt (𝓘(ℝ,Euc5)) w w) :=
    ((contDiffOn_comp_chart_symm le_rfl (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc5)) (n := ∞) w) hg).contDiffAt
      (e.open_target.mem_nhds (e.map_source (mem_chart_source Euc5 w)))).differentiableAt (by simp)
  have he : localRep 5 g w (extChartAt (𝓘(ℝ,Euc5)) w w) = g w := by
    change g (e.symm (e w)) = g w
    rw [e.left_inv (mem_chart_source Euc5 w)]
  rw [fderiv_comp _ (hφ.differentiable (by simp) _) hlocD,ContinuousLinearMap.comp_apply,he,
    ((hφ.differentiable (by simp) (g w)).hasDerivAt.hasFDerivAt).fderiv]
  simp [mul_comm]

/-- All slab indices of a given Morse index are subsingleton when only one
critical point of that index is possible. The grade is forced by that point. -/
theorem step2_subsingleton_slabSigma_of_unique_critical
    (S : BoundedSpreadPure23Data5D hU D eU δ)
    (k : Fin 6) (p : CappedInterior U)
    (hUnique : ∀ w : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → S.critIdx w = k → w = p) :
    Subsingleton (Σ n : ℕ, Fin (S.slabCount k n)) := by
  classical
  have hle (n : ℕ) : S.slabCount k n ≤ 1 := by
    have hSub : (S.slabCritSet_finite k n).toFinset ⊆ {p} := by
      intro w hw
      have hw' := (S.slabCritSet_finite k n).mem_toFinset.mp hw
      exact Finset.mem_singleton.mpr (hUnique w hw'.1 hw'.2.1)
    unfold BoundedSpreadPure23Data5D.slabCount
    simpa only [Finset.card_singleton] using Finset.card_le_card hSub
  have hGrade (n : ℕ) (i : Fin (S.slabCount k n)) : n = ⌊max 0 (S.r_sm p.1)⌋₊ := by
    have hPos : 0 < S.slabCount k n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hNonempty : (S.slabCritSet_finite k n).toFinset.Nonempty :=
      Finset.card_pos.mp hPos
    obtain ⟨w,hw⟩ := hNonempty
    have hw' := (S.slabCritSet_finite k n).mem_toFinset.mp hw
    have he : w = p := hUnique w hw'.1 hw'.2.1
    subst w
    exact hw'.2.2.symm
  refine ⟨?_⟩
  rintro ⟨n,i⟩ ⟨m,j⟩
  have hnm : n = m := (hGrade n i).trans (hGrade m j).symm
  subst m
  have hi := hle n
  have hij : i = j := Fin.ext (by have h₁ := i.isLt; have h₂ := j.isLt; omega)
  subst j
  rfl

/-- If the actual vertical regular cylinder admits no critical points,
a single local 2/3 birth gives an actual nonempty package. No cancellation,
trading, same-level hypothesis or existence of a package is assumed. -/
theorem w2_exists_rankOne_23_package_of_regular_source_step2
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (hreg : ∀ w : CappedInterior U, ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w)
    (hvert : ∀ w : CappedInterior U, tangentSpaceCastModel (𝓘(ℝ,Euc5)) w (S.X_self.toFun w) =
      EuclideanSpace.single (4:Fin 5) (1:ℝ))
    (p₀ : CappedInterior U) (hp₀ : S.F_self p₀.1 = 5/2) :
    ∃ S23 : BoundedSpreadPure23Data5D hU D eU δ,
      Nonempty (BoundedSpreadCobordismPackage5D S23) ∧
      Nonempty (Σ n : ℕ, Fin (S23.slabCount 2 n)) ∧
      Nonempty (Σ n : ℕ, Fin (S23.slabCount 3 n)) ∧
      Subsingleton (Σ n : ℕ, Fin (S23.slabCount 2 n)) ∧
      Subsingleton (Σ n : ℕ, Fin (S23.slabCount 3 n)) := by
  classical
  let M := CappedInterior U
  let F : M → ℝ := S.F_self ∘ Subtype.val
  let W : Set M := {w | 2 < F w ∧ F w < 3}
  have hW : IsOpen W := (isOpen_lt continuous_const S.F_self_smooth_int.continuous).inter
    (isOpen_lt S.F_self_smooth_int.continuous continuous_const)
  have hpW : p₀ ∈ W := by change (2:ℝ) < S.F_self p₀.1 ∧ S.F_self p₀.1 < 3;rw [hp₀];norm_num
  obtain ⟨e,R,ρ,d,rbot,K,g,Y,hR,hρ,hd,hrbot,hrbotρ,hbox,he,hcb,heW,hKeq,hK,hKW,hg,hgout,hYout,
    hmodelF,hmodelY,hcritBall,hvalues,hChart2,hChart3,hMorse,hnn,hpos,_⟩ :=
      exists_local_23_birth_in_regular_open_5d S.F_self_smooth_int S.X_self_nn S.X_self_pos
        ((S.X_self_pos p₀).mpr (hreg p₀)) hW hpW (η_h := 1/4) (by norm_num)
  let p₂ := e.symm (localBirth23_p2 d)
  let p₃ := e.symm (localBirth23_p3 d)
  have hp₂ball : localBirth23_p2 d ∈ Metric.ball (0:Euc5) (R/2) := by
    rw [Metric.mem_ball,dist_zero_right]
    have hsq : ‖localBirth23_p2 d‖^2 = (3*d/4)^2 := by rw [norm_sq_euc5];simp [localBirth23_p2]
    nlinarith [norm_nonneg (localBirth23_p2 d)]
  have hp₃ball : localBirth23_p3 d ∈ Metric.ball (0:Euc5) (R/2) := by
    rw [Metric.mem_ball,dist_zero_right]
    have hsq : ‖localBirth23_p3 d‖^2 = (3*d/4)^2 := by rw [norm_sq_euc5];simp [localBirth23_p3]
    nlinarith [norm_nonneg (localBirth23_p3 d)]
  have hp₂c : IsCriticalPt 5 g p₂ := (hcritBall _ (Metric.ball_subset_ball (by linarith : R/2 ≤ R) hp₂ball)).mpr (Or.inl rfl)
  have hp₃c : IsCriticalPt 5 g p₃ := (hcritBall _ (Metric.ball_subset_ball (by linarith : R/2 ≤ R) hp₃ball)).mpr (Or.inr rfl)
  have hvals : (9/4:ℝ) < g p₂ ∧ g p₂ < g p₃ ∧ g p₃ < 11/4 := by
    change F p₀ - 1/4 < g p₂ ∧ g p₂ < g p₃ ∧ g p₃ < F p₀+1/4 at hvalues
    change F p₀ = 5/2 at hp₀
    rw [hp₀] at hvalues
    norm_num at hvalues ⊢
    exact hvalues
  have hpneq : p₂ ≠ p₃ := fun hh => (hvals.2.1.ne (congrArg g hh))
  have hcrit (w : M) : IsCriticalPt 5 g w ↔ w=p₂ ∨ w=p₃ := by
    constructor
    · intro hw
      by_cases hwK : w ∈ K
      · rw [hKeq] at hwK
        obtain ⟨y,hy,rfl⟩ := hwK
        have hy' := Metric.closedBall_subset_ball (by linarith : 3*R/4 < R) hy
        exact ((hcritBall y hy').mp hw).imp (congrArg e.symm) (congrArg e.symm)
      · have hev : g =ᶠ[𝓝 w] F := Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hwK) (fun z hz => hgout z hz)
        exact False.elim (hreg w ((isCriticalPt_congr_of_eventuallyEq hev).mp hw))
    · rintro (rfl|rfl)
      · exact hp₂c
      · exact hp₃c
  have hgbounds (w : M) : -(1/2:ℝ)<g w ∧ g w<11/2 := by
    by_cases hwK : w ∈ K
    · constructor
      · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨w,hwK⟩ hg.continuous.continuousOn
        have hzlo : -(1/2:ℝ)<g z := by
          by_contra! hzbad
          have hm : ∀ x : M, g z ≤ g x := fun x => by
            by_cases hx : x ∈ K
            · exact hmin hx
            · rw [hgout x hx];exact hzbad.trans (S.F_self_int_bounds x).1.le
          have hloc : IsLocalMin (localRep 5 g z) (extChartAt (𝓘(ℝ,Euc5)) z z) :=
            Filter.Eventually.of_forall (fun y => by
              change g ((chartAt Euc5 z).symm (chartAt Euc5 z z)) ≤ g ((chartAt Euc5 z).symm y)
              rw [(chartAt Euc5 z).left_inv (mem_chart_source Euc5 z)]
              exact hm _)
          have hc : IsCriticalPt 5 g z := (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
          rcases (hcrit z).mp hc with rfl|rfl <;> linarith [hvals.1,hvals.2.1,hvals.2.2]
        exact hzlo.trans_le (hmin hwK)
      · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨w,hwK⟩ hg.continuous.continuousOn
        have hzhi : g z<11/2 := by
          by_contra! hzbad
          have hm : ∀ x : M, g x ≤ g z := fun x => by
            by_cases hx : x ∈ K
            · exact hmax hx
            · rw [hgout x hx];exact (S.F_self_int_bounds x).2.le.trans hzbad
          have hloc : IsLocalMax (localRep 5 g z) (extChartAt (𝓘(ℝ,Euc5)) z z) :=
            Filter.Eventually.of_forall (fun y => by
              change g ((chartAt Euc5 z).symm y) ≤ g ((chartAt Euc5 z).symm (chartAt Euc5 z z))
              rw [(chartAt Euc5 z).left_inv (mem_chart_source Euc5 z)]
              exact hm _)
          have hc : IsCriticalPt 5 g z := (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
          rcases (hcrit z).mp hc with rfl|rfl <;> linarith [hvals.1,hvals.2.1,hvals.2.2]
        exact (hmax hwK).trans_lt hzhi
    · rw [hgout w hwK];exact S.F_self_int_bounds w
  obtain ⟨φ,hφ,hφd,hφout,hφ₂,hφ₃,hφg₂,hφg₃⟩ := w2_exists_pair_height_normalization _ _ hvals.1 hvals.2.1 hvals.2.2
  let G := φ ∘ g
  have hG : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ G := hφ.contMDiff.comp hg
  have hstrict := strictMono_of_deriv_pos hφd
  have hG₂ : G p₂=2 := hφ₂
  have hG₃ : G p₃=3 := hφ₃
  have hGev₂ : G =ᶠ[𝓝 p₂] fun x => g x+(2-g p₂) :=
    hg.continuous.continuousAt.eventually hφg₂
  have hGev₃ : G =ᶠ[𝓝 p₃] fun x => g x+(3-g p₃) :=
    hg.continuous.continuousAt.eventually hφg₃
  have hD (w : M) (v : TangentSpace (𝓘(ℝ,Euc5)) w) :
      mfderivReal 5 G w v = deriv φ (g w)*mfderivReal 5 g w v :=
    w2_mfderivReal_height_comp hg hφ w v
  have hGcrit (w : M) : IsCriticalPt 5 G w ↔ IsCriticalPt 5 g w := by
    rw [←mfderivReal_eq_zero_iff 5,←mfderivReal_eq_zero_iff 5]
    constructor
    · intro h
      ext v
      have hh := congrArg (fun L : TangentSpace (𝓘(ℝ,Euc5)) w →L[ℝ] ℝ => L v) h
      simp only [zero_apply] at hh ⊢
      rw [hD] at hh
      exact (mul_eq_zero.mp hh).resolve_left (hφd _).ne'
    · intro h
      ext v
      have hh := congrArg (fun L : TangentSpace (𝓘(ℝ,Euc5)) w →L[ℝ] ℝ => L v) h
      simp only [zero_apply] at hh ⊢
      rw [hD,hh,mul_zero]
  have hGcrit₂ (w : M) : IsCriticalPt 5 G w ↔ w=p₂ ∨ w=p₃ := (hGcrit w).trans (hcrit w)
  have hGmorse : IsMorse 5 G := by
    have hM := hMorse S.F_self_isMorse
    intro w _ hw
    have hbase : IsCriticalPt 5 g w := (hGcrit w).mp hw
    have hev : ∃ c : ℝ, G =ᶠ[𝓝 w] fun x => g x+c := by
      rcases (hGcrit₂ w).mp hw with rfl|rfl
      · exact ⟨_,hGev₂⟩
      · exact ⟨_,hGev₃⟩
    obtain ⟨c,hc⟩ := hev
    rw [isNondegenerateCrit_congr_of_eventuallyEq hc]
    have hnd := hM w (Set.mem_univ _) hbase
    have hadd : localRep 5 (fun x : M => g x+c) w = fun y => localRep 5 g w y+c := rfl
    have hfd : fderiv ℝ (localRep 5 (fun x : M => g x+c) w) = fderiv ℝ (localRep 5 g w) := by
      ext y v;rw [hadd,fderiv_add_const]
    refine ⟨?_,?_⟩
    · have hsm := (hg w).mdifferentiableAt (by simp)
      have hsm' : MDifferentiableAt (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) (fun x : M => g x+c) w :=
        hsm.add (mdifferentiableAt_const (c := c))
      rw [isCriticalPt_iff_localRep hsm',hfd,←isCriticalPt_iff_localRep hsm]
      exact hbase
    · rw [hfd];exact hnd.2
  let idx : M → Fin 6 := fun w => if w=p₂ then 2 else 3
  have hidx₂ : idx p₂ = 2 := if_pos rfl
  have hidx₃ : idx p₃ = 3 := if_neg hpneq.symm
  have hGchart : ∀ p, IsCriticalPt 5 G p → ∃ ψ : OpenPartialHomeomorph M Euc5,
      p ∈ ψ.source ∧ ψ p=0 ∧ ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ ψ ψ.source ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.target,G (ψ.symm y)=G p+morseQuad (idx p).1 5 y := by
    intro p hp
    rcases (hGcrit₂ p).mp hp with rfl|rfl
    · obtain ⟨ψ,hs,hz,hsm,hsms,hq⟩ := hChart2
      rw [hidx₂]
      exact restrict_morse_chart_of_eventuallyEq_add_zf hs hz hsm hsms hq hGev₂
    · obtain ⟨ψ,hs,hz,hsm,hsms,hq⟩ := hChart3
      rw [hidx₃]
      exact restrict_morse_chart_of_eventuallyEq_add_zf hs hz hsm hsms hq hGev₃
  have hidx (p : M) (hp : IsCriticalPt 5 G p) (k : ℕ) (hk : k≤5) (ψ : OpenPartialHomeomorph M Euc5)
      (hps : p∈ψ.source) (hz : ψ p=0)
      (hsm : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 ψ ψ.source)
      (hsms : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 ψ.symm ψ.target)
      (hq : ∀ y∈ψ.target,G (ψ.symm y)=G p+morseQuad k 5 y) : k=(idx p).1 := by
    let H : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then G ⟨z,hz⟩ else 0
    have hH : (H ∘ Subtype.val : M → ℝ) = G := by funext z; simp [H,z.2]
    have hHs : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (H ∘ Subtype.val : M → ℝ) := hH.symm ▸ hG
    have hHm : IsMorse 5 (H ∘ Subtype.val : M → ℝ) := hH.symm ▸ hGmorse
    have hHp : IsCriticalPt 5 (H ∘ Subtype.val : M → ℝ) p := hH.symm ▸ hp
    have hHv (z : M) : H z.1 = G z := congrFun hH z
    obtain ⟨j,_,huniq,_⟩ := morse_critical_point_chart_and_index hHs hHm p hHp
    obtain ⟨ψ',hs',hz',hsm',hsms',hq'⟩ := hGchart p hp
    have h1 := huniq k hk ψ hps hz hsm hsms (fun y hy => by rw [hHv,hHv];exact hq y hy)
    have h2 := huniq (idx p).1 (by omega) ψ' hs' hz' (hsm'.of_le (by simp)) (hsms'.of_le (by simp))
      (fun y hy => by rw [hHv,hHv];exact hq' y hy)
    omega
  have hsame (p : M) (hp : IsCriticalPt 5 G p) : G p = ((idx p).1:ℝ) := by
    rcases (hGcrit₂ p).mp hp with rfl|rfl
    · rw [hidx₂];exact hG₂
    · rw [hidx₃];exact hG₃
  have hPure (p : M) (hp : IsCriticalPt 5 G p) : (idx p).1=2 ∨ (idx p).1=3 := by
    rcases (hGcrit₂ p).mp hp with rfl|rfl
    · rw [hidx₂];exact Or.inl rfl
    · rw [hidx₃];exact Or.inr rfl
  have hLie (p : M) : Y.lieDeriv G p = deriv φ (g p)*Y.lieDeriv g p := hD p (Y.toFun p)
  have hYnn (p : M) : 0 ≤ Y.lieDeriv G p := by rw [hLie];exact mul_nonneg (hφd _).le (hnn p)
  have hYpos (p : M) : 0 < Y.lieDeriv G p ↔ ¬ IsCriticalPt 5 G p := by
    rw [hLie,mul_pos_iff_of_pos_left (hφd _),hpos,hGcrit]
  -- Reparametrize the original regular source first. Since it has no
  -- critical points, the scalar change's self-index condition is empty.
  obtain ⟨S',C',hWc,hr,hX,hi,hSpread,hF,hScrit⟩ :=
    exists_boundedSpread_height_reparam_5d S C (a:=1) (b:=4) (by norm_num) (by norm_num)
      φ hφ hφd hφout (fun w hw => (hreg w hw).elim)
  have hGout (w : M) (hw : w∉K) : G w=S'.F_self w.1 := by
    rw [hF]
    change φ (g w)=φ (F w)
    rw [hgout w hw]
  have hGbnd (w : M) : -(1/2:ℝ)<G w ∧ G w<11/2 := by
    have hlo := hstrict (hgbounds w).1
    have hhi := hstrict (hgbounds w).2
    rw [hφout (-(1/2:ℝ)) (Or.inl (by norm_num))] at hlo
    rw [hφout (11/2:ℝ) (Or.inr (by norm_num))] at hhi
    exact ⟨hlo,hhi⟩
  obtain ⟨dR,hdR⟩ := hK.exists_bound_of_continuousOn
    (S.r_sm_continuous.comp continuous_subtype_val).continuousOn
  let diam := 2*max 0 dR
  let Rnew := 2*S'.R_spread+diam
  have hRnew : 0<Rnew := by dsimp [Rnew,diam];linarith [S'.R_spread_pos,le_max_left (0:ℝ) dR]
  let Ks : Unit → Set M := fun _ => K
  have hspreadNew (a b : ℝ) (hab : a≤b) (γ : ℝ → M) (hγ : IsPosCollinearCurve Y γ a b) :
      |S'.r_sm (γ b).1-S'.r_sm (γ a).1| ≤ Rnew := by
    have hdiam (x : M) (hx : x∈K) (y : M) (hy : y∈K) :
        |S'.r_sm y.1-S'.r_sm x.1| ≤ diam := by
      rw [hr]
      have hx' : |S.r_sm x.1|≤max 0 dR := (Real.norm_eq_abs _ ▸ hdR x hx).trans (le_max_right _ _)
      have hy' : |S.r_sm y.1|≤max 0 dR := (Real.norm_eq_abs _ ▸ hdR y hy).trans (le_max_right _ _)
      rw [abs_le] at hx' hy' ⊢
      constructor <;> dsimp [diam] <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    have hf := uniform_global_spread_of_disjoint_F_separated_edits
      (K:=Ks) (X:=S'.X_self) (Y:=Y) (r:=fun x : M => S'.r_sm x.1) (Fintype.equivFin Unit) S'.R_spread_pos.le
      (show 0≤diam by dsimp [diam]; positivity) (fun _ => hK.isClosed)
      (fun _ => hdiam) (fun x hx => by rw [hX];exact hYout x (hx ()))
      S'.X_self_spread (fun _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _) hab hγ
    simpa [Rnew,Ks,one_add_one_eq_two] using hf
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S' C' Ks
    (fun _ => hK) (locallyFinite_of_finite _) G Y idx Rnew hRnew hG
    (fun w hw => hGout w (hw ())) hGbnd hGmorse
    (fun B => ((Set.finite_singleton p₃).insert p₂).subset (fun _ hw => by simpa using (hGcrit₂ _).mp hw.1))
    hidx (fun w hw => by rw [hsame w hw];exact ⟨by linarith,by linarith⟩) hYnn hYpos hspreadNew
  let T := built.1.1
  obtain ⟨hEq,hW',hr',hFT,hXT,hIdxT,hR'⟩ := built.2
  have hpureT : W2Pure23 T := by
    intro w hw
    rw [hIdxT]
    apply hPure w
    rwa [hFT] at hw
  have hsameT : W2SameLevel T := by
    intro w hw
    have hh : T.F_self w.1 = G w := congrFun hFT w
    rw [hIdxT,hh]
    apply hsame
    rwa [hFT] at hw
  have hFoutT (z : CappedCylinder U) (hz : ∀ i, z ∉ (Subtype.val : M → CappedCylinder U) '' Ks i) :
      T.F_self z = S'.F_self z := by
    by_cases hzi : z∈CappedInterior U
    · have hh : T.F_self z = G (⟨z,hzi⟩:M) := congrFun hFT ⟨z,hzi⟩
      rw [hh]
      exact hGout _ (fun hh => hz () ⟨⟨z,hzi⟩,hh,rfl⟩)
    · rw [cappedInterior_eq_compl_ends] at hzi
      have h : z∈Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        change ¬ ¬ _ at hzi;exact not_not.mp hzi
      rcases h with ⟨x,rfl⟩|⟨u,rfl⟩
      · rw [T.F_self_bot,S'.F_self_bot]
      · rw [T.F_self_top,S'.F_self_top]
  let CT := boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C' T Ks
    (fun _ => hK) (locallyFinite_of_finite _) hr' hFoutT
  have hVertT : W2CollarVertical5D CT := by
    intro w hw
    have hwK : w∉K := fun hk => by
      have h : w.1 ∈ ⋃ i, (Subtype.val : M → CappedCylinder U) '' Ks i := Set.mem_iUnion.mpr ⟨(),w,hk,rfl⟩
      rcases hw with hw|hw <;> exact hw.2 h
    rw [hXT,hYout w hwK]
    exact hvert w
  let S23 := T.toPure23 hpureT hsameT
  let C23 : BoundedSpreadAssembly.BoundedSpreadVerticalCollar5D S23 :=
    ⟨CT.toPure23 hpureT hsameT,hVertT⟩
  refine ⟨S23,BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d S23 C23,?_,?_,?_,?_⟩
  · let n := ⌊max 0 (S23.r_sm p₂.1)⌋₊
    have hp : p₂∈S23.slabCritSet 2 n := ⟨by change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p₂;rw [hFT];exact (hGcrit p₂).mpr hp₂c,
      by change T.critIdx p₂=2;rw [hIdxT,hidx₂],rfl⟩
    have hpos : 0<S23.slabCount 2 n := Finset.card_pos.mpr ⟨p₂,(S23.slabCritSet_finite 2 n).mem_toFinset.mpr hp⟩
    exact ⟨⟨n,⟨0,hpos⟩⟩⟩
  · let n := ⌊max 0 (S23.r_sm p₃.1)⌋₊
    have hp : p₃∈S23.slabCritSet 3 n := ⟨by change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p₃;rw [hFT];exact (hGcrit p₃).mpr hp₃c,
      by change T.critIdx p₃=3;rw [hIdxT,hidx₃],rfl⟩
    have hpos : 0<S23.slabCount 3 n := Finset.card_pos.mpr ⟨p₃,(S23.slabCritSet_finite 3 n).mem_toFinset.mpr hp⟩
    exact ⟨⟨n,⟨0,hpos⟩⟩⟩

  · apply step2_subsingleton_slabSigma_of_unique_critical S23 2 p₂
    intro w hw hidx
    have hGw : IsCriticalPt 5 G w := by
      change IsCriticalPt 5 (T.F_self ∘ Subtype.val) w at hw
      rwa [hFT] at hw
    rcases (hGcrit₂ w).mp hGw with he | he
    · exact he
    · subst w
      change T.critIdx p₃ = 2 at hidx
      rw [hIdxT,hidx₃] at hidx
      norm_num at hidx
  · apply step2_subsingleton_slabSigma_of_unique_critical S23 3 p₃
    intro w hw hidx
    have hGw : IsCriticalPt 5 G w := by
      change IsCriticalPt 5 (T.F_self ∘ Subtype.val) w at hw
      rwa [hFT] at hw
    rcases (hGcrit₂ w).mp hGw with he | he
    · subst w
      change T.critIdx p₂ = 3 at hidx
      rw [hIdxT,hidx₂] at hidx
      norm_num at hidx
    · exact he

/-- Concrete product-cylinder package with exactly one 2-handle and one
3-handle, as needed to witness the nonempty rank-one Step 2 case. -/
theorem bkkpr20_step1B_rankOne_package_step2_nonvacuous :
    ∃ S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
        (Homeomorph.Set.univ Euc4) w2ModelRadius,
      Nonempty (BoundedSpreadCobordismPackage5D S) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 2 n)) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 3 n)) ∧
      Subsingleton (Σ n : ℕ, Fin (S.slabCount 2 n)) ∧
      Subsingleton (Σ n : ℕ, Fin (S.slabCount 3 n)) := by
  obtain ⟨S,C,hreg,hvert,hF,hr,hV0,hV1⟩ := w2_exists_regular_vertical_model_source
  let p₀ : CappedInterior (Set.univ : Set Euc4) :=
    ⟨⟨(0,⟨1/2,by norm_num,by norm_num⟩),Or.inr trivial⟩,
      by constructor <;> norm_num⟩
  have hp₀ : S.F_self p₀.1 = 5/2 := by
    rw [hF]
    norm_num [cappedHeight,p₀]
  exact w2_exists_rankOne_23_package_of_regular_source_step2 S C hreg hvert p₀ hp₀

#print axioms step2_subsingleton_slabSigma_of_unique_critical
#print axioms w2_exists_rankOne_23_package_of_regular_source_step2
#print axioms bkkpr20_step1B_rankOne_package_step2_nonvacuous
end Poincare4DModern.Outer
