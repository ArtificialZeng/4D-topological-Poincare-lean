import Poincare4DModern.Outer.BKKPR20_Step1_Close6_BatchTrade5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthBoundedAssembly5D
import Batteries.Tactic.OpenPrivate

/-! Iteration without fixed walls. The local move is required to keep a
*common* global spread bound, not merely to produce some finite spread
at each individual stage. This is a sufficient reduction, not a claim
that the required geometric move exists. -/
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

private structure Close6TradeState (S₀ : BoundedSpreadMorseStructure5D hU D eU δ)
    (R : ℝ) where
  S : BoundedSpreadMorseStructure5D hU D eU δ
  C : BoundedSpreadBoundaryCollar5D S
  ctrl : S.Wctrl = S₀.Wctrl
  radius : S.r_sm = S₀.r_sm
  spread : S.R_spread ≤ R
  no05 : W2No05 S
  same : W2SameLevel S

/-- A sufficient local geometric guarantee for the bounded iteration.
Both the radial width and the common trajectory-spread bound are fixed
before the first move. This is an explicit hypothesis, not an assumption
installed in the environment. -/
def Close6UniformLocalMoves5D
    (S₀ : BoundedSpreadMorseStructure5D hU D eU δ) (R d : ℝ) : Prop :=
  ∀ (S : BoundedSpreadMorseStructure5D hU D eU δ)
      (_ : BoundedSpreadBoundaryCollar5D S),
      S.Wctrl = S₀.Wctrl → S.r_sm = S₀.r_sm → S.R_spread ≤ R →
      W2No05 S → W2SameLevel S →
      (∀ x, Close6Bad S x → Close6Bad S₀ x) →
      ∀ p, Close6Bad S p →
      ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ)
        (_ : BoundedSpreadBoundaryCollar5D T) (K : Set (CappedInterior U)),
        IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ d) ∧
        T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.R_spread ≤ R ∧
        W2No05 T ∧ W2SameLevel T ∧
        (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
        (∀ x, Close6Bad T x → Close6Bad S x) ∧ ¬ Close6Bad T p

set_option maxHeartbeats 1500000 in
/-- A uniform spread bound and bounded support widths suffice for an
enumerated locally finite iteration. The geometric input allows births of
middle-index critical points and does not retain the strict walls. -/
theorem close6_bounded_trade_from_uniform_moves
    (S₀ : BoundedSpreadMorseStructure5D hU D eU δ)
    (C₀ : BoundedSpreadBoundaryCollar5D S₀)
    (hNo₀ : W2No05 S₀) (hSame₀ : W2SameLevel S₀)
    (R d : ℝ) (hR : S₀.R_spread ≤ R)
    (hlocal : Close6UniformLocalMoves5D S₀ R d) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ)
      (C : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧
      (W2CollarVertical5D C₀ → W2CollarVertical5D C) := by
  classical
  let I := {p : CappedInterior U // Close6Bad S₀ p}
  have hcount : Set.Countable ({p : CappedInterior U | Close6Bad S₀ p}) :=
    S₀.crit_countable.mono (fun p hp => hp.1)
  letI instCountableBad : Countable I := hcount.to_subtype
  obtain ⟨e,he⟩ := exists_injective_nat I
  let W : ℕ → Set (CappedCylinder U) := fun n =>
    if h : ∃ p : I, e p = n then {z | |S₀.r_sm z-S₀.r_sm h.choose.1.1| ≤ d} else ∅
  have hWlf : LocallyFinite W := by
    intro z
    let V : Set (CappedCylinder U) := {x | S₀.r_sm x < S₀.r_sm z + 1}
    have hV : V ∈ 𝓝 z := (isOpen_lt S₀.r_sm_continuous continuous_const).mem_nhds
      (by change S₀.r_sm z < S₀.r_sm z+1;linarith)
    let A := {p : I | S₀.r_sm p.1.1 ≤ S₀.r_sm z + 1 + d}
    have hAf : A.Finite := by
      refine (((S₀.crit_in_sublevel_finite (S₀.r_sm z+1+d))).preimage
        Subtype.val_injective.injOn).subset ?_
      intro p hp
      exact ⟨p.2.1,hp⟩
    refine ⟨V,hV,(hAf.image e).subset ?_⟩
    intro n hn
    by_cases h : ∃ p : I, e p = n
    · obtain ⟨x,hx,hxV⟩ := hn
      have hx' : |S₀.r_sm x-S₀.r_sm h.choose.1.1| ≤ d := by
        simpa only [W,dite_eq_left h,Set.mem_ofPred_eq] using hx
      have hxV' : S₀.r_sm x < S₀.r_sm z + 1 := hxV
      exact ⟨h.choose,by change S₀.r_sm h.choose.1.1 ≤ S₀.r_sm z+1+d;linarith [(abs_le.mp hx').1],
        h.choose_spec⟩
    · have hm : W n = ∅ := dif_neg h
      change (W n ∩ V).Nonempty at hn
      rw [hm,Set.empty_inter] at hn
      exact (Set.not_nonempty_empty hn).elim
  let J := {A : Close6TradeState S₀ R // ∀ x, Close6Bad A.S x → Close6Bad S₀ x}
  let Z₀ : J := ⟨⟨S₀,C₀,rfl,rfl,hR,hNo₀,hSame₀⟩,fun _ h => h⟩
  have step : ∀ (n : ℕ) (A : J),
      ∃ (B : J) (K : Set (CappedInterior U)),
        IsCompact K ∧ (Subtype.val : CappedInterior U → CappedCylinder U) '' K ⊆ W n ∧
        (∀ x ∉ K, B.1.S.F_self x.1 = A.1.S.F_self x.1 ∧
          B.1.S.X_self.toFun x = A.1.S.X_self.toFun x) ∧
        (∀ x, Close6Bad B.1.S x → Close6Bad A.1.S x) ∧
        (∀ p : I, e p = n → ¬ Close6Bad B.1.S p.1) := by
    intro n A
    by_cases h : ∃ p : I, e p = n
    · let p := h.choose
      by_cases hc : Close6Bad A.1.S p.1
      · obtain ⟨T,C,K,hK,hKs,hW,hr,hspread,hNo,hSame,hout,hdec,hgone⟩ :=
          hlocal A.1.S A.1.C A.1.ctrl A.1.radius A.1.spread A.1.no05 A.1.same A.2 p.1 hc
        let B : J := ⟨⟨T,C,hW.trans A.1.ctrl,hr.trans A.1.radius,hspread,hNo,hSame⟩,
          fun x hx => A.2 x (hdec x hx)⟩
        refine ⟨B,K,hK,?_,hout,hdec,?_⟩
        · rintro _ ⟨x,hx,rfl⟩
          change x.1 ∈ W n
          rw [show W n = {z | |S₀.r_sm z-S₀.r_sm p.1.1| ≤ d} from dif_pos h]
          have hh := hKs x hx
          rw [A.1.radius] at hh
          exact hh
        · intro q hq
          have heq : q = p := he (hq.trans h.choose_spec.symm)
          subst q
          exact hgone
      · refine ⟨A,∅,isCompact_empty,by simp,fun _ _ => ⟨rfl,rfl⟩,fun _ h => h,?_⟩
        intro q hq
        have heq : q = p := he (hq.trans h.choose_spec.symm)
        subst q
        exact hc
    · exact ⟨A,∅,isCompact_empty,by simp,fun _ _ => ⟨rfl,rfl⟩,fun _ hc => hc,
        fun p hp => (h ⟨p,hp⟩).elim⟩
  choose next supp hstep using step
  let Z : ℕ → J := fun n => Nat.rec Z₀ (fun i A => next i A) n
  let K : ℕ → Set (CappedInterior U) := fun n => supp n (Z n)
  let S : ℕ → BoundedSpreadMorseStructure5D hU D eU δ := fun n => (Z n).1.S
  have hZsucc (n : ℕ) : Z (n+1) = next n (Z n) := rfl
  have hspec (n : ℕ) :
      IsCompact (K n) ∧ (Subtype.val : CappedInterior U → CappedCylinder U) '' K n ⊆ W n ∧
      (∀ x ∉ K n, (S (n+1)).F_self x.1 = (S n).F_self x.1 ∧
        (S (n+1)).X_self.toFun x = (S n).X_self.toFun x) ∧
      (∀ x, Close6Bad (S (n+1)) x → Close6Bad (S n) x) ∧
      (∀ p : I, e p = n → ¬ Close6Bad (S (n+1)) p.1) := by
    simpa only [K,S,hZsucc] using hstep n (Z n)
  obtain ⟨T,C,hW,hr,_,hcrit,_,hvert⟩ :=
    close6_exists_bounded_trade_limit S C₀ K
      (fun n => (hspec n).1) (hWlf.subset fun n => (hspec n).2.1)
      (fun n => (Z n).1.ctrl) (fun n => (Z n).1.radius) R (S₀.R_spread_pos.trans_le hR)
      (fun n => (Z n).1.spread)
      (fun n x hx => ((hspec n).2.2.1 x hx).1) (fun n x hx => ((hspec n).2.2.1 x hx).2)
  refine ⟨T,C,hW,hr,?_,?_,hvert⟩
  · intro x hx
    obtain ⟨N,hN⟩ := hcrit x
    have hxN := (hN N le_rfl).1.mp hx
    have hixN := (hN N le_rfl).2.1 hx
    have hNo := (Z N).1.no05 x hxN
    change ((S N).critIdx x).1 ≠ 0 ∧ ((S N).critIdx x).1 ≠ 5 at hNo
    have hMono : ∀ m n : ℕ, m ≤ n → Close6Bad (S n) x → Close6Bad (S m) x := by
      intro m n hmn
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction d with
      | zero => simpa
      | succ d ih =>
        intro hb
        exact ih (by omega) ((hspec (m+d)).2.2.2.1 x hb)
    have hNotBad : ¬ ((T.critIdx x).1 = 1 ∨ (T.critIdx x).1 = 4) := by
      intro hBad
      have hb (n : ℕ) (hn : N ≤ n) : Close6Bad (S n) x :=
        ⟨(hN n hn).1.mp hx,by rw [←(hN n hn).2.1 hx]; exact hBad⟩
      let p : I := ⟨x,hMono 0 N (Nat.zero_le _) (hb N le_rfl)⟩
      exact ((hspec (e p)).2.2.2.2 p rfl)
        (hMono (e p+1) (max N (e p+1)) (le_max_right _ _) (hb _ (le_max_left _ _)))
    rw [←hixN] at hNo
    have hlim := (T.critIdx x).2
    change (T.critIdx x).1 = 2 ∨ (T.critIdx x).1 = 3
    omega
  · intro x hx
    obtain ⟨N,hN⟩ := hcrit x
    change T.F_self x.1 = ((T.critIdx x).1 : ℝ)
    rw [(hN N le_rfl).2.2,(hN N le_rfl).2.1 hx]
    exact (Z N).1.same x ((hN N le_rfl).1.mp hx)

#print axioms close6_bounded_trade_from_uniform_moves

private abbrev Euc5 := Euc 5

open private restrict_morse_chart_of_eventuallyEq_add_zf from
  Poincare4DModern.Outer.BKKPR20_Step1_W2IncidenceReordering5D

set_option maxHeartbeats 1500000 in
/-- Generalized exact-level assembly of a compact raw trade. The new
critical point may have either middle index, so the same builder serves
both directions. The finite bound here is explicit but may grow under
iteration; it is not a uniform bound for infinitely many trades. -/
theorem close6_finish_exact_raw_trade
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (p q : CappedInterior U)
    (hp : Close6Bad S p)
    (hNo : W2No05 S) (hSame : W2SameLevel S)
    (j : Fin 6) (hj : j.1 = 2 ∨ j.1 = 3)
    (hqold : ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (K : Set (CappedInterior U)) (hK : IsCompact K) (hqK : q ∈ K)
    {d : ℝ} (hd : 0 ≤ d)
    (hKrad : ∀ w ∈ K, |S.r_sm w.1-S.r_sm p.1| ≤ d)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_morse : IsMorse 5 g)
    (hout : ∀ w ∉ K, g w = S.F_self w.1 ∧ Y.toFun w = S.X_self.toFun w)
    (hcrit : ∀ w, IsCriticalPt 5 g w ↔ w=q ∨
      (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p))
    (hold : ∀ w, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → w≠p →
      g =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val))
    (hqchart : ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      q ∈ φ.source ∧ φ q = 0 ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g q + morseQuad j.1 5 y)
    (hqheight : g q = (j.1 : ℝ))
    (hbnd : ∀ w, 0 ≤ Y.lieDeriv g w)
    (hpos : ∀ w, 0 < Y.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.R_spread = 2*S.R_spread + 2*d ∧
      (∀ w, w ∉ K → T.F_self w.1 = S.F_self w.1 ∧ T.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w, IsCriticalPt 5 (T.F_self ∘ Subtype.val) w ↔ w=q ∨
        (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p)) ∧
      T.critIdx q = j ∧ (∀ w, w ≠ q → T.critIdx w = S.critIdx w) ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → T.X_self.toFun w = S.X_self.toFun w) ∧
      W2No05 T ∧ W2SameLevel T ∧
      (∀ x, Close6Bad T x → Close6Bad S x) ∧ ¬ Close6Bad T p := by
  classical
  let M := CappedInterior U
  let idx : M → Fin 6 := fun w => if w=q then j else S.critIdx w
  have hidxq : idx q = j := if_pos rfl
  have hidxold (w : M) (h : w ≠ q) : idx w = S.critIdx w := if_neg h
  have hgOld (w : M) (hc : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) (hne : w ≠ p) :
      g w = S.F_self w.1 := (hold w hc hne).eq_of_nhds
  have hbounds := w2_raw_bounded_trade_height_bounds S K hK g hg (fun w hw => (hout w hw).1) (fun w hw => by
    rcases (hcrit w).mp hw with rfl|⟨hw,hne⟩
    · rw [hqheight]
      rcases hj with hj' | hj' <;> rw [hj'] <;> norm_num
    · rw [hgOld w hw hne]
      exact S.F_self_int_bounds w)
  have hfin (R : ℝ) : {w : M | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ R}.Finite := by
    refine ((S.crit_in_sublevel_finite R).insert q).subset ?_
    intro w hw
    rcases (hcrit w).mp hw.1 with rfl|⟨hc,_⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hc,hw.2⟩
  have hChart (w : M) (hw : IsCriticalPt 5 g w) :
      ∃ φ : OpenPartialHomeomorph M Euc5, w∈φ.source ∧ φ w=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target,g (φ.symm y)=g w+morseQuad (idx w).1 5 y := by
    by_cases h : w=q
    · subst w
      rw [hidxq]
      exact hqchart
    · obtain ⟨hc,hne⟩ := ((hcrit w).mp hw).resolve_left h
      obtain ⟨k,hk,φ,hsrc,hz,hφ,hφs,hquad⟩ :=
        exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse w hc
      have hi := S.critIdx_unique w hc k hk φ hsrc hz (hφ.of_le (by simp))
        (hφs.of_le (by simp)) hquad
      rw [hidxold w h,←hi]
      exact restrict_morse_chart_of_eventuallyEq_add_zf (c:=0) hsrc hz hφ hφs hquad
        (by simpa only [add_zero] using hold w hc hne)
  have hidxuniq (w : M) (hw : IsCriticalPt 5 g w) :
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph M Euc5),
        w ∈ φ'.source → φ' w = 0 →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g w + morseQuad k' 5 y) →
        k' = (idx w).1 := by
    intro k' hk' φ' h1 h2 h3 h4 h5
    let H : CappedCylinder U → ℝ := fun z => if hz : z∈CappedInterior U then g ⟨z,hz⟩ else 0
    have hH : (H ∘ Subtype.val : M → ℝ) = g := by funext z; simp [H]
    have hHs : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (H ∘ Subtype.val : M → ℝ) := hH.symm ▸ hg
    have hHm : IsMorse 5 (H ∘ Subtype.val : M → ℝ) := hH.symm ▸ hg_morse
    have hHw : IsCriticalPt 5 (H ∘ Subtype.val : M → ℝ) w := hH.symm ▸ hw
    have hHv (z : M) : H z.1 = g z := congrFun hH z
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index hHs hHm w hHw
    obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ := hChart w hw
    have he1 := huniq k' hk' φ' h1 h2 h3 h4 (fun y hy => by simpa only [hHv] using h5 y hy)
    have he2 := huniq (idx w).1 (Nat.le_of_lt_succ (idx w).2) φ₀ hw0 hφ0w
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) (fun y hy => by simpa only [hHv] using hquad0 y hy)
    omega
  have hself (w : M) (hw : IsCriticalPt 5 g w) :
      g w ∈ Set.Ioo (((idx w).1 : ℝ)-1/4) (((idx w).1 : ℝ)+1/4) := by
    by_cases he : w=q
    · subst w
      rw [hidxq,hqheight]
      exact ⟨by linarith,by linarith⟩
    · obtain ⟨hc,hnp⟩ := ((hcrit w).mp hw).resolve_left he
      rw [hgOld w hc hnp,hidxold w he]
      exact S.self_indexed w hc
  let Ks : Unit → Set M := fun _ => K
  let Rnew := 2*S.R_spread+2*d
  have hRnew : 0<Rnew := by dsimp [Rnew];linarith [S.R_spread_pos]
  have hdiam (x : M) (hx : x∈K) (y : M) (hy : y∈K) :
      |S.r_sm y.1-S.r_sm x.1| ≤ 2*d := by
    calc
      |S.r_sm y.1-S.r_sm x.1| = |(S.r_sm y.1-S.r_sm p.1)-(S.r_sm x.1-S.r_sm p.1)| := by congr 1;ring
      _ ≤ |S.r_sm y.1-S.r_sm p.1|+|S.r_sm x.1-S.r_sm p.1| := by
        simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (S.r_sm y.1-S.r_sm p.1) (-(S.r_sm x.1-S.r_sm p.1))
      _ ≤ 2*d := by linarith [hKrad x hx,hKrad y hy]
  have hspread (a b : ℝ) (hab : a≤b) (γ : ℝ → M) (hγ : IsPosCollinearCurve Y γ a b) :
      |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ Rnew := by
    have hh := uniform_global_spread_of_disjoint_F_separated_edits
      (K:=Ks) (X:=S.X_self) (Y:=Y) (r:=fun w : M => S.r_sm w.1) (Fintype.equivFin Unit)
      S.R_spread_pos.le (show 0≤2*d by positivity) (fun _ => hK.isClosed)
      (fun _ => hdiam) (fun w hw => (hout w (hw ())).2)
      S.X_self_spread (fun _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _) hab hγ
    simpa [Rnew,Ks,one_add_one_eq_two] using hh
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S C Ks (fun _ => hK)
    (locallyFinite_of_finite _) g Y idx Rnew hRnew hg
    (fun w hw => (hout w (hw ())).1) hbounds hg_morse hfin hidxuniq hself hbnd hpos hspread
  let T := built.1.1
  obtain ⟨_,hW,hr,hFG,hX,hidx,hR⟩ := built.2
  have hFout (z : CappedCylinder U) (hz : ∀ i, z∉(Subtype.val : M → CappedCylinder U) '' Ks i) :
      T.F_self z = S.F_self z := by
    by_cases hzi : z∈CappedInterior U
    · have hh : T.F_self z = g ⟨z,hzi⟩ := congrFun hFG ⟨z,hzi⟩
      rw [hh]
      exact (hout _ (fun h => hz () ⟨⟨z,hzi⟩,h,rfl⟩)).1
    · rw [cappedInterior_eq_compl_ends] at hzi
      have h : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        change ¬ ¬ _ at hzi;exact not_not.mp hzi
      rcases h with ⟨x,rfl⟩|⟨u,rfl⟩
      · rw [T.F_self_bot,S.F_self_bot]
      · rw [T.F_self_top,S.F_self_top]
  let C' := boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C T Ks
    (fun _ => hK) (locallyFinite_of_finite _) hr hFout
  refine ⟨T,C',hW,hr,hR,?_,?_,by rw [hidx,hidxq],fun w hw => by rw [hidx,hidxold w hw],?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hw
    exact ⟨(congrFun hFG w).trans (hout w hw).1,by rw [hX];exact (hout w hw).2⟩
  · intro w
    rw [hFG]
    exact hcrit w
  · intro z hz
    exact hz.1
  · intro z hz
    exact hz.1
  · intro w hw
    have hwK : w∉K := fun hk => by
      have hmem : w.1∈ ⋃ i, (Subtype.val : M → CappedCylinder U) '' Ks i :=
        Set.mem_iUnion.mpr ⟨(),w,hk,rfl⟩
      rcases hw with hw|hw <;> exact hw.2 hmem
    rw [hX]
    exact (hout w hwK).2


  · intro w hw
    rw [hFG] at hw
    rw [hidx]
    rcases (hcrit w).mp hw with rfl|⟨hc,_⟩
    · rw [hidxq]
      omega
    · have hnq : w ≠ q := fun h => hqold (h ▸ hc)
      rw [hidxold w hnq]
      exact hNo w hc
  · intro w hw
    rw [hFG] at hw
    rw [show T.F_self w.1 = g w from congrFun hFG w,hidx]
    rcases (hcrit w).mp hw with rfl|⟨hc,hnp⟩
    · rw [hidxq]
      exact hqheight
    · have hnq : w ≠ q := fun h => hqold (h ▸ hc)
      rw [hidxold w hnq,hgOld w hc hnp]
      exact hSame w hc
  · intro w hw
    have hc : IsCriticalPt 5 g w := by rw [←hFG]; exact hw.1
    have hb := hw.2
    rw [hidx] at hb
    rcases (hcrit w).mp hc with rfl|⟨hc',_⟩
    · rw [hidxq] at hb
      omega
    · have hnq : w ≠ q := fun h => hqold (h ▸ hc')
      rw [hidxold w hnq] at hb
      exact ⟨hc',hb⟩
  · intro hw
    have hc : IsCriticalPt 5 g p := by rw [←hFG]; exact hw.1
    rcases (hcrit p).mp hc with he|⟨_,hnp⟩
    · exact hqold (he ▸ hp.1)
    · exact hnp rfl

#print axioms close6_finish_exact_raw_trade

/-- Exact reduction of the frozen prepared leveled trade statement to
the existence of common-bound local moves on an initial verticalized
source. The hypothesis below is a geometric residual: the lemma does
not assert it, and does not close the acceptance theorem unconditionally. -/
theorem close6_preparedLeveledTrade_of_uniform_local_moves
    (hgeom :
      ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
        [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P] [ContractibleSpace P]
        {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
        {δ : ControlRadius}
        (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S),
      (∀ t : HalfLine, δ t ≤ 1/8) → W2No05 S.toBoundedSpread → W2CapFreeSlabs5D S →
      HasControlledEndPaths5D S.toBoundedSpread 1 → W2SameLevel S.toBoundedSpread →
      ∃ (B : BoundedSpreadMorseStructure5D hU D eU δ) (CB : BoundedSpreadBoundaryCollar5D B)
        (R d : ℝ),
        B.Wctrl = S.Wctrl ∧ B.r_sm = S.r_sm ∧
        B.F_self = S.F_self ∧ B.critIdx = S.critIdx ∧
        W2CollarVertical5D CB ∧ B.R_spread ≤ R ∧ Close6UniformLocalMoves5D B R d) :
    W2PreparedLeveledTrade5D := by
  intro P _ _ _ _ _ _ U hU D eU δ S C hδ hNo hCap hEnd hSame
  obtain ⟨B,CB,R,d,hW,hr,hF,hidx,hVert,hR,hMove⟩ :=
    hgeom S C hδ hNo hCap hEnd hSame
  have hNoB : W2No05 B := by
    intro x hx
    rw [hF] at hx
    change (B.critIdx x).1 ≠ 0 ∧ (B.critIdx x).1 ≠ 5
    rw [hidx]
    exact hNo x hx
  have hSameB : W2SameLevel B := by
    intro x hx
    rw [hF] at hx
    change B.F_self x.1 = ((B.critIdx x).1 : ℝ)
    rw [hF,hidx]
    exact hSame x hx
  obtain ⟨T,CT,hTW,hTr,hPure,hSameT,hCT⟩ :=
    close6_bounded_trade_from_uniform_moves B CB hNoB hSameB R d hR hMove
  exact ⟨T,CT,hTW.trans hW,hTr.trans hr,hPure,hSameT,hCT hVert⟩

#print axioms close6_preparedLeveledTrade_of_uniform_local_moves
end Poincare4DModern.Outer
