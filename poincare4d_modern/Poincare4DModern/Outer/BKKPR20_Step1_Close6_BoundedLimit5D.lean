import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLimit5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D

/-! A bounded-spread limit for locally finite edits, allowing changing
critical sets and arbitrary wall crossings. Unlike the strict-wall limit,
a common upper bound on the spreads of the finite stages is needed. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

set_option maxHeartbeats 2000000 in
/-- All sufficiently late stages agree on each compact set disjoint from
the boundary, and on each finite radial sublevel in the critical region.
This also transfers the uniform spread bound along every compact curve. -/
theorem close6_exists_bounded_trade_limit
    (S : ℕ → BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D (S 0))
    (K : ℕ → Set (CappedInterior U))
    (hK : ∀ n, IsCompact (K n))
    (hlf : LocallyFinite (fun n => (Subtype.val : CappedInterior U → CappedCylinder U) '' K n))
    (hW : ∀ n, (S n).Wctrl = (S 0).Wctrl)
    (hr : ∀ n, (S n).r_sm = (S 0).r_sm)
    (R : ℝ) (hR : 0 < R)
    (hspread : ∀ n, (S n).R_spread ≤ R)
    (hF : ∀ n x, x ∉ K n → (S (n+1)).F_self x.1 = (S n).F_self x.1)
    (hX : ∀ n x, x ∉ K n → (S (n+1)).X_self.toFun x = (S n).X_self.toFun x) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = (S 0).Wctrl ∧ T.r_sm = (S 0).r_sm ∧ T.R_spread = R ∧
      (∀ x : CappedInterior U, ∃ N : ℕ, ∀ n ≥ N,
        (IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
          IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) ∧
        (IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → T.critIdx x = (S n).critIdx x) ∧
        T.F_self x.1 = (S n).F_self x.1) ∧
      (∀ x, (∀ n, x ∉ K n) → T.F_self x.1 = (S 0).F_self x.1 ∧
        T.X_self.toFun x = (S 0).X_self.toFun x) ∧
      (W2CollarVertical5D C → W2CollarVertical5D C') := by
  classical
  let M := CappedInterior U
  let F : ℕ → M → ℝ := fun n => (S n).F_self ∘ Subtype.val
  let X : ℕ → SmoothVectorField 5 M := fun n => (S n).X_self
  have hlf_int : LocallyFinite K := by
    intro x
    obtain ⟨V,hV,hfin⟩ := hlf x.1
    refine ⟨Subtype.val ⁻¹' V,continuous_subtype_val.continuousAt hV,hfin.subset ?_⟩
    rintro i ⟨y,hyK,hyV⟩
    exact ⟨y.1,⟨y,hyK,rfl⟩,hyV⟩
  obtain ⟨g,hgloc,hgsm,hgM,_,_⟩ := exists_locally_finite_limit_of_morse_sequence
    F K (fun n => (S n).F_self_smooth_int) (fun n => (S n).F_self_isMorse) hK hlf_int hF
  obtain ⟨Y,hYloc⟩ := exists_locally_finite_limit_of_vf_sequence X K hlf_int hX
  have hloc (x : M) : ∃ N V, IsOpen V ∧ x ∈ V ∧
      (∀ n ≥ N, ∀ y ∈ V, g y = F n y ∧ Y.toFun y = (X n).toFun y) := by
    obtain ⟨N,V,hV,hxV,hg,hn⟩ := hgloc x
    obtain ⟨N',V',hV',hxV',hY,hn'⟩ := hYloc x
    refine ⟨max N N',V∩V',hV.inter hV',⟨hxV,hxV'⟩,?_⟩
    intro n hnmax y hy
    exact ⟨(hg y hy.1).trans (hn n ((le_max_left _ _).trans hnmax) y hy.1).symm,
      (hY y hy.2).trans (hn' n ((le_max_right _ _).trans hnmax) y hy.2).symm⟩
  choose N V hV hxV hG using hloc
  let idx : M → Fin 6 := fun x => (S (N x)).critIdx x
  have hcrit (x : M) (n : ℕ) (hn : N x ≤ n) :
      IsCriticalPt 5 g x ↔ IsCriticalPt 5 (F n) x :=
    isCriticalPt_congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hV x).mem_nhds (hxV x))
        fun y hy => (hG x n hn y hy).1)
  have hidx (x : M) (n : ℕ) (hn : N x ≤ n) (hx : IsCriticalPt 5 g x) :
      idx x = (S n).critIdx x := by
    have ha := (S (N x)).self_indexed x ((hcrit x (N x) le_rfl).mp hx)
    have hb := (S n).self_indexed x ((hcrit x n hn).mp hx)
    have heqa := (hG x (N x) le_rfl x (hxV x)).1
    have heqb := (hG x n hn x (hxV x)).1
    change F (N x) x ∈ _ at ha
    change F n x ∈ _ at hb
    rw [← heqa] at ha
    rw [← heqb] at hb
    apply Fin.ext
    change ((S (N x)).critIdx x).1 = ((S n).critIdx x).1
    rcases lt_trichotomy ((S (N x)).critIdx x).1 ((S n).critIdx x).1 with hlt | heq | hgt
    · have hle : ((((S (N x)).critIdx x).1 : ℝ) + 1) ≤ ((S n).critIdx x).1 := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      exact False.elim (by linarith [ha.1,ha.2,hb.1,hb.2])
    · exact heq
    · have hle : ((((S n).critIdx x).1 : ℝ) + 1) ≤ ((S (N x)).critIdx x).1 := by
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      exact False.elim (by linarith [ha.1,ha.2,hb.1,hb.2])
  have hstable (L : ℕ) (x : M) (hx : ∀ i ≥ L, x ∉ K i) (n : ℕ) (hn : L ≤ n) :
      F n x = F L x ∧ (X n).toFun x = (X L).toFun x := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => exact ⟨rfl,rfl⟩
    | succ d ih =>
      have hi := ih (by omega)
      exact ⟨(hF (L+d) x (hx _ (by omega))).trans hi.1,
        (hX (L+d) x (hx _ (by omega))).trans hi.2⟩
  have hagree (L : ℕ) (x : M) (hx : ∀ i ≥ L, x ∉ K i) :
      g x = F L x ∧ Y.toFun x = (X L).toFun x := by
    have h₁ := hG x (max (N x) L) (le_max_left _ _) x (hxV x)
    have h₂ := hstable L x hx (max (N x) L) (le_max_right _ _)
    exact ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩
  have hOut (x : M) (hx : ∀ n, x ∉ K n) :
      g x = F 0 x ∧ Y.toFun x = (X 0).toFun x :=
    hagree 0 x (fun i _ => hx i)
  have hgBounds (x : M) : -(1/2:ℝ) < g x ∧ g x < 11/2 := by
    rw [(hG x (N x) le_rfl x (hxV x)).1]
    exact (S (N x)).F_self_int_bounds x
  have htail (Q : Set (CappedCylinder U)) (hQ : IsCompact Q) :
      ∃ L : ℕ, ∀ i ≥ L, ∀ x : M, x.1 ∈ Q → x ∉ K i := by
    have hfinite := hlf.finite_nonempty_inter_compact hQ
    let L := hfinite.toFinset.sup id + 1
    refine ⟨L, fun i hi x hx hm => ?_⟩
    have hi_mem : i ∈ hfinite.toFinset := hfinite.mem_toFinset.mpr
      ⟨x.1,⟨x,hm,rfl⟩,hx⟩
    have hle : i ≤ hfinite.toFinset.sup id := Finset.le_sup (f := id) hi_mem
    dsimp [L] at hi
    omega
  have hfin (s : ℝ) : {x : M | IsCriticalPt 5 g x ∧ (S 0).r_sm x.1 ≤ s}.Finite := by
    let Q : Set (CappedCylinder U) := {z | (S 0).r_sm z ≤ s + 1}
    have hQ : IsCompact Q := isCompact_sublevel_of_tendsto_atTop
      (S 0).r_sm_continuous (S 0).r_sm_proper _
    obtain ⟨L,hL⟩ := htail Q hQ
    refine ((S L).crit_in_sublevel_finite s).subset ?_
    intro x hx
    have hxr : (S 0).r_sm x.1 ≤ s := hx.2
    have he : g =ᶠ[𝓝 x] F L := by
      have hopen : IsOpen {y : M | (S 0).r_sm y.1 < s + 1} :=
        isOpen_lt ((S 0).r_sm_continuous.comp continuous_subtype_val) continuous_const
      have hmem : x ∈ {y : M | (S 0).r_sm y.1 < s + 1} := by
        change (S 0).r_sm x.1 < s + 1
        linarith
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact (hagree L y (fun i hi => hL i hi y
        (le_of_lt (show (S 0).r_sm y.1 < s + 1 from hy)))).1
    exact ⟨(isCriticalPt_congr_of_eventuallyEq he).mp hx.1,by rw [hr L]; exact hxr⟩
  have hidxUnique (x : M) (hx : IsCriticalPt 5 g x)
      (k : ℕ) (hk : k ≤ 5) (φ : OpenPartialHomeomorph M Euc5)
      (hxs : x ∈ φ.source) (hx0 : φ x = 0)
      (hφ : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ φ.source)
      (hφs : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ.symm φ.target)
      (hq : ∀ y ∈ φ.target, g (φ.symm y) = g x + morseQuad k 5 y) :
      k = (idx x).1 := by
    let L := N x
    let Ux := V x
    have hUx := hV x
    have hxUx := hxV x
    have hGL := hG x L le_rfl
    let V' := φ.source ∩ Ux
    have hV' : IsOpen V' := φ.open_source.inter hUx
    let φ' := φ.restrOpen V' hV'
    have hsrc : φ'.source = V' := Set.inter_eq_right.mpr Set.inter_subset_left
    refine (S L).critIdx_unique x ((hcrit x L le_rfl).mp hx) k hk φ'
      (by rw [hsrc];exact ⟨hxs,hxUx⟩) hx0
      (hφ.mono (by rw [hsrc];exact Set.inter_subset_left))
      (hφs.mono fun _ hy => hy.1) (fun y hy => ?_)
    have hyV := φ'.map_target hy
    rw [hsrc] at hyV
    change F L (φ.symm y) = F L x + morseQuad k 5 y
    rw [← (hGL (φ.symm y) hyV.2).1,← (hGL x hxUx).1]
    exact hq y hy.1
  have hself (x : M) (hx : IsCriticalPt 5 g x) :
      g x ∈ Set.Ioo (((idx x).1 : ℝ)-1/4) (((idx x).1 : ℝ)+1/4) := by
    rw [(hG x (N x) le_rfl x (hxV x)).1]
    exact (S (N x)).self_indexed x ((hcrit x (N x) le_rfl).mp hx)
  have hLie (x : M) : Y.lieDeriv g x = (X (N x)).lieDeriv (F (N x)) x := by
    have he : g =ᶠ[𝓝 x] F (N x) :=
      Filter.eventually_of_mem ((hV x).mem_nhds (hxV x)) fun y hy => (hG x (N x) le_rfl y hy).1
    unfold SmoothVectorField.lieDeriv
    rw [(hG x (N x) le_rfl x (hxV x)).2,mfderivReal_congr_of_eventuallyEq he]
  have hYnn (x : M) : 0 ≤ Y.lieDeriv g x := by
    rw [hLie x]
    exact (S (N x)).X_self_nn x
  have hYpos (x : M) : 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := by
    rw [hLie x,hcrit x (N x) le_rfl]
    exact (S (N x)).X_self_pos x
  have hYspread (a b : ℝ) (hab : a ≤ b) (γ : ℝ → M)
      (hγ : IsPosCollinearCurve Y γ a b) :
      |(S 0).r_sm (γ b).1 - (S 0).r_sm (γ a).1| ≤ R := by
    let Q := (Subtype.val : M → CappedCylinder U) '' (γ '' Set.Icc a b)
    have hQ : IsCompact Q :=
      (isCompact_Icc.image_of_continuousOn hγ.1).image continuous_subtype_val
    obtain ⟨L,hL⟩ := htail Q hQ
    have hγL : IsPosCollinearCurve (X L) γ a b :=
      isPosCollinearCurve_congr_eq hγ fun t ht =>
        (hagree L (γ t) (fun i hi => hL i hi (γ t)
          ⟨γ t,⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩,rfl⟩)).2
    rw [←hr L]
    exact ((S L).X_self_spread a b hab γ hγL).trans (hspread L)
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d (S 0) C K hK hlf
    g Y idx R hR hgsm (fun x hx => (hOut x hx).1) hgBounds hgM hfin hidxUnique hself hYnn hYpos hYspread
  let T := built.1.1
  obtain ⟨_,hW',hr',hFg,hXY,hi',hR'⟩ := built.2
  have hFout (z : CappedCylinder U)
      (hz : ∀ i, z ∉ (Subtype.val : M → CappedCylinder U) '' K i) :
      T.F_self z = (S 0).F_self z := by
    by_cases hzi : z ∈ CappedInterior U
    · have hh : T.F_self z = g ⟨z,hzi⟩ := congrFun hFg ⟨z,hzi⟩
      rw [hh]
      exact (hOut ⟨z,hzi⟩ (fun i hi => hz i ⟨⟨z,hzi⟩,hi,rfl⟩)).1
    · rw [cappedInterior_eq_compl_ends] at hzi
      have he : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := not_not.mp hzi
      rcases he with ⟨x,rfl⟩|⟨u,rfl⟩
      · rw [T.F_self_bot,(S 0).F_self_bot]
      · rw [T.F_self_top,(S 0).F_self_top]
  let C' := boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C T K hK hlf hr' hFout
  refine ⟨T,C',hW',hr',hR',?_,?_,?_⟩
  · intro x
    refine ⟨N x, fun n hn => ⟨?_,?_,?_⟩⟩
    · rw [hFg]; exact hcrit x n hn
    · intro hc
      rw [hi']
      apply hidx x n hn
      rwa [←hFg]
    · exact (congrFun hFg x).trans (hG x n hn x (hxV x)).1
  · intro x hx
    have hEg : T.F_self x.1 = g x := congrFun hFg x
    rw [hEg,hXY]
    exact hOut x hx
  · intro hVert x hx
    have hxC : x.1 ∈ C.V₀ ∪ C.V₁ := by
      rcases hx with h0 | h1
      · exact Or.inl h0.1
      · exact Or.inr h1.1
    have hno : ∀ i, x ∉ K i := by
      intro i hi
      have hm : x.1 ∈ ⋃ j, (Subtype.val : M → CappedCylinder U) '' K j :=
        mem_iUnion.mpr ⟨i,x,hi,rfl⟩
      rcases hx with h0 | h1
      · exact h0.2 hm
      · exact h1.2 hm
    change tangentSpaceCastModel (𝓘(ℝ,Euc5)) x (T.X_self.toFun x) = _
    rw [hXY,(hOut x hno).2]
    exact hVert x hxC

#print axioms close6_exists_bounded_trade_limit
end Poincare4DModern.Outer
