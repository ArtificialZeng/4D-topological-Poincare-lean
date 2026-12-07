import Poincare4DModern.Outer.BKKPR20_Step1_W2WallTrappedLimit5D

/-! Locally finite limits of wall-trapped Morse edits allowing births.
Critical sets are allowed to change; local eventual agreement and uniform
compactness of radial sublevel sets control the limit. -/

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

/-- The local eventual limit, even when compact edits introduce new
critical points. The limit critical points and their indices agree with
every sufficiently late stage locally. -/
theorem exists_w2_wallTrapped_trade_limit
    (S : ℕ → WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D (S 0))
    (K : ℕ → Set (CappedInterior U))
    (hK : ∀ n, IsCompact (K n))
    (hlf : LocallyFinite (fun n => (Subtype.val : CappedInterior U → CappedCylinder U) '' K n))
    (hW : ∀ n, (S n).Wctrl = (S 0).Wctrl)
    (hr : ∀ n, (S n).r_sm = (S 0).r_sm)
    (hcut : ∀ n, (S n).slabCut = (S 0).slabCut)
    (hwall : ∀ n, (S n).δ_wall = (S 0).δ_wall)
    (hDistinct : ∀ n, W2LocalDistinctCriticalHeights5D (S n))
    (hF : ∀ n x, x ∉ K n → (S (n+1)).F_self x.1 = (S n).F_self x.1)
    (hX : ∀ n x, x ∉ K n → (S (n+1)).X_self.toFun x = (S n).X_self.toFun x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = (S 0).Wctrl ∧ T.r_sm = (S 0).r_sm ∧ T.slabCut = (S 0).slabCut ∧
      T.δ_wall = (S 0).δ_wall ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x : CappedInterior U, ∃ N : ℕ, ∀ n ≥ N,
        (IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
          IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) ∧
        (IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → T.critIdx x = (S n).critIdx x)) ∧
      (∀ x, (∀ n, x ∉ K n) → T.F_self x.1 = (S 0).F_self x.1 ∧
        T.X_self.toFun x = (S 0).X_self.toFun x) := by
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
  have hOut (x : M) (hx : ∀ n, x ∉ K n) : g x = F 0 x ∧ Y.toFun x = (X 0).toFun x := by
    have hh : ∀ n, F n x = F 0 x ∧ (X n).toFun x = (X 0).toFun x := by
      intro n
      induction n with
      | zero => exact ⟨rfl,rfl⟩
      | succ n ih => exact ⟨(hF n x (hx n)).trans ih.1,(hX n x (hx n)).trans ih.2⟩
    exact ⟨(hG x (N x) le_rfl x (hxV x)).1.trans (hh (N x)).1,(hG x (N x) le_rfl x (hxV x)).2.trans (hh (N x)).2⟩
  have hgBounds (x : M) : -(1/2:ℝ) < g x ∧ g x < 11/2 := by
    rw [(hG x (N x) le_rfl x (hxV x)).1]
    exact (S (N x)).F_self_int_bounds x
  have hfin (k : ℕ) : {x : M | IsCriticalPt 5 g x ∧ (S 0).r_sm x.1 ≤ (S 0).slabCut k}.Finite := by
    let Q : Set (CappedCylinder U) := {z | (S 0).r_sm z ≤ (S 0).slabCut k + 1}
    have hQ : IsCompact Q := isCompact_sublevel_of_tendsto_atTop
      (S 0).r_sm_continuous (S 0).r_sm_proper _
    have hfinite := hlf.finite_nonempty_inter_compact hQ
    let L := hfinite.toFinset.sup id + 1
    have hno (i : ℕ) (hi : L ≤ i) (x : M) (hx : x.1 ∈ Q) : x ∉ K i := by
      intro hmem
      have hi_mem : i ∈ hfinite.toFinset := hfinite.mem_toFinset.mpr
        ⟨x.1,⟨x,hmem,rfl⟩,hx⟩
      have hle : i ≤ hfinite.toFinset.sup id := Finset.le_sup (f := id) hi_mem
      dsimp [L] at hi
      omega
    have hstable (x : M) (hx : x.1 ∈ Q) (n : ℕ) (hn : L ≤ n) : F n x = F L x := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      induction d with
      | zero => rfl
      | succ d ih =>
        exact (hF (L+d) x (hno (L+d) (by omega) x hx)).trans (ih (by omega))
    have hagree (x : M) (hx : x.1 ∈ Q) : g x = F L x :=
      ((hG x (max (N x) L) (le_max_left _ _) x (hxV x)).1).trans
        (hstable x hx _ (le_max_right _ _))
    refine ((S L).crit_in_sublevel_finite k).subset ?_
    intro x hx
    have hxr : (S 0).r_sm x.1 ≤ (S 0).slabCut k := hx.2
    have he : g =ᶠ[𝓝 x] F L := by
      have hopen : IsOpen {y : M | (S 0).r_sm y.1 < (S 0).slabCut k + 1} :=
        isOpen_lt ((S 0).r_sm_continuous.comp continuous_subtype_val) continuous_const
      have hmem : x ∈ {y : M | (S 0).r_sm y.1 < (S 0).slabCut k + 1} := by
        change (S 0).r_sm x.1 < (S 0).slabCut k + 1
        linarith
      filter_upwards [hopen.mem_nhds hmem] with y hy
      apply hagree y
      change (S 0).r_sm y.1 ≤ (S 0).slabCut k + 1
      exact le_of_lt (show (S 0).r_sm y.1 < (S 0).slabCut k + 1 from hy)
    refine ⟨(isCriticalPt_congr_of_eventuallyEq he).mp hx.1,?_⟩
    rw [hr L,hcut L]
    exact hxr
  have hnw (x : M) (hx : IsCriticalPt 5 g x) := (S (N x)).crit_no_wall x ((hcrit x (N x) le_rfl).mp hx)
  have hnw' (x : M) (hx : IsCriticalPt 5 g x) :
      ∀ k : ℕ, (S 0).δ_wall k < |(S 0).r_sm x.1 - (S 0).slabCut k| := by
    have hh := hnw x hx
    rw [hr (N x),hcut (N x),hwall (N x)] at hh
    exact hh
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
  have hLie (x : M) : Y.lieDeriv g x = (X (N x)).lieDeriv (F (N x)) x ∧
      Y.toFun x = (X (N x)).toFun x := by
    have he : g =ᶠ[𝓝 x] F (N x) :=
      Filter.eventually_of_mem ((hV x).mem_nhds (hxV x)) fun y hy => (hG x (N x) le_rfl y hy).1
    have hY := (hG x (N x) le_rfl x (hxV x)).2
    refine ⟨?_,hY⟩
    unfold SmoothVectorField.lieDeriv
    rw [hY,mfderivReal_congr_of_eventuallyEq he]
  have hYnn (x : M) : 0 ≤ Y.lieDeriv g x := by
    rw [(hLie x).1]
    exact (S (N x)).X_self_nn x
  have hYpos (x : M) : 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := by
    rw [(hLie x).1,hcrit x (N x) le_rfl]
    exact (S (N x)).X_self_pos x
  have hwallEq (x : M) : ∃ n : ℕ, Y.lieDeriv ((S 0).r_sm ∘ Subtype.val) x =
      (S n).X_self.lieDeriv ((S n).r_sm ∘ Subtype.val) x := by
    refine ⟨N x,?_⟩
    unfold SmoothVectorField.lieDeriv
    rw [hr (N x),(hLie x).2]
  have hWalls : HasAlternatingWallSigns (S 0).r_sm (S 0).slabCut (S 0).δ_wall true Y := by
    refine ⟨fun k x hx => ?_,fun k x hx => ?_⟩
    · change 0 < Y.lieDeriv ((S 0).r_sm ∘ Subtype.val) x
      obtain ⟨n,hn⟩ := hwallEq x
      rw [hn]
      exact (S n).X_self_walls.1 k x (by rw [hr n,hcut n,hwall n];exact hx)
    · change Y.lieDeriv ((S 0).r_sm ∘ Subtype.val) x < 0
      obtain ⟨n,hn⟩ := hwallEq x
      rw [hn]
      exact (S n).X_self_walls.2 k x (by rw [hr n,hcut n,hwall n];exact hx)
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d (S 0) C K hK hlf g Y idx
    hgsm (fun x hx => (hOut x hx).1) hgBounds hgM hfin hnw' hidxUnique hself hYnn hYpos hWalls
  let T := built.1.1
  let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_,hW',hr',hc',hw',hFg,hXY,hi'⟩ := built.2
  have hDistinct' : W2LocalDistinctCriticalHeights5D T := by
    intro m x hx y hy heq
    let L := max (N x) (N y)
    have hxg : g x = F L x := (hG x L (le_max_left _ _) x (hxV x)).1
    have hyg : g y = F L y := (hG y L (le_max_right _ _) y (hxV y)).1
    have hxc : IsCriticalPt 5 g x := by rw [← hFg]; exact hx.1
    have hyc : IsCriticalPt 5 g y := by rw [← hFg]; exact hy.1
    have hxb : x ∈ slabB5 (S L).r_sm (S L).slabCut m := by
      have hh : x ∈ slabB5 T.r_sm T.slabCut m := hx.2
      have hrT : T.r_sm = (S 0).r_sm := hr'
      have hcT : T.slabCut = (S 0).slabCut := hc'
      rw [hrT,hcT] at hh
      rw [hr L,hcut L]
      exact hh
    have hyb : y ∈ slabB5 (S L).r_sm (S L).slabCut m := by
      have hh : y ∈ slabB5 T.r_sm T.slabCut m := hy.2
      have hrT : T.r_sm = (S 0).r_sm := hr'
      have hcT : T.slabCut = (S 0).slabCut := hc'
      rw [hrT,hcT] at hh
      rw [hr L,hcut L]
      exact hh
    apply hDistinct L m ⟨(hcrit x L (le_max_left _ _)).mp hxc,hxb⟩
      ⟨(hcrit y L (le_max_right _ _)).mp hyc,hyb⟩
    change F L x = F L y
    rw [←hxg,←hyg,←hFg]
    exact heq
  refine ⟨T,C',hW',hr',hc',hw',hDistinct',?_,?_⟩
  · intro x
    refine ⟨N x,fun n hn => ⟨?_,?_⟩⟩
    · rw [hFg]
      exact hcrit x n hn
    · intro hc
      rw [hi']
      apply hidx x n hn
      rwa [←hFg]
  · intro x hx
    have hEg : T.F_self x.1 = g x := congrFun hFg x
    rw [hEg,hXY]
    exact hOut x hx

#print axioms exists_w2_wallTrapped_trade_limit
end Poincare4DModern.Outer
