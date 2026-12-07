import Poincare4DModern.Outer.BKKPR20_Step1_Close6_BoundedLimit5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeNoCrossingSpread5D

/-! Gluing actual compact trade edits (which may introduce new middle
criticals) on disjoint locally finite supports. A supplied global field
spread criterion, rather than a fixed-wall condition, is used. -/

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

/-- The unwanted indices among the already extremum-free structures. -/
def Close6Bad (S : BoundedSpreadMorseStructure5D hU D eU δ) (x : CappedInterior U) : Prop :=
  IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧
    ((S.critIdx x).1 = 1 ∨ (S.critIdx x).1 = 4)

set_option maxHeartbeats 2000000 in
/-- Independent compact trades glue without any condition that the new
critical sets be subsets of the old ones. Only the unwanted points must
be eliminated on the relevant patches. The global output retains the
original control map, radius, and vertical collar property. -/
theorem close6_glue_compact_trades
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (hNo : W2No05 S) (hSame : W2SameLevel S)
    {ι : Type} (K W : ι → Set (CappedInterior U))
    (T : ι → BoundedSpreadMorseStructure5D hU D eU δ)
    (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (hWo : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i)
    (hDisj : Pairwise (Disjoint on W))
    (hr : ∀ i, (T i).r_sm = S.r_sm)
    (hOut : ∀ i x, x ∉ K i →
      (T i).F_self x.1 = S.F_self x.1 ∧ (T i).X_self.toFun x = S.X_self.toFun x)
    (hNoT : ∀ i, W2No05 (T i))
    (hSameT : ∀ i, W2SameLevel (T i))
    (hPure : ∀ i x, x ∈ W i → ¬ Close6Bad (T i) x)
    (hCover : ∀ x, Close6Bad S x → ∃ i, x ∈ K i)
    (R : ℝ) (hR : 0 < R)
    (hspread : ∀ (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U)),
      ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g →
      (∀ x, -(1/2:ℝ) < g x ∧ g x < 11/2) →
      (∀ x, 0 ≤ Y.lieDeriv g x) →
      (∀ i x, x ∈ W i → g x = (T i).F_self x.1 ∧
        Y.toFun x = (T i).X_self.toFun x) →
      (∀ x, (∀ i, x ∉ K i) → Y.toFun x = S.X_self.toFun x) →
      ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
        IsPosCollinearCurve Y γ a b →
        |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ R) :
    ∃ (T' : BoundedSpreadMorseStructure5D hU D eU δ)
      (C' : BoundedSpreadBoundaryCollar5D T'),
      T'.Wctrl = S.Wctrl ∧ T'.r_sm = S.r_sm ∧
      W2Pure23 T' ∧ W2SameLevel T' ∧
      (W2CollarVertical5D C → W2CollarVertical5D C') := by
  classical
  let M := CappedInterior U
  let F : M → ℝ := S.F_self ∘ Subtype.val
  let A : Option ι → BoundedSpreadMorseStructure5D hU D eU δ :=
    fun i => i.elim S T
  let pick (x : M) : Option ι := if h : ∃ i, x ∈ W i then some h.choose else none
  have hpick (i : ι) (x : M) (hx : x ∈ W i) : pick x = some i := by
    have h : ∃ j, x ∈ W j := ⟨i,hx⟩
    have he : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisj hne) h.choose_spec hx
    simp only [pick,dite_eq_left h,he]
  let g : M → ℝ := fun x => (A (pick x)).F_self x.1
  let Yraw : ∀ x : M, TangentSpace (𝓘(ℝ,Euc5)) x :=
    fun x => (A (pick x)).X_self.toFun x
  let idx : M → Fin 6 := fun x => (A (pick x)).critIdx x
  have hF_W (i : ι) (x : M) (hx : x ∈ W i) : g x = (T i).F_self x.1 := by
    dsimp only [g]; rw [hpick i x hx]; rfl
  have hX_W (i : ι) (x : M) (hx : x ∈ W i) : Yraw x = (T i).X_self.toFun x := by
    dsimp only [Yraw]; rw [hpick i x hx]; rfl
  have hOut' (x : M) (hx : ∀ i, x ∉ K i) :
      g x = F x ∧ Yraw x = S.X_self.toFun x := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      rw [hF_W i x hxi,hX_W i x hxi]
      exact hOut i x (hx i)
    · have he : pick x = none := dif_neg hex
      exact ⟨by dsimp only [g]; rw [he]; rfl,by dsimp only [Yraw]; rw [he]; rfl⟩
  have hlf_int : LocallyFinite K := by
    intro x
    obtain ⟨V,hV,hfin⟩ := hlf x.1
    refine ⟨Subtype.val ⁻¹' V,continuous_subtype_val.continuousAt hV,hfin.subset ?_⟩
    rintro i ⟨y,hyK,hyV⟩
    exact ⟨y.1,⟨y,hyK,rfl⟩,hyV⟩
  have hclosed : IsClosed (⋃ i, K i) :=
    hlf_int.isClosed_iUnion fun i => (hK i).isClosed
  have hloc (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, g y = (A (pick x)).F_self y.1 ∧
        Yraw y = (A (pick x)).X_self.toFun y := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      refine ⟨W i,hWo i,hxi,fun y hy => ?_⟩
      rw [hpick i x hxi]
      exact ⟨hF_W i y hy,hX_W i y hy⟩
    · have he : pick x = none := dif_neg hex
      refine ⟨(⋃ i, K i)ᶜ,hclosed.isOpen_compl,?_,fun y hy => ?_⟩
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        exact hex ⟨i,hKW i hi⟩
      · rw [he]
        exact hOut' y (fun i hi => hy (Set.mem_iUnion.mpr ⟨i,hi⟩))
  choose V hVo hxV hG using hloc
  let B := fun x => A (pick x)
  have hEv (x : M) : g =ᶠ[𝓝 x] (B x).F_self ∘ Subtype.val :=
    Filter.eventually_of_mem ((hVo x).mem_nhds (hxV x)) fun y hy => (hG x y hy).1
  have hgsm : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g :=
    fun x => ((B x).F_self_smooth_int x).congr_of_eventuallyEq (hEv x)
  let Y : SmoothVectorField 5 M :=
    { toFun := Yraw
      smooth_chartVec := fun e he y hy => by
        let x := e.symm y
        have hopen : IsOpen (e.target ∩ e.symm ⁻¹' V x) :=
          e.continuousOn_symm.isOpen_inter_preimage e.open_target (hVo x)
        have hev : chartVec e Yraw =ᶠ[𝓝 y] chartVec e (B x).X_self.toFun := by
          filter_upwards [hopen.mem_nhds ⟨hy,hxV x⟩] with z hz
          unfold chartVec
          rw [(hG x (e.symm z) hz.2).2]
        exact ((((B x).X_self.smooth_chartVec e he).contDiffAt
          (e.open_target.mem_nhds hy)).congr_of_eventuallyEq hev).contDiffWithinAt }
  have hCrit (x : M) : IsCriticalPt 5 g x ↔ IsCriticalPt 5 ((B x).F_self ∘ Subtype.val) x :=
    isCriticalPt_congr_of_eventuallyEq (hEv x)
  have hMorse : IsMorse 5 g := by
    intro x _ hx
    rw [isNondegenerateCrit_congr_of_eventuallyEq (hEv x)]
    exact (B x).F_self_isMorse x (Set.mem_univ x) ((hCrit x).mp hx)
  have hBounds (x : M) : -(1/2:ℝ) < g x ∧ g x < 11/2 := (B x).F_self_int_bounds x
  have hCritFin (s : ℝ) : {x : M | IsCriticalPt 5 g x ∧ S.r_sm x.1 ≤ s}.Finite := by
    let Q : Set (CappedCylinder U) := {z | S.r_sm z ≤ s}
    have hQ : IsCompact Q := isCompact_sublevel_of_tendsto_atTop
      S.r_sm_continuous S.r_sm_proper _
    let J := {i | ((Subtype.val : M → CappedCylinder U) '' K i ∩ Q).Nonempty}
    have hJ : J.Finite := hlf.finite_nonempty_inter_compact hQ
    have hJT : (⋃ i ∈ J, {x : M | IsCriticalPt 5 ((T i).F_self ∘ Subtype.val) x ∧
        (T i).r_sm x.1 ≤ s}).Finite :=
      hJ.biUnion (fun i _ => (T i).crit_in_sublevel_finite s)
    refine ((S.crit_in_sublevel_finite s).union hJT).subset ?_
    intro x hx
    by_cases h : ∃ i, x ∈ K i
    · obtain ⟨i,hi⟩ := h
      have he : pick x = some i := hpick i x (hKW i hi)
      have hc := (hCrit x).mp hx.1
      change IsCriticalPt 5 ((A (pick x)).F_self ∘ Subtype.val) x at hc
      rw [he] at hc
      exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
        ⟨⟨x.1,⟨x,hi,rfl⟩,hx.2⟩,hc,by rw [hr i]; exact hx.2⟩⟩)
    · have hn (i : ι) : x ∉ K i := fun hi => h ⟨i,hi⟩
      have ev : g =ᶠ[𝓝 x] F :=
        Filter.eventually_of_mem (hclosed.isOpen_compl.mem_nhds
          (show x ∈ (⋃ i, K i)ᶜ from fun hm => h (mem_iUnion.mp hm)))
          (fun y hy => (hOut' y (fun i hi => hy (mem_iUnion.mpr ⟨i,hi⟩))).1)
      exact Or.inl ⟨(isCriticalPt_congr_of_eventuallyEq ev).mp hx.1,hx.2⟩
  have hIdx (x : M) (hx : IsCriticalPt 5 g x)
      (k : ℕ) (hk : k ≤ 5) (φ : OpenPartialHomeomorph M Euc5)
      (hxs : x ∈ φ.source) (hx0 : φ x = 0)
      (hφ : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ φ.source)
      (hφs : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ.symm φ.target)
      (hq : ∀ y ∈ φ.target, g (φ.symm y) = g x + morseQuad k 5 y) :
      k = (idx x).1 := by
    let V' := φ.source ∩ V x
    have hV' : IsOpen V' := φ.open_source.inter (hVo x)
    let φ' := φ.restrOpen V' hV'
    have hsrc : φ'.source = V' := Set.inter_eq_right.mpr Set.inter_subset_left
    refine (B x).critIdx_unique x ((hCrit x).mp hx) k hk φ'
      (by rw [hsrc]; exact ⟨hxs,hxV x⟩) hx0
      (hφ.mono (by rw [hsrc];exact Set.inter_subset_left))
      (hφs.mono fun _ hy => hy.1) (fun y hy => ?_)
    have hyV := φ'.map_target hy
    rw [hsrc] at hyV
    change (B x).F_self (φ.symm y).1 = (B x).F_self x.1 + morseQuad k 5 y
    rw [← (hG x (φ.symm y) hyV.2).1,← (hG x x (hxV x)).1]
    exact hq y hy.1
  have hSelf (x : M) (hx : IsCriticalPt 5 g x) :
      g x ∈ Set.Ioo (((idx x).1 : ℝ)-1/4) (((idx x).1 : ℝ)+1/4) :=
    (B x).self_indexed x ((hCrit x).mp hx)
  have hLie (x : M) : Y.lieDeriv g x = (B x).X_self.lieDeriv ((B x).F_self ∘ Subtype.val) x := by
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 g x (Yraw x) = _
    rw [(hG x x (hxV x)).2,mfderivReal_congr_of_eventuallyEq (hEv x)]
  have hnn (x : M) : 0 ≤ Y.lieDeriv g x := by rw [hLie]; exact (B x).X_self_nn x
  have hpos (x : M) : 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := by
    rw [hLie,hCrit]; exact (B x).X_self_pos x
  have hXOut (x : M) (hx : ∀ i, x ∉ K i) : Y.toFun x = S.X_self.toFun x :=
    (hOut' x hx).2
  have hNoB (x : M) (hx : IsCriticalPt 5 g x) :
      (idx x).1 ≠ 0 ∧ (idx x).1 ≠ 5 := by
    have hc := (hCrit x).mp hx
    change IsCriticalPt 5 ((A (pick x)).F_self ∘ Subtype.val) x at hc
    change ((A (pick x)).critIdx x).1 ≠ 0 ∧ ((A (pick x)).critIdx x).1 ≠ 5
    cases he : pick x with
    | none => exact hNo x (by simpa only [he,A,Option.elim] using hc)
    | some i => exact hNoT i x (by simpa only [he,A,Option.elim] using hc)
  have hSameB (x : M) (hx : IsCriticalPt 5 g x) : g x = ((idx x).1 : ℝ) := by
    have hc := (hCrit x).mp hx
    change IsCriticalPt 5 ((A (pick x)).F_self ∘ Subtype.val) x at hc
    change (A (pick x)).F_self x.1 = (((A (pick x)).critIdx x).1 : ℝ)
    cases he : pick x with
    | none => exact hSame x (by simpa only [he,A,Option.elim] using hc)
    | some i => exact hSameT i x (by simpa only [he,A,Option.elim] using hc)
  have hPureB (x : M) (hx : IsCriticalPt 5 g x) : (idx x).1 = 2 ∨ (idx x).1 = 3 := by
    have hN := hNoB x hx
    have hLim := (idx x).2
    have hbad : ¬ ((idx x).1 = 1 ∨ (idx x).1 = 4) := by
      intro hb
      by_cases hex : ∃ i, x ∈ W i
      · obtain ⟨i,hi⟩ := hex
        have he := hpick i x hi
        have hc := (hCrit x).mp hx
        change IsCriticalPt 5 ((A (pick x)).F_self ∘ Subtype.val) x at hc
        change ((A (pick x)).critIdx x).1 = 1 ∨ ((A (pick x)).critIdx x).1 = 4 at hb
        rw [he] at hc hb
        exact hPure i x hi ⟨hc,hb⟩
      · have he : pick x = none := dif_neg hex
        have hc := (hCrit x).mp hx
        change IsCriticalPt 5 ((A (pick x)).F_self ∘ Subtype.val) x at hc
        change ((A (pick x)).critIdx x).1 = 1 ∨ ((A (pick x)).critIdx x).1 = 4 at hb
        rw [he] at hc hb
        obtain ⟨i,hi⟩ := hCover x ⟨hc,hb⟩
        exact hex ⟨i,hKW i hi⟩
    omega
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S C K hK hlf
    g Y idx R hR hgsm (fun x hx => (hOut' x hx).1) hBounds hMorse hCritFin
    hIdx hSelf hnn hpos
    (hspread g Y hgsm hBounds hnn (fun i x hx => ⟨hF_W i x hx,hX_W i x hx⟩) hXOut)
  let T' := built.1.1
  obtain ⟨_,hW,hr',hF',hX',hi',_⟩ := built.2
  have hFout (z : CappedCylinder U)
      (hz : ∀ i, z ∉ (Subtype.val : M → CappedCylinder U) '' K i) :
      T'.F_self z = S.F_self z := by
    by_cases hzi : z ∈ CappedInterior U
    · rw [show T'.F_self z = g ⟨z,hzi⟩ from congrFun hF' ⟨z,hzi⟩]
      exact (hOut' ⟨z,hzi⟩ (fun i hi => hz i ⟨⟨z,hzi⟩,hi,rfl⟩)).1
    · rw [cappedInterior_eq_compl_ends] at hzi
      have he : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := not_not.mp hzi
      rcases he with ⟨x,rfl⟩|⟨u,rfl⟩
      · rw [T'.F_self_bot,S.F_self_bot]
      · rw [T'.F_self_top,S.F_self_top]
  let C' := boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C T' K hK hlf hr' hFout
  refine ⟨T',C',hW,hr',?_,?_,?_⟩
  · intro x hx
    rw [hF'] at hx
    rw [hi']
    exact hPureB x hx
  · intro x hx
    rw [hF'] at hx
    rw [hi',show T'.F_self x.1 = g x from congrFun hF' x]
    exact hSameB x hx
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
    change tangentSpaceCastModel (𝓘(ℝ,Euc5)) x (T'.X_self.toFun x) = _
    rw [hX',hXOut x hno]
    exact hVert x hxC

#print axioms close6_glue_compact_trades

/-- For the special case of flow-isolated supports, the uniform spread
certificate follows from the original field and a common support diameter. -/
theorem close6_glue_compact_trades_of_no_crossing
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (hNo : W2No05 S) (hSame : W2SameLevel S)
    {ι : Type} (K W : ι → Set (CappedInterior U))
    (T : ι → BoundedSpreadMorseStructure5D hU D eU δ)
    (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (hWo : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i)
    (hDisj : Pairwise (Disjoint on W))
    (hr : ∀ i, (T i).r_sm = S.r_sm)
    (hOut : ∀ i x, x ∉ K i →
      (T i).F_self x.1 = S.F_self x.1 ∧ (T i).X_self.toFun x = S.X_self.toFun x)
    (hNoT : ∀ i, W2No05 (T i))
    (hSameT : ∀ i, W2SameLevel (T i))
    (hPure : ∀ i x, x ∈ W i → ¬ Close6Bad (T i) x)
    (hCover : ∀ x, Close6Bad S x → ∃ i, x ∈ K i)
    (d : ℝ) (hd : 0 ≤ d)
    (hdiam : ∀ i x y, x ∈ K i → y ∈ K i → |S.r_sm y.1-S.r_sm x.1| ≤ d)
    (hNoCross : ∀ i j, i ≠ j → ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve S.X_self γ a b → γ a ∈ K i → γ b ∈ K j → False) :
    ∃ (T' : BoundedSpreadMorseStructure5D hU D eU δ)
      (C' : BoundedSpreadBoundaryCollar5D T'),
      T'.Wctrl = S.Wctrl ∧ T'.r_sm = S.r_sm ∧
      W2Pure23 T' ∧ W2SameLevel T' ∧
      (W2CollarVertical5D C → W2CollarVertical5D C') := by
  have hlf_int : LocallyFinite K := by
    intro x
    obtain ⟨V,hV,hfin⟩ := hlf x.1
    refine ⟨Subtype.val ⁻¹' V,continuous_subtype_val.continuousAt hV,hfin.subset ?_⟩
    rintro i ⟨y,hyK,hyV⟩
    exact ⟨y.1,⟨y,hyK,rfl⟩,hyV⟩
  have hdisjK : Pairwise (fun i j => Disjoint (K i) (K j)) :=
    fun i j hij => (hDisj hij).mono (hKW i) (hKW j)
  refine close6_glue_compact_trades S C hNo hSame K W T hK hlf hWo hKW hDisj hr hOut
    hNoT hSameT hPure hCover (d+2*S.R_spread) (by linarith [S.R_spread_pos]) ?_
  intro g Y _ _ _ _ hYout
  exact w2_spread_of_no_crossing_supports (fun x : CappedInterior U => S.r_sm x.1)
    hd S.R_spread_pos.le S.X_self_spread K hK hlf_int hdisjK hdiam hYout hNoCross

#print axioms close6_glue_compact_trades_of_no_crossing

/-- Height scheduling controls the assembled field even when the full
function edits are not separated by height. Only the subsets where each
local field actually differs from the source field must be assigned to
the scheduled radial blocks. -/
theorem close6_glue_compact_trades_of_scheduled_field_edits
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (hNo : W2No05 S) (hSame : W2SameLevel S)
    {ι : Type} (K W : ι → Set (CappedInterior U))
    (T : ι → BoundedSpreadMorseStructure5D hU D eU δ)
    (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (hWo : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i)
    (hDisj : Pairwise (Disjoint on W))
    (hr : ∀ i, (T i).r_sm = S.r_sm)
    (hOut : ∀ i x, x ∉ K i →
      (T i).F_self x.1 = S.F_self x.1 ∧ (T i).X_self.toFun x = S.X_self.toFun x)
    (hNoT : ∀ i, W2No05 (T i))
    (hSameT : ∀ i, W2SameLevel (T i))
    (hPure : ∀ i x, x ∈ W i → ¬ Close6Bad (T i) x)
    (hCover : ∀ x, Close6Bad S x → ∃ i, x ∈ K i)
    (N : ℕ) (c : ℕ → ℝ) (hc : Monotone c)
    (hc0 : c 0 ≤ -(1/2:ℝ)) (hc1 : (11/2:ℝ) ≤ c (N+1))
    (L : ℝ) (hL : 0 ≤ L)
    (G : ℕ → ℕ → Set (CappedInterior U)) (A B : ℕ → ℕ → ℝ)
    (hAB : ∀ j m, A j m ≤ B j m)
    (hwidth : ∀ j m, B j m-A j m ≤ L)
    (hgap : ∀ j m, B j m+S.R_spread < A j (m+1))
    (hG : ∀ j m x, x ∈ G j m → A j m < S.r_sm x.1 ∧ S.r_sm x.1 < B j m)
    (hedit : ∀ i x, x ∈ K i →
      (T i).X_self.toFun x ≠ S.X_self.toFun x →
      ∀ j < N+1, c j ≤ (T i).F_self x.1 → (T i).F_self x.1 ≤ c (j+1) →
        ∃ m, x ∈ G j m) :
    ∃ (T' : BoundedSpreadMorseStructure5D hU D eU δ)
      (C' : BoundedSpreadBoundaryCollar5D T'),
      T'.Wctrl = S.Wctrl ∧ T'.r_sm = S.r_sm ∧
      W2Pure23 T' ∧ W2SameLevel T' ∧
      (W2CollarVertical5D C → W2CollarVertical5D C') := by
  have hR : 0 < (N+1:ℝ)*(L+2*S.R_spread) :=
    mul_pos (by positivity) (by linarith [S.R_spread_pos])
  refine close6_glue_compact_trades S C hNo hSame K W T hK hlf hWo hKW hDisj hr hOut
    hNoT hSameT hPure hCover ((N+1:ℝ)*(L+2*S.R_spread)) hR ?_
  intro g Y hgs hgb hY hPatch hYout
  refine w2_spread_of_height_scheduled_gap_blocks
    (S.r_sm_continuous.comp continuous_subtype_val) hgs S.R_spread_pos.le hL hY
    S.X_self_spread N c hc
    (fun x => ⟨hc0.trans (hgb x).1.le,(hgb x).2.le.trans hc1⟩)
    G A B hAB hwidth hgap hG ?_
  intro j hj x hlow hhigh hout
  by_cases h : ∃ i, x ∈ K i
  · obtain ⟨i,hi⟩ := h
    have hP := hPatch i x (hKW i hi)
    rw [hP.2]
    by_contra hne
    obtain ⟨m,hm⟩ := hedit i x hi hne j hj
      (hlow.trans_eq hP.1) (hP.1.symm.le.trans hhigh)
    exact hout m hm
  · exact hYout x (fun i hi => h ⟨i,hi⟩)

#print axioms close6_glue_compact_trades_of_scheduled_field_edits
end Poincare4DModern.Outer
