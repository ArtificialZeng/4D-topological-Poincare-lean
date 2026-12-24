import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2CriticalReordering5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Sequentially composed compact Morse edits with no new critical points.
The support family is locally finite in the capped cylinder. Taking the
locally eventually constant limit keeps the wall signs, critical indices,
and radial control, regardless of the number of edits in each compact region. -/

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

/-- The limit of a compactly and locally finitely edited sequence with
monotonically decreasing critical sets retains every fixed wall sign.
Its critical set is exactly the intersection of the stage critical sets. -/
theorem exists_w2_wallTrapped_decreasing_critical_limit
    (S : ℕ → WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D (S 0))
    (K : ℕ → Set (CappedInterior U))
    (hK : ∀ n, IsCompact (K n))
    (hlf : LocallyFinite (fun n => (Subtype.val : CappedInterior U → CappedCylinder U) '' K n))
    (hW : ∀ n, (S n).Wctrl = (S 0).Wctrl)
    (hr : ∀ n, (S n).r_sm = (S 0).r_sm)
    (hcut : ∀ n, (S n).slabCut = (S 0).slabCut)
    (hwall : ∀ n, (S n).δ_wall = (S 0).δ_wall)
    (hidx : ∀ n, (S n).critIdx = (S 0).critIdx)
    (hDistinct : ∀ n, W2LocalDistinctCriticalHeights5D (S n))
    (hF : ∀ n x, x ∉ K n → (S (n+1)).F_self x.1 = (S n).F_self x.1)
    (hX : ∀ n x, x ∉ K n → (S (n+1)).X_self.toFun x = (S n).X_self.toFun x)
    (hdecr : ∀ (n : ℕ) (x : CappedInterior U), IsCriticalPt 5 ((S (n+1)).F_self ∘ Subtype.val) x →
      IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = (S 0).Wctrl ∧ T.r_sm = (S 0).r_sm ∧ T.slabCut = (S 0).slabCut ∧
      T.δ_wall = (S 0).δ_wall ∧ T.critIdx = (S 0).critIdx ∧
      W2LocalDistinctCriticalHeights5D T ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        ∀ n, IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) ∧
      (∀ x, (∀ n, x ∉ K n) → T.F_self x.1 = (S 0).F_self x.1 ∧
        T.X_self.toFun x = (S 0).X_self.toFun x) := by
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
  have hmono (x : M) : ∀ m n : ℕ, m ≤ n → IsCriticalPt 5 (F n) x → IsCriticalPt 5 (F m) x := by
    intro m n hmn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simpa
    | succ d ih =>
      intro hc
      exact ih (by omega) (hdecr (m+d) x hc)
  have hcrit (x : M) : IsCriticalPt 5 g x ↔ ∀ n, IsCriticalPt 5 (F n) x := by
    obtain ⟨N,V,hV,hxV,hG⟩ := hloc x
    have he (n : ℕ) (hn : N ≤ n) : g =ᶠ[𝓝 x] F n :=
      Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG n hn y hy).1
    constructor
    · intro hx n
      have hc := (isCriticalPt_congr_of_eventuallyEq (he (max n N) (le_max_right _ _))).mp hx
      exact hmono x n (max n N) (le_max_left _ _) hc
    · intro hx
      exact (isCriticalPt_congr_of_eventuallyEq (he N le_rfl)).mpr (hx N)
  have hOut (x : M) (hx : ∀ n, x ∉ K n) : g x = F 0 x ∧ Y.toFun x = (X 0).toFun x := by
    obtain ⟨N,V,hV,hxV,hG⟩ := hloc x
    have hh : ∀ n, F n x = F 0 x ∧ (X n).toFun x = (X 0).toFun x := by
      intro n
      induction n with
      | zero => exact ⟨rfl,rfl⟩
      | succ n ih => exact ⟨(hF n x (hx n)).trans ih.1,(hX n x (hx n)).trans ih.2⟩
    exact ⟨(hG N le_rfl x hxV).1.trans (hh N).1,(hG N le_rfl x hxV).2.trans (hh N).2⟩
  have hgBounds (x : M) : -(1/2:ℝ) < g x ∧ g x < 11/2 := by
    obtain ⟨N,V,hV,hxV,hG⟩ := hloc x
    rw [(hG N le_rfl x hxV).1]
    exact (S N).F_self_int_bounds x
  have hfin (k : ℕ) : {x : M | IsCriticalPt 5 g x ∧ (S 0).r_sm x.1 ≤ (S 0).slabCut k}.Finite :=
    ((S 0).crit_in_sublevel_finite k).subset fun x hx => ⟨(hcrit x).mp hx.1 0,hx.2⟩
  have hnw (x : M) (hx : IsCriticalPt 5 g x) := (S 0).crit_no_wall x ((hcrit x).mp hx 0)
  have hidxUnique (x : M) (hx : IsCriticalPt 5 g x)
      (k : ℕ) (hk : k ≤ 5) (φ : OpenPartialHomeomorph M Euc5)
      (hxs : x ∈ φ.source) (hx0 : φ x = 0)
      (hφ : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ φ.source)
      (hφs : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ.symm φ.target)
      (hq : ∀ y ∈ φ.target, g (φ.symm y) = g x + morseQuad k 5 y) :
      k = ((S 0).critIdx x).1 := by
    obtain ⟨N,V,hV,hxV,hG⟩ := hloc x
    let V' := φ.source ∩ V
    have hV' : IsOpen V' := φ.open_source.inter hV
    let φ' := φ.restrOpen V' hV'
    have hsrc : φ'.source = V' := Set.inter_eq_right.mpr Set.inter_subset_left
    rw [← hidx N]
    refine (S N).critIdx_unique x ((hcrit x).mp hx N) k hk φ'
      (by rw [hsrc];exact ⟨hxs,hxV⟩) hx0
      (hφ.mono (by rw [hsrc];exact Set.inter_subset_left))
      (hφs.mono fun _ hy => hy.1) (fun y hy => ?_)
    have hyV := φ'.map_target hy
    rw [hsrc] at hyV
    change F N (φ.symm y) = F N x + morseQuad k 5 y
    rw [← (hG N le_rfl (φ.symm y) hyV.2).1,← (hG N le_rfl x hxV).1]
    exact hq y hy.1
  have hself (x : M) (hx : IsCriticalPt 5 g x) :
      g x ∈ Set.Ioo ((((S 0).critIdx x).1:ℝ)-1/4) ((((S 0).critIdx x).1:ℝ)+1/4) := by
    obtain ⟨N,V,hV,hxV,hG⟩ := hloc x
    rw [(hG N le_rfl x hxV).1,←hidx N]
    exact (S N).self_indexed x ((hcrit x).mp hx N)
  have hLie (x : M) : ∃ (n : ℕ), Y.lieDeriv g x = (X n).lieDeriv (F n) x ∧
      Y.toFun x = (X n).toFun x := by
    obtain ⟨N,V,hV,hxV,hG⟩ := hloc x
    have he : g =ᶠ[𝓝 x] F N := Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG N le_rfl y hy).1
    have hY := (hG N le_rfl x hxV).2
    refine ⟨N,?_,hY⟩
    unfold SmoothVectorField.lieDeriv
    rw [hY,mfderivReal_congr_of_eventuallyEq he]
  have hYnn (x : M) : 0 ≤ Y.lieDeriv g x := by
    obtain ⟨n,hEq,_⟩ := hLie x
    rw [hEq]
    exact (S n).X_self_nn x
  have hYpos (x : M) : 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := by
    obtain ⟨N,V,hV,hxV,hG⟩ := hloc x
    have he : g =ᶠ[𝓝 x] F N := Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG N le_rfl y hy).1
    have hY := (hG N le_rfl x hxV).2
    have hLieEq : Y.lieDeriv g x = (X N).lieDeriv (F N) x := by
      unfold SmoothVectorField.lieDeriv
      rw [hY,mfderivReal_congr_of_eventuallyEq he]
    rw [hLieEq,isCriticalPt_congr_of_eventuallyEq he]
    exact (S N).X_self_pos x
  have hwallEq (x : M) : ∃ n : ℕ, Y.lieDeriv ((S 0).r_sm ∘ Subtype.val) x =
      (S n).X_self.lieDeriv ((S n).r_sm ∘ Subtype.val) x := by
    obtain ⟨n,_,hY⟩ := hLie x
    refine ⟨n,?_⟩
    unfold SmoothVectorField.lieDeriv
    rw [hr n,hY]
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
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d (S 0) C K hK hlf g Y (S 0).critIdx
    hgsm (fun x hx => (hOut x hx).1) hgBounds hgM hfin hnw hidxUnique hself hYnn hYpos hWalls
  let T := built.1.1
  let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_,hW',hr',hc',hw',hFg,hXY,hi'⟩ := built.2
  have hDistinct' : W2LocalDistinctCriticalHeights5D T := by
    intro m x hx y hy heq
    obtain ⟨Nx,Vx,hVx,hxV,hGx⟩ := hloc x
    obtain ⟨Ny,Vy,hVy,hyV,hGy⟩ := hloc y
    let N := max Nx Ny
    have hxg : g x = F N x := (hGx N (le_max_left _ _) x hxV).1
    have hyg : g y = F N y := (hGy N (le_max_right _ _) y hyV).1
    have hxc : IsCriticalPt 5 g x := by rw [← hFg]; exact hx.1
    have hyc : IsCriticalPt 5 g y := by rw [← hFg]; exact hy.1
    have hxb : x ∈ slabB5 (S N).r_sm (S N).slabCut m := by
      have hh : x ∈ slabB5 T.r_sm T.slabCut m := hx.2
      have hrT : T.r_sm = (S 0).r_sm := hr'
      have hcT : T.slabCut = (S 0).slabCut := hc'
      rw [hrT,hcT] at hh
      rw [hr N,hcut N]
      exact hh
    have hyb : y ∈ slabB5 (S N).r_sm (S N).slabCut m := by
      have hh : y ∈ slabB5 T.r_sm T.slabCut m := hy.2
      have hrT : T.r_sm = (S 0).r_sm := hr'
      have hcT : T.slabCut = (S 0).slabCut := hc'
      rw [hrT,hcT] at hh
      rw [hr N,hcut N]
      exact hh
    apply hDistinct N m ⟨(hcrit x).mp hxc N,hxb⟩ ⟨(hcrit y).mp hyc N,hyb⟩
    change F N x = F N y
    rw [←hxg,←hyg,←hFg]
    exact heq
  refine ⟨T,C',hW',hr',hc',hw',hi',hDistinct',?_,?_⟩
  · intro x
    rw [hFg]
    exact hcrit x
  · intro x hx
    have hEg : T.F_self x.1 = g x := congrFun hFg x
    rw [hEg,hXY]
    exact hOut x hx

#print axioms exists_w2_wallTrapped_decreasing_critical_limit
end Poincare4DModern.Outer
