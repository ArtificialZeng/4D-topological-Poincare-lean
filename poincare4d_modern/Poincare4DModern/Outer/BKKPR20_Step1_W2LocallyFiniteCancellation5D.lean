import Poincare4DModern.Outer.BKKPR20_Step1_W2ChamberCancellation5D

/-! Locally finite gluing of entire finite chamber cancellations. The
local critical sets can shrink by different finite amounts, with no
uniform bound on their cardinalities or the individual spread constants. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Gluing independent compact cancellations in disjoint chambers constructs
a smooth global Morse height and ascent field, retaining the germs of all
surviving critical points. The spread rule is allowed to depend only on
agreement off the original supports, e.g. from unchanged walls or gaps. -/
theorem w2_glue_locallyFinite_chamber_cancellations
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    {ι : Type*} (W K : ι → Set (CappedInterior U))
    (T : ι → BoundedSpreadMorseStructure5D hU D eU δ)
    (H : ∀ i, W2CompactCancellation5D S (T i) (K i))
    (hW : ∀ i, IsOpen (W i)) (hdisj : Pairwise (Disjoint on W))
    (hKW : ∀ i, K i ⊆ W i)
    (hlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    {R : ℝ} (hR : 0 < R)
    (hspread : ∀ Y : SmoothVectorField 5 (CappedInterior U),
      (∀ w, (∀ i, w ∉ K i) → Y.toFun w = S.X_self.toFun w) →
      ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
        IsPosCollinearCurve Y γ a b →
        |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ R) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.R_spread = R ∧ S'.critIdx = S.critIdx ∧
      (∀ i w, w ∈ W i →
        S'.F_self w.1 = (T i).F_self w.1 ∧ S'.X_self.toFun w = (T i).X_self.toFun w) ∧
      (∀ w, (∀ i, w ∉ K i) →
        S'.F_self w.1 = S.F_self w.1 ∧ S'.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ i w, w ∈ W i →
        (IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
          IsCriticalPt 5 ((T i).F_self ∘ Subtype.val) w)) ∧
      (∀ w, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧
        ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
          ∀ x ∈ V, S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w) := by
  classical
  let M := CappedInterior U
  let F : M → ℝ := S.F_self ∘ Subtype.val
  let Fᵢ : ι → M → ℝ := fun i => (T i).F_self ∘ Subtype.val
  let X := S.X_self
  let Xᵢ := fun i => (T i).X_self
  have hK_lf : LocallyFinite K := by
    intro w
    obtain ⟨V,hV,hf⟩ := hlf w.1
    have hpre : Subtype.val ⁻¹' V ∈ 𝓝 w := continuous_subtype_val.continuousAt hV
    refine ⟨Subtype.val ⁻¹' V,hpre,hf.subset ?_⟩
    rintro i ⟨z,hzK,hzV⟩
    exact ⟨z.1,⟨z,hzK,rfl⟩,hzV⟩
  have hK_closed : IsClosed (⋃ i, K i) := hK_lf.isClosed_iUnion fun i => (H i).compact.isClosed
  let g : M → ℝ := fun x => if hx : ∃ i, x ∈ W i then Fᵢ hx.choose x else F x
  let Yraw : ∀ x : M, TangentSpace (𝓘(ℝ,Euc5)) x := fun x =>
    if hx : ∃ i, x ∈ W i then (Xᵢ hx.choose).toFun x else X.toFun x
  have hF_W (i : ι) (x : M) (hx : x ∈ W i) : g x = Fᵢ i x := by
    have hex : ∃ j, x ∈ W j := ⟨i,hx⟩
    dsimp only [g]
    simp only [hex,↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hdisj hn) hex.choose_spec hx
    rw [heq]
  have hX_W (i : ι) (x : M) (hx : x ∈ W i) : Yraw x = (Xᵢ i).toFun x := by
    have hex : ∃ j, x ∈ W j := ⟨i,hx⟩
    dsimp only [Yraw]
    simp only [hex,↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hdisj hn) hex.choose_spec hx
    rw [heq]
  have hF_out (x : M) (hx : ∀ i, x ∉ K i) : g x = F x := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      rw [hF_W i x hxi]
      exact (H i).F_out x (hx i)
    · simp only [g,hex,↓reduceDIte]
  have hX_out (x : M) (hx : ∀ i, x ∉ K i) : Yraw x = X.toFun x := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      rw [hX_W i x hxi]
      exact (H i).X_out x (hx i)
    · simp only [Yraw,hex,↓reduceDIte]
  have hF_ev_W (i : ι) (x : M) (hx : x ∈ W i) : g =ᶠ[𝓝 x] Fᵢ i :=
    Filter.eventually_of_mem ((hW i).mem_nhds hx) fun z hz => hF_W i z hz
  have hF_ev_out (x : M) (hx : ∀ i, x ∉ K i) : g =ᶠ[𝓝 x] F :=
    Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds (by simp [hx])) fun z hz =>
      hF_out z (by simpa using hz)
  have hg_sm : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g := by
    intro x
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      exact ((T i).F_self_smooth_int x).congr_of_eventuallyEq (hF_ev_W i x hxi)
    · have hxK : ∀ i, x ∉ K i := fun i hi => hex ⟨i,hKW i hi⟩
      exact (S.F_self_smooth_int x).congr_of_eventuallyEq (hF_ev_out x hxK)
  have hX_chart : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M,
      ContDiffOn ℝ ∞ (chartVec e Yraw) e.target := by
    intro e he y hy
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm y
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W i) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW i)
      refine (((Xᵢ i).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy,hxi⟩] with z hz
      dsimp only [chartVec]
      rw [hX_W i (e.symm z) hz.2]
    · have hxK : ∀ i, x ∉ K i := fun i hi => hex ⟨i,hKW i hi⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (⋃ i, K i)ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hK_closed.isOpen_compl
      refine ((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy,by simpa using hxK⟩] with z hz
      dsimp only [chartVec]
      rw [hX_out (e.symm z) (by simpa using hz.2)]
  let Y : SmoothVectorField 5 M := ⟨Yraw,hX_chart⟩
  have hcrit_W (i : ι) (x : M) (hx : x ∈ W i) :
      IsCriticalPt 5 g x ↔ IsCriticalPt 5 (Fᵢ i) x :=
    isCriticalPt_congr_of_eventuallyEq (hF_ev_W i x hx)
  have hcrit_surv (x : M) (hx : IsCriticalPt 5 g x) :
      IsCriticalPt 5 F x ∧
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, g y = F y ∧ Y.toFun y = X.toFun y := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      obtain ⟨hxS,_,V,hV,hxV,hgerm⟩ := (H i).survives x ((hcrit_W i x hxi).mp hx)
      refine ⟨hxS,V∩W i,hV.inter (hW i),⟨hxV,hxi⟩,?_⟩
      intro y hy
      exact ⟨(hF_W i y hy.2).trans (hgerm y hy.1).1,(hX_W i y hy.2).trans (hgerm y hy.1).2⟩
    · have hxK : ∀ i, x ∉ K i := fun i hi => hex ⟨i,hKW i hi⟩
      refine ⟨(isCriticalPt_congr_of_eventuallyEq (hF_ev_out x hxK)).mp hx,
        (⋃ i, K i)ᶜ,hK_closed.isOpen_compl,by simpa using hxK,?_⟩
      intro y hy
      exact ⟨hF_out y (by simpa using hy),hX_out y (by simpa using hy)⟩
  have hg_morse : IsMorse 5 g := by
    intro x _ hx
    obtain ⟨hxc,V,hV,hxV,hgerm⟩ := hcrit_surv x hx
    have hev : g =ᶠ[𝓝 x] F := Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hgerm y hy).1
    exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr (S.F_self_isMorse x (Set.mem_univ x) hxc)
  have hcrit_fin (B : ℝ) :
      {w : M | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ B}.Finite :=
    (S.crit_in_sublevel_finite B).subset fun w hw => ⟨(hcrit_surv w hw.1).1,hw.2⟩
  have hidx : ∀ x : M, IsCriticalPt 5 g x →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph M Euc5),
        x ∈ φ'.source → φ' x = 0 →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g x + morseQuad k' 5 y) →
        k' = (S.critIdx x).1 := by
    intro x hx k' hk' φ' hx_src hφx hφ_sm hφs_sm hquad
    obtain ⟨hxc,V,hV,hxV,hgerm⟩ := hcrit_surv x hx
    let U_e : Set M := φ'.source ∩ V
    have hUe : IsOpen U_e := φ'.open_source.inter hV
    let φ'' := φ'.restrOpen U_e hUe
    have hsrc : φ''.source = U_e := Set.inter_eq_right.mpr Set.inter_subset_left
    refine S.critIdx_unique x hxc k' hk' φ'' (by rw [hsrc]; exact ⟨hx_src,hxV⟩) hφx
      (hφ_sm.mono (by rw [hsrc]; exact Set.inter_subset_left))
      (hφs_sm.mono fun _ hy => hy.1) (fun y hy => ?_)
    have hyV := φ''.map_target hy
    rw [hsrc] at hyV
    have h1 := (hgerm (φ'.symm y) hyV.2).1
    have h2 := (hgerm x hxV).1
    have h3 := hquad y hy.1
    change F (φ'.symm y) = F x + morseQuad k' 5 y
    linarith
  have hself (x : M) (hx : IsCriticalPt 5 g x) :
      g x ∈ Set.Ioo (((S.critIdx x).1 : ℝ) - 1/4) (((S.critIdx x).1 : ℝ) + 1/4) := by
    obtain ⟨hxc,V,_,hxV,hgerm⟩ := hcrit_surv x hx
    rw [(hgerm x hxV).1]
    exact S.self_indexed x hxc
  have hbounds (x : M) : -(1/2:ℝ) < g x ∧ g x < 11/2 := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      rw [hF_W i x hxi]
      exact (T i).F_self_int_bounds x
    · rw [hF_out x (fun i hi => hex ⟨i,hKW i hi⟩)]
      exact S.F_self_int_bounds x
  have hlie_W (i : ι) (x : M) (hx : x ∈ W i) :
      Y.lieDeriv g x = (Xᵢ i).lieDeriv (Fᵢ i) x := by
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 g x (Yraw x) = mfderivReal 5 (Fᵢ i) x ((Xᵢ i).toFun x)
    rw [hX_W i x hx,mfderivReal_congr_of_eventuallyEq (hF_ev_W i x hx)]
  have hlie_out (x : M) (hx : ∀ i, x ∉ K i) : Y.lieDeriv g x = X.lieDeriv F x := by
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 g x (Yraw x) = mfderivReal 5 F x (X.toFun x)
    rw [hX_out x hx,mfderivReal_congr_of_eventuallyEq (hF_ev_out x hx)]
  have hY_nn (x : M) : 0 ≤ Y.lieDeriv g x := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      rw [hlie_W i x hxi]
      exact (T i).X_self_nn x
    · rw [hlie_out x (fun i hi => hex ⟨i,hKW i hi⟩)]
      exact S.X_self_nn x
  have hY_pos (x : M) : 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := by
    by_cases hex : ∃ i, x ∈ W i
    · obtain ⟨i,hxi⟩ := hex
      rw [hlie_W i x hxi,hcrit_W i x hxi]
      exact (T i).X_self_pos x
    · have h := fun i hi => hex ⟨i,hKW i hi⟩
      rw [hlie_out x h,isCriticalPt_congr_of_eventuallyEq (hF_ev_out x h)]
      exact S.X_self_pos x
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S C K (fun i => (H i).compact) hlf
    g Y S.critIdx R hR hg_sm hF_out hbounds hg_morse hcrit_fin hidx hself hY_nn hY_pos
    (hspread Y hX_out)
  let S' := built.1.1
  let C' : BoundedSpreadBoundaryCollar5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_,hWc,hr,hg,hY,hi,hR'⟩ := built.2
  have hF_eq (w : M) : S'.F_self w.1 = g w := congrFun hg w
  refine ⟨S',C',hWc,hr,hR',hi,?_,?_,?_,?_,inter_subset_left,inter_subset_left,?_⟩
  · intro i w hw
    exact ⟨(hF_eq w).trans (hF_W i w hw),congrArg (fun V : SmoothVectorField 5 M => V.toFun w) hY |>.trans (hX_W i w hw)⟩
  · intro w hw
    exact ⟨(hF_eq w).trans (hF_out w hw),congrArg (fun V : SmoothVectorField 5 M => V.toFun w) hY |>.trans (hX_out w hw)⟩
  · intro i w hw
    rw [hg]
    exact hcrit_W i w hw
  · intro w hw
    rw [hg] at hw
    obtain ⟨hxc,V,hV,hwV,hgerm⟩ := hcrit_surv w hw
    refine ⟨hxc,V,hV,hwV,?_⟩
    intro x hx
    exact ⟨(hF_eq x).trans (hgerm x hx).1, congrArg (fun V : SmoothVectorField 5 M => V.toFun x) hY |>.trans (hgerm x hx).2⟩
  · intro w hw
    rw [hY]
    apply hX_out
    intro i hiK
    have hz : w.1 ∈ ⋃ j, (Subtype.val : CappedInterior U → CappedCylinder U) '' K j :=
      mem_iUnion.mpr ⟨i,⟨w,hiK,rfl⟩⟩
    rcases hw with h0 | h1
    · exact h0.2 hz
    · exact h1.2 hz

#print axioms w2_glue_locallyFinite_chamber_cancellations
end Poincare4DModern.Outer
