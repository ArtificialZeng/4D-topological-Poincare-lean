import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActiveWhitneyReciprocalClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Dynamic reciprocal clearance for the actual active Whitney core
against ONLY the other currently pending selected Whitney cores. The
support avoids the current edited core family and closed protected
guide neighborhoods, not merely their initial maps. The renewed full
normal framing is narrowed away from the protected obstacle and
preserves both foreign-pair and current-sheet triple exclusion. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}

namespace Stage3SelectedMixedWhitneyFamily
variable (T : Stage3SelectedMixedWhitneyFamily D δW)

theorem exists_pending_active_whitney_clearance
    {δ' : ControlRadius} (Vcur : Stage2BalancedDETData P δ') (L : Set D.κ)
    (k : D.κ) (hk : k ∈ L)
    (hWW : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q)
    (hOrigClear : ∀ l ∈ L, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore Vcur.F₁ Vcur.G₁ a)
    (hTriple : ∀ k l j, k ≠ l → k ≠ j → l ≠ j →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      (T.framed k).wCore p ≠ (T.framed j).wCore u)
    {Q_clear : Set M}
    (hQclosed : IsClosed Q_clear) (hQdisj : Disjoint (T.coreCarrier k) Q_clear)
    (hBdryFG : T.collar k '' parabLensBdry4D ⊆ stage3CoreUnion Vcur) :
    ∃ (C : Set M) (φ : SmoothDiffeo4D M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) (T.radius k) (φ ∘ T.collar k)),
      IsCompact C ∧ C ⊆ T.carrier k ∧
      Disjoint C (stage3CoreUnion Vcur ∪ Q_clear) ∧
      (∀ x, x ∉ C → φ x = x) ∧
      W.wCore = φ ∘ (T.framed k).wCore ∧
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ T.carrier k ∧
      Disjoint (W.Ψ_W '' Metric.thickening W.r_W parabLens4D) Q_clear ∧
      Set.InjOn (φ ∘ T.collar k) (Metric.thickening (T.radius k) parabLensBdry4D) ∧
      (∀ s t : ℝ, |s| ≤ 1+W.r_top/8 → |t| ≤ W.r_top/8 →
        (φ ∘ T.collar k) (parabSheetF (WithLp.toLp 2 ![s,t])) =
          T.collar k (parabSheetF (WithLp.toLp 2 ![s,t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1+W.r_top/8 → |t| ≤ W.r_top/8 →
        (φ ∘ T.collar k) (parabSheetG (WithLp.toLp 2 ![t,s])) =
          T.collar k (parabSheetG (WithLp.toLp 2 ![t,s]))) ∧
      (∀ p ∈ parabLens2D, ∀ a : SheetDom ι,
        W.wCore p = sheetCore Vcur.F₁ Vcur.G₁ a ↔
        (T.framed k).wCore p = sheetCore Vcur.F₁ Vcur.G₁ a) ∧
      (∀ p ∈ parabLens2D, (T.framed k).wCore p ∈ stage3CoreUnion Vcur →
        W.wCore =ᶠ[𝓝 p] (T.framed k).wCore) ∧
      (∀ l ∈ L, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        IsManifoldTransverseAt 4 W.wCore (T.framed l).wCore p q) ∧
      (∀ l ∈ L, k ≠ l → ∀ p ∈ parabLens2D, W.wCore p ∉ T.selfDPImage l) ∧
      (∀ l ∈ L, k ≠ l → ∀ q ∈ parabLens2D, (T.framed l).wCore q ∉ φ '' T.selfDPImage k) ∧
      (∀ l ∈ L, ∀ j ∈ L, k ≠ l → k ≠ j → l ≠ j →
        ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
        W.wCore p = (T.framed l).wCore q → W.wCore p ≠ (T.framed j).wCore u) ∧
      (∀ l ∈ L, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        W.wCore p = (T.framed l).wCore q →
        ∀ a : SheetDom ι, W.wCore p ≠ sheetCore Vcur.F₁ Vcur.G₁ a) := by
  classical
  let J : Set D.κ := {l | l ∈ L ∧ l ≠ k ∧ (T.coreCarrier l ∩ T.carrier k).Nonempty}
  have hJ : J.Finite :=
    (T.coreCarrier_locallyFinite.finite_nonempty_inter_compact (T.carrier_compact k)).subset
      (fun l hl => hl.2.2)
  letI : Fintype J := hJ.fintype
  let B := Fintype.card J
  let e : Fin B ≃ J := (Fintype.equivFin J).symm
  let β (j : Fin B) := (T.framed (e j).1).wCore
  have hforeign (j : Fin B) : (e j).1 ≠ k := (e j).2.2.1
  choose U hU hLU hsm using (fun j : Fin B => (T.framed (e j).1).exists_open_smooth_core)
  let P_stationary := ⋃ l ∈ J, T.selfDPImage l
  have hPs : P_stationary.Finite := hJ.biUnion (fun l _ => T.selfDPImage_finite l)
  let P_moving := T.selfDPImage k
  have hPm : P_moving.Finite := T.selfDPImage_finite k
  have hPm_sub : P_moving ⊆ (T.framed k).wCore '' parabLens2D := by
    intro x hx
    obtain ⟨p,hp,he⟩ := (T.mem_coreCarrier_iff k x).mp (T.selfDPImage_sub_coreCarrier k hx)
    exact ⟨p,hp,he⟩
  let Ipair : Set (D.κ × D.κ) := {a | a.1 ∈ J ∧ a.2 ∈ J ∧ a.1 ≠ a.2}
  have hIpair : Ipair.Finite := (hJ.prod hJ).subset (fun p hp => ⟨hp.1,hp.2.1⟩)
  let PairPts := ⋃ a ∈ Ipair, T.coreCarrier a.1 ∩ T.coreCarrier a.2
  have hPairPts : PairPts.Finite := hIpair.biUnion (fun a ha => T.coreCarrier_inter_finite hWW ha.2.2)
  let Ω := interior (T.carrier k) ∩ (stage3CoreUnion Vcur ∪ Q_clear ∪ PairPts)ᶜ
  have hΩ : IsOpen Ω := isOpen_interior.inter
    (((stage3CoreUnion_closed Vcur).union hQclosed).union hPairPts.isClosed).isOpen_compl
  have hΩsub (p : Euc 2) (hp : p ∈ parabLens2D)
      (l : D.κ) (hlL : l ∈ L) (hl : l ≠ k) (q : Euc 2) (hq : q ∈ parabLens2D)
      (he : (T.framed k).wCore p = (T.framed l).wCore q) :
      (T.framed k).wCore p ∈ Ω := by
    refine ⟨(T.framed k).core_mem_interior_compactCarrier p hp,?_⟩
    have ho : (T.framed k).wCore p ∉ stage3CoreUnion Vcur := by
      intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      rcases hi with ⟨x,hx⟩ | ⟨u,hx⟩
      · exact hOrigClear l hlL hl.symm p hp q hq he (Sum.inl (i,x)) hx.symm
      · exact hOrigClear l hlL hl.symm p hp q hq he (Sum.inr (i,u)) hx.symm
    have hc : (T.framed k).wCore p ∉ Q_clear :=
      Set.disjoint_left.mp hQdisj (T.wCore_mem_coreCarrier k p hp)
    have hpair : (T.framed k).wCore p ∉ PairPts := by
      intro hx
      obtain ⟨⟨l',j'⟩,hI,hM⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨u,hu,he₁⟩ := (T.mem_coreCarrier_iff l' _).mp hM.1
      obtain ⟨v,hv,he₂⟩ := (T.mem_coreCarrier_iff j' _).mp hM.2
      exact hTriple k l' j' hI.1.2.1.symm hI.2.1.2.1.symm hI.2.2
        p hp u hu v hv he₁.symm he₂.symm
    intro hx
    rcases hx with (hx|hx)|hx
    · exact ho hx
    · exact hc hx
    · exact hpair hx
  have hαin (p : Euc 2) (hp : p ∈ parabLens2D)
      (hP : (T.framed k).wCore p ∈ P_stationary) :
      (T.framed k).wCore p ∈ Ω := by
    obtain ⟨l,hl,hs⟩ := Set.mem_iUnion₂.mp hP
    have hs' := T.selfDPImage_sub_coreCarrier l hs
    obtain ⟨q,hq,he⟩ := (T.mem_coreCarrier_iff l _).mp hs'
    exact hΩsub p hp l hl.1 hl.2.1 q hq he.symm
  have hβin (j : Fin B) (q : Euc 2) (hq : q ∈ parabLens2D)
      (hP : β j q ∈ P_moving) : β j q ∈ Ω := by
    obtain ⟨p,hp,he⟩ := hPm_sub hP
    rw [← he]
    exact hΩsub p hp (e j).1 (e j).2.1 (hforeign j) q hq he
  obtain ⟨V,hV,hLV,hVsm⟩ := (T.framed k).exists_open_smooth_core
  obtain ⟨C,φ,hCc,hCΩ,hfix,htr,hAvoidS,hAvoidM⟩ :=
    stage3_exists_reciprocal_point_clearance
      (α := (T.framed k).wCore) (KA := parabLens2D)
      isCompact_parabLens2D hV hLV hVsm
      (β := β) (KB := fun _ => parabLens2D)
      (fun _ => isCompact_parabLens2D) hU hLU hsm
      (fun j p hp q hq => hWW k (e j).1 (hforeign j).symm p hp q hq)
      hPs hPm hPm_sub hΩ hαin hβin
  have hCcarrier : C ⊆ T.carrier k := fun x hx => interior_subset (hCΩ hx).1
  have hCK : Disjoint C (K ∪ ⋃ i, Set.range (P.boundary i).map) :=
    (T.carrier_avoids k).mono_left hCcarrier
  have hCclear : Disjoint C (stage3CoreUnion Vcur ∪ Q_clear) := by
    exact Set.disjoint_left.mpr fun x hx hy => (hCΩ hx).2 (Or.inl hy)
  have hBdryC : parabLensBdry4D ⊆ Metric.thickening (T.radius k) parabLensBdry4D ∩
      (T.collar k) ⁻¹' Cᶜ := by
    intro z hz
    refine ⟨Metric.self_subset_thickening (T.radius_pos k) _ hz,?_⟩
    exact Set.disjoint_left.mp (hCclear.mono_right Set.subset_union_left).symm
      (hBdryFG ⟨z,hz,rfl⟩)
  have hOpen : IsOpen (Metric.thickening (T.radius k) parabLensBdry4D ∩
      (T.collar k) ⁻¹' Cᶜ) :=
    (T.collar_smooth k).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hCc.isClosed.isOpen_compl
  obtain ⟨a,ha,hAsub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hOpen hBdryC
  let UQ := Metric.thickening (T.framed k).r_W parabLens4D ∩ (T.framed k).Ψ_W ⁻¹' Q_clearᶜ
  have hUQ : IsOpen UQ := (T.framed k).contMDiffOn_Ψ.continuousOn.isOpen_inter_preimage
    Metric.isOpen_thickening hQclosed.isOpen_compl
  have hLensUQ : parabLens4D ⊆ UQ := by
    intro z hz
    refine ⟨Metric.self_subset_thickening (T.framed k).hrW_pos _ hz,?_⟩
    exact Set.disjoint_left.mp hQdisj ⟨z,hz,rfl⟩
  obtain ⟨b,hb,hbsub⟩ := isCompact_parabLens4D.exists_thickening_subset_open hUQ hLensUQ
  let w₀ := min ((T.framed k).r_W/2) (min (a/2) (b/2))
  have hw₀ : 0 < w₀ := lt_min (half_pos (T.framed k).hrW_pos) (lt_min (half_pos ha) (half_pos hb))
  have hw₀le : w₀ ≤ (T.framed k).r_W :=
    (min_le_left _ _).trans (half_le_self (T.framed k).hrW_pos.le)
  have hw₀a : w₀ ≤ a := ((min_le_right _ _).trans (min_le_left _ _)).trans (half_le_self ha.le)
  have hw₀b : w₀ ≤ b := ((min_le_right _ _).trans (min_le_right _ _)).trans (half_le_self hb.le)
  let W₀ := (T.framed k).narrow w₀ hw₀ hw₀le
  have hW₀sub : W₀.Ψ_W '' Metric.thickening W₀.r_W parabLens4D ⊆ T.carrier k :=
    ((T.framed k).narrow_image_sub_closed _ _ _).trans
      (Set.image_mono (Metric.cthickening_mono (min_le_left _ _) _))
  have hW₀avoid : Disjoint (W₀.Ψ_W '' Metric.thickening W₀.r_W parabLens4D) Q_clear := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hQ
    exact (hbsub (Metric.thickening_mono hw₀b _ hz)).2 hQ
  let W := W₀.postcompose_supported φ hfix hCcarrier hCK (T.carrier_small k) hW₀sub
  have hWsub : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ T.carrier k :=
    W₀.postcompose_supported_image_sub φ hfix hCcarrier hCK (T.carrier_small k) hW₀sub
  have hWavoid : Disjoint (W.Ψ_W '' Metric.thickening W.r_W parabLens4D) Q_clear := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hQ
    change φ (W₀.Ψ_W z) ∈ Q_clear at hQ
    rcases φ.pointwise_support hfix (W₀.Ψ_W z) with he | hC
    · exact Set.disjoint_left.mp hW₀avoid ⟨z,hz,rfl⟩ (by rw [← he]; exact hQ)
    · exact Set.disjoint_left.mp hCclear hC.2 (Or.inr hQ)
  have hWcore : W.wCore = φ ∘ (T.framed k).wCore := rfl
  have hWcoremem (p : Euc 2) (hp : p ∈ parabLens2D) : W.wCore p ∈ T.carrier k :=
    hWsub ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hp⟩,rfl⟩
  have hφPm (x : M) (hx : x ∈ φ '' T.selfDPImage k) : x ∈ T.carrier k := by
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨p,hp,he⟩ := hPm_sub hy
    have h : W.wCore p = φ y := by rw [hWcore]; exact congrArg φ he
    rw [← h]
    exact hWcoremem p hp
  have hrtop_le : W.r_top ≤ a := W.hrtop_le.trans hw₀a
  have hrtop_lt : W.r_top < 1 := by linarith [W.hrtop_lt,W.hlam_lt]
  refine ⟨C,φ,W,hCc,hCcarrier,hCclear,hfix,hWcore,hWsub,hWavoid,
    (fun x hx y hy he => T.collar_inj k hx hy (φ.injective he)),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t hs ht
    exact hfix _ (hAsub (Metric.thickening_mono hrtop_le _
      (stage3_parabSheetF_mem_bdryThickening W.hrtop_pos hrtop_lt s t hs ht))).2
  · intro t s hs ht
    exact hfix _ (hAsub (Metric.thickening_mono hrtop_le _
      (stage3_parabSheetG_mem_bdryThickening W.hrtop_pos hrtop_lt t s hs ht))).2
  · intro p hp a'
    have ha' : sheetCore Vcur.F₁ Vcur.G₁ a' ∈ stage3CoreUnion Vcur := by
      rcases a' with ⟨i,x⟩ | ⟨i,u⟩
      · exact Set.mem_iUnion.mpr ⟨i,Or.inl ⟨x,rfl⟩⟩
      · exact Set.mem_iUnion.mpr ⟨i,Or.inr ⟨u,rfl⟩⟩
    have hφ : φ (sheetCore Vcur.F₁ Vcur.G₁ a') = sheetCore Vcur.F₁ Vcur.G₁ a' :=
      hfix _ (fun hx => Set.disjoint_left.mp hCclear hx (Or.inl ha'))
    rw [hWcore]
    change φ ((T.framed k).wCore p) = sheetCore Vcur.F₁ Vcur.G₁ a' ↔ _
    constructor
    · intro he
      exact φ.injective (he.trans hφ.symm)
    · intro he
      rw [he,hφ]
  · intro p hp hOrig
    rw [hWcore]
    have hpC : (T.framed k).wCore p ∉ C :=
      fun hx => Set.disjoint_left.mp hCclear hx (Or.inl hOrig)
    have hpre : {u : Euc 2 | (T.framed k).wCore u ∉ C} ∈ 𝓝 p :=
      (hVsm.continuousOn.continuousAt (hV.mem_nhds (hLV hp))).preimage_mem_nhds
        (hCc.isClosed.isOpen_compl.mem_nhds hpC)
    filter_upwards [hpre] with u hu
    exact hfix _ hu
  · intro l hlL hne p hp q hq he
    have hMem : W.wCore p ∈ T.coreCarrier l := by rw [he]; exact T.wCore_mem_coreCarrier l q hq
    have hl : l ∈ J := ⟨hlL,hne.symm,⟨W.wCore p,hMem,hWcoremem p hp⟩⟩
    let j := e.symm ⟨l,hl⟩
    have heq : (e j).1 = l := congrArg Subtype.val (e.apply_symm_apply ⟨l,hl⟩)
    have ht := htr j p hp q hq
    change IsManifoldTransverseAt 4 (φ ∘ (T.framed k).wCore) ((T.framed (e j).1).wCore) p q at ht
    rw [heq,← hWcore] at ht
    exact ht he
  · intro l hlL hne p hp he
    have hl : l ∈ J := ⟨hlL,hne.symm,⟨W.wCore p,T.selfDPImage_sub_coreCarrier l he,hWcoremem p hp⟩⟩
    exact hAvoidS p hp (Set.mem_iUnion₂.mpr ⟨l,hl,he⟩)
  · intro l hlL hne q hq he
    have hl : l ∈ J := ⟨hlL,hne.symm,⟨(T.framed l).wCore q,
      T.wCore_mem_coreCarrier l q hq,hφPm _ he⟩⟩
    let j := e.symm ⟨l,hl⟩
    have heq : (e j).1 = l := congrArg Subtype.val (e.apply_symm_apply ⟨l,hl⟩)
    have ht := hAvoidM j q hq
    change (T.framed (e j).1).wCore q ∉ φ '' P_moving at ht
    rw [heq] at ht
    exact ht he

  · intro l hlL j hjL hkl hkj hlj p hp q hq u hu he he'
    have hM : W.wCore p ∈ T.carrier k := hWcoremem p hp
    have hlC : W.wCore p ∈ T.coreCarrier l := by rw [he]; exact T.wCore_mem_coreCarrier l q hq
    have hjC : W.wCore p ∈ T.coreCarrier j := by rw [he']; exact T.wCore_mem_coreCarrier j u hu
    have hlJ : l ∈ J := ⟨hlL,hkl.symm,⟨_,hlC,hM⟩⟩
    have hjJ : j ∈ J := ⟨hjL,hkj.symm,⟨_,hjC,hM⟩⟩
    have hPair : W.wCore p ∈ PairPts := Set.mem_iUnion₂.mpr ⟨(l,j),⟨hlJ,hjJ,hlj⟩,hlC,hjC⟩
    have hφ : φ (W.wCore p) = W.wCore p := hfix _ (fun hC => (hCΩ hC).2 (Or.inr hPair))
    have hcore_eq : φ ((T.framed k).wCore p) = W.wCore p :=
      congrArg (fun f : Euc 2 → M => f p) hWcore.symm
    have hOld : (T.framed k).wCore p = W.wCore p := φ.injective (hcore_eq.trans hφ.symm)
    exact hTriple k l j hkl hkj hlj p hp q hq u hu (hOld.trans he) (hOld.trans he')
  · intro l hlL hne p hp q hq he a' he'
    have ha' : sheetCore Vcur.F₁ Vcur.G₁ a' ∈ stage3CoreUnion Vcur := by
      rcases a' with ⟨i,x⟩ | ⟨i,u⟩
      · exact Set.mem_iUnion.mpr ⟨i,Or.inl ⟨x,rfl⟩⟩
      · exact Set.mem_iUnion.mpr ⟨i,Or.inr ⟨u,rfl⟩⟩
    have hφ : φ (sheetCore Vcur.F₁ Vcur.G₁ a') = sheetCore Vcur.F₁ Vcur.G₁ a' :=
      hfix _ (fun hx => Set.disjoint_left.mp hCclear hx (Or.inl ha'))
    have hcore_eq : φ ((T.framed k).wCore p) = W.wCore p :=
      congrArg (fun f : Euc 2 → M => f p) hWcore.symm
    have hOld : (T.framed k).wCore p = sheetCore Vcur.F₁ Vcur.G₁ a' :=
      φ.injective (hcore_eq.trans (he'.trans hφ.symm))
    exact hOrigClear l hlL hne p hp q hq (hOld.trans (he'.symm.trans he)) a' hOld

end Stage3SelectedMixedWhitneyFamily
#print axioms Stage3SelectedMixedWhitneyFamily.exists_pending_active_whitney_clearance
end Poincare4DModern.Core
