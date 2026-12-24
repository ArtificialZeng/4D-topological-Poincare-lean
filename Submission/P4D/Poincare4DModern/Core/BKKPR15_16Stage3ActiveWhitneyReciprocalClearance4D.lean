import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ReciprocalPointClearance4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ForeignWhitneyHits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Prepare one active Whitney disc for actual local moves: remove
coincidences with all foreign Whitney self-double-point images and
move every active self-double-point image off the foreign cores.
Only a compact support in its original fixed envelope is used.
Original sheet hits, guide curves, and intersections of two foreign
Whitney discs are left untouched.
-/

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

/-- The finite ambient image set of all self-double points of a
selected Whitney core. -/
def selfDPImage (k : D.κ) : Set M :=
  (fun pq : Euc 2 × Euc 2 => (T.framed k).wCore pq.1) ''
  {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
    (T.framed k).wCore pq.1 = (T.framed k).wCore pq.2}

theorem selfDPImage_finite (k : D.κ) : (T.selfDPImage k).Finite :=
  (T.framed k).core_finite_dp.image _

theorem selfDPImage_sub_coreCarrier (k : D.κ) : T.selfDPImage k ⊆ T.coreCarrier k := by
  rintro _ ⟨⟨p,q⟩,hh,rfl⟩
  exact T.wCore_mem_coreCarrier k p hh.1

theorem mem_coreCarrier_iff (k : D.κ) (x : M) :
    x ∈ T.coreCarrier k ↔ ∃ p ∈ parabLens2D, (T.framed k).wCore p = x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    let p : Euc 2 := WithLp.toLp 2 ![z 1,z 2]
    refine ⟨p,hz.2.2,?_⟩
    unfold FramedWhitneyDiscOnCollar4D.wCore
    congr 1
    ext i; fin_cases i <;> simp [p,hz.1,hz.2.1]
  · rintro ⟨p,hp,rfl⟩
    exact T.wCore_mem_coreCarrier k p hp

theorem coreCarrier_inter_finite
    (hWW : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q)
    {k l : D.κ} (hne : k ≠ l) : (T.coreCarrier k ∩ T.coreCarrier l).Finite := by
  obtain ⟨U,hU,hLU,hsm⟩ := (T.framed k).exists_open_smooth_core
  obtain ⟨V,hV,hLV,hsm'⟩ := (T.framed l).exists_open_smooth_core
  have hFin : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (T.framed k).wCore pq.1 = (T.framed l).wCore pq.2}.Finite :=
    finite_manifold_transverse_intersections (by norm_num : 2+2=4)
      isCompact_parabLens2D hU hLU hsm isCompact_parabLens2D hV hLV hsm'
      (hWW k l hne)
  refine (hFin.image (fun pq : Euc 2 × Euc 2 => (T.framed k).wCore pq.1)).subset ?_
  intro x hx
  obtain ⟨p,hp,he⟩ := (T.mem_coreCarrier_iff k x).mp hx.1
  obtain ⟨q,hq,he'⟩ := (T.mem_coreCarrier_iff l x).mp hx.2
  exact ⟨(p,q),⟨hp,hq,he.trans he'.symm⟩,he⟩

/-- Actual active Whitney normal geometry after reciprocal self-DP
clearance. The original selected normal width is first narrowed
to fit the fixed compact carrier. The compact ambient diffeomorphism
then postcomposes its exact map and collateral chart. -/
theorem exists_active_whitney_reciprocal_selfDP_clearance
    (hWW : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q)
    (hOrigClear : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (hTriple : ∀ k l j, k ≠ l → k ≠ j → l ≠ j →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      (T.framed k).wCore p ≠ (T.framed j).wCore u)
    (k : D.κ) {Q_clear : Set M}
    (hQclosed : IsClosed Q_clear) (hQdisj : Disjoint (T.coreCarrier k) Q_clear) :
    ∃ (C : Set M) (φ : SmoothDiffeo4D M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) (T.radius k) (φ ∘ T.collar k)),
      IsCompact C ∧ C ⊆ T.carrier k ∧
      Disjoint C (stage3CoreUnion S ∪ Q_clear) ∧
      (∀ x, x ∉ C → φ x = x) ∧
      W.wCore = φ ∘ (T.framed k).wCore ∧
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ T.carrier k ∧
      Set.InjOn (φ ∘ T.collar k) (Metric.thickening (T.radius k) parabLensBdry4D) ∧
      (∀ s t : ℝ, |s| ≤ 1+W.r_top/8 → |t| ≤ W.r_top/8 →
        (φ ∘ T.collar k) (parabSheetF (WithLp.toLp 2 ![s,t])) =
          T.collar k (parabSheetF (WithLp.toLp 2 ![s,t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1+W.r_top/8 → |t| ≤ W.r_top/8 →
        (φ ∘ T.collar k) (parabSheetG (WithLp.toLp 2 ![t,s])) =
          T.collar k (parabSheetG (WithLp.toLp 2 ![t,s]))) ∧
      (∀ p ∈ parabLens2D, ∀ a : SheetDom ι,
        W.wCore p = sheetCore S.F₁ S.G₁ a ↔
        (T.framed k).wCore p = sheetCore S.F₁ S.G₁ a) ∧
      (∀ p ∈ parabLens2D, (T.framed k).wCore p ∈ stage3CoreUnion S →
        W.wCore =ᶠ[𝓝 p] (T.framed k).wCore) ∧
      (∀ l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        IsManifoldTransverseAt 4 W.wCore (T.framed l).wCore p q) ∧
      (∀ l, k ≠ l → ∀ p ∈ parabLens2D, W.wCore p ∉ T.selfDPImage l) ∧
      (∀ l, k ≠ l → ∀ q ∈ parabLens2D, (T.framed l).wCore q ∉ φ '' T.selfDPImage k) := by
  classical
  let J : Set D.κ := {l | l ≠ k ∧ (T.coreCarrier l ∩ T.carrier k).Nonempty}
  have hJ : J.Finite :=
    (T.coreCarrier_locallyFinite.finite_nonempty_inter_compact (T.carrier_compact k)).subset
      (fun l hl => hl.2)
  letI : Fintype J := hJ.fintype
  let B := Fintype.card J
  let e : Fin B ≃ J := (Fintype.equivFin J).symm
  let β (j : Fin B) := (T.framed (e j).1).wCore
  have hforeign (j : Fin B) : (e j).1 ≠ k := (e j).2.1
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
  let Ω := interior (T.carrier k) ∩ (stage3CoreUnion S ∪ Q_clear ∪ PairPts)ᶜ
  have hΩ : IsOpen Ω := isOpen_interior.inter
    (((stage3CoreUnion_closed S).union hQclosed).union hPairPts.isClosed).isOpen_compl
  have hΩsub (p : Euc 2) (hp : p ∈ parabLens2D)
      (l : D.κ) (hl : l ≠ k) (q : Euc 2) (hq : q ∈ parabLens2D)
      (he : (T.framed k).wCore p = (T.framed l).wCore q) :
      (T.framed k).wCore p ∈ Ω := by
    refine ⟨(T.framed k).core_mem_interior_compactCarrier p hp,?_⟩
    have ho : (T.framed k).wCore p ∉ stage3CoreUnion S := by
      intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      rcases hi with ⟨x,hx⟩ | ⟨u,hx⟩
      · exact hOrigClear k l hl.symm p hp q hq he (Sum.inl (i,x)) hx.symm
      · exact hOrigClear k l hl.symm p hp q hq he (Sum.inr (i,u)) hx.symm
    have hc : (T.framed k).wCore p ∉ Q_clear :=
      Set.disjoint_left.mp hQdisj (T.wCore_mem_coreCarrier k p hp)
    have hpair : (T.framed k).wCore p ∉ PairPts := by
      intro hx
      obtain ⟨⟨l',j'⟩,hI,hM⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨u,hu,he₁⟩ := (T.mem_coreCarrier_iff l' _).mp hM.1
      obtain ⟨v,hv,he₂⟩ := (T.mem_coreCarrier_iff j' _).mp hM.2
      exact hTriple k l' j' hI.1.1.symm hI.2.1.1.symm hI.2.2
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
    exact hΩsub p hp l hl.1 q hq he.symm
  have hβin (j : Fin B) (q : Euc 2) (hq : q ∈ parabLens2D)
      (hP : β j q ∈ P_moving) : β j q ∈ Ω := by
    obtain ⟨p,hp,he⟩ := hPm_sub hP
    rw [← he]
    exact hΩsub p hp (e j).1 (hforeign j) q hq he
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
  have hCclear : Disjoint C (stage3CoreUnion S ∪ Q_clear) := by
    exact Set.disjoint_left.mpr fun x hx hy => (hCΩ hx).2 (Or.inl hy)
  have hBdryFG : T.collar k '' parabLensBdry4D ⊆ stage3CoreUnion S := by
    refine (D.collar_boundary_in_guide k (T.radius_pos k) (T.disc_eq k) (T.sphere_eq k)).trans ?_
    intro x hx
    rcases hx with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact Set.mem_iUnion.mpr ⟨(D.pair k).disc,Or.inl ⟨D.α k t,rfl⟩⟩
    · exact Set.mem_iUnion.mpr ⟨(D.pair k).sphere,Or.inr ⟨D.β k t,rfl⟩⟩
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
  let w₀ := min ((T.framed k).r_W/2) (a/2)
  have hw₀ : 0 < w₀ := lt_min (half_pos (T.framed k).hrW_pos) (half_pos ha)
  have hw₀le : w₀ ≤ (T.framed k).r_W :=
    (min_le_left _ _).trans (half_le_self (T.framed k).hrW_pos.le)
  have hw₀a : w₀ ≤ a := (min_le_right _ _).trans (half_le_self ha.le)
  let W₀ := (T.framed k).narrow w₀ hw₀ hw₀le
  have hW₀sub : W₀.Ψ_W '' Metric.thickening W₀.r_W parabLens4D ⊆ T.carrier k :=
    ((T.framed k).narrow_image_sub_closed _ _ _).trans
      (Set.image_mono (Metric.cthickening_mono (min_le_left _ _) _))
  let W := W₀.postcompose_supported φ hfix hCcarrier hCK (T.carrier_small k) hW₀sub
  have hWsub : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ T.carrier k :=
    W₀.postcompose_supported_image_sub φ hfix hCcarrier hCK (T.carrier_small k) hW₀sub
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
  refine ⟨C,φ,W,hCc,hCcarrier,hCclear,hfix,hWcore,hWsub,
    (fun x hx y hy he => T.collar_inj k hx hy (φ.injective he)),?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t hs ht
    exact hfix _ (hAsub (Metric.thickening_mono hrtop_le _
      (stage3_parabSheetF_mem_bdryThickening W.hrtop_pos hrtop_lt s t hs ht))).2
  · intro t s hs ht
    exact hfix _ (hAsub (Metric.thickening_mono hrtop_le _
      (stage3_parabSheetG_mem_bdryThickening W.hrtop_pos hrtop_lt t s hs ht))).2
  · intro p hp a'
    have ha' : sheetCore S.F₁ S.G₁ a' ∈ stage3CoreUnion S := by
      rcases a' with ⟨i,x⟩ | ⟨i,u⟩
      · exact Set.mem_iUnion.mpr ⟨i,Or.inl ⟨x,rfl⟩⟩
      · exact Set.mem_iUnion.mpr ⟨i,Or.inr ⟨u,rfl⟩⟩
    have hφ : φ (sheetCore S.F₁ S.G₁ a') = sheetCore S.F₁ S.G₁ a' :=
      hfix _ (fun hx => Set.disjoint_left.mp hCclear hx (Or.inl ha'))
    rw [hWcore]
    change φ ((T.framed k).wCore p) = sheetCore S.F₁ S.G₁ a' ↔ _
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
  · intro l hne p hp q hq he
    have hMem : W.wCore p ∈ T.coreCarrier l := by rw [he]; exact T.wCore_mem_coreCarrier l q hq
    have hl : l ∈ J := ⟨hne.symm,⟨W.wCore p,hMem,hWcoremem p hp⟩⟩
    let j := e.symm ⟨l,hl⟩
    have heq : (e j).1 = l := congrArg Subtype.val (e.apply_symm_apply ⟨l,hl⟩)
    have ht := htr j p hp q hq
    change IsManifoldTransverseAt 4 (φ ∘ (T.framed k).wCore) ((T.framed (e j).1).wCore) p q at ht
    rw [heq,← hWcore] at ht
    exact ht he
  · intro l hne p hp he
    have hl : l ∈ J := ⟨hne.symm,⟨W.wCore p,T.selfDPImage_sub_coreCarrier l he,hWcoremem p hp⟩⟩
    exact hAvoidS p hp (Set.mem_iUnion₂.mpr ⟨l,hl,he⟩)
  · intro l hne q hq he
    have hl : l ∈ J := ⟨hne.symm,⟨(T.framed l).wCore q,
      T.wCore_mem_coreCarrier l q hq,hφPm _ he⟩⟩
    let j := e.symm ⟨l,hl⟩
    have heq : (e j).1 = l := congrArg Subtype.val (e.apply_symm_apply ⟨l,hl⟩)
    have ht := hAvoidM j q hq
    change (T.framed (e j).1).wCore q ∉ φ '' P_moving at ht
    rw [heq] at ht
    exact ht he

end Stage3SelectedMixedWhitneyFamily

#print axioms Stage3SelectedMixedWhitneyFamily.exists_active_whitney_reciprocal_selfDP_clearance

end Poincare4DModern.Core
