import OriginalBoundaryCompatibleNeatFamily
import ActualEnlargedTailConnectivity
import ActualRelativeHandleFootCorner
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualFootCornerFrontier
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily OriginalCollaredNeatTubeFamily BoundaryCompatibleNeatFamily
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart ActualEnlargedTailConnectivity
  RetainedClosedComponents NeatTubeAmbientChart
variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]
variable {f : M → ℝ} {a : ℝ} {n : ℕ} {D : Set M}
  {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
  {T : ∀ i, RegularArcTube D (p i) (q i)}
  {B : TransverseTubeFamily f a D p q γ V T}
  {g : X → ℝ} {ι : M → X}
  {C : RetainedTubeFamily B {x : M | ι x ∈ retained {y : X | a ≤ g y}}}

open ActualRelativeHandleFootCorner

/-- The initial closed model corner: the retained old side `t ≤ 0` together
with the new tube normal disk `‖v‖ ≤ r`. -/
def modelInitial (r : ℝ) : Set ArcParameters :=
  {w : ArcParameters | w.1 ≤ 0 ∨ ‖w.2‖ ≤ r}

/-- The terminal closed model corner: the retained old side `1 ≤ t` together
with the new tube normal disk `‖v‖ ≤ r`. -/
def modelTerminal (r : ℝ) : Set ArcParameters :=
  {w : ArcParameters | 1 ≤ w.1 ∨ ‖w.2‖ ≤ r}

/-- The exact two-face boundary of the initial model. -/
def modelInitialFrontier (r : ℝ) : Set ArcParameters :=
  {w : ArcParameters | (w.1 = 0 ∧ r ≤ ‖w.2‖) ∨ (0 ≤ w.1 ∧ ‖w.2‖ = r)}

/-- The exact two-face boundary of the terminal model. -/
def modelTerminalFrontier (r : ℝ) : Set ArcParameters :=
  {w : ArcParameters | (w.1 = 1 ∧ r ≤ ‖w.2‖) ∨ (w.1 ≤ 1 ∧ ‖w.2‖ = r)}

/-- Frontier is local on an open set: if two sets agree on an open neighbourhood
of `w`, then `w` is on one frontier iff it is on the other. -/
private theorem frontier_congr_of_open {U S T : Set ArcParameters} (hU : IsOpen U)
    (h : ∀ w ∈ U, w ∈ S ↔ w ∈ T) {w : ArcParameters} (hw : w ∈ U) :
    w ∈ frontier S ↔ w ∈ frontier T := by
  have hcl : ∀ (S T : Set ArcParameters), (∀ x ∈ U, x ∈ S ↔ x ∈ T) →
      (w ∈ closure S ↔ w ∈ closure T) := by
    intro S T hST
    rw [mem_closure_iff, mem_closure_iff]
    constructor
    · intro hc o ho hwo
      rcases hc (o ∩ U) (ho.inter hU) ⟨hwo, hw⟩ with ⟨x, ⟨hxo, hxU⟩, hxS⟩
      exact ⟨x, hxo, (hST x hxU).mp hxS⟩
    · intro hc o ho hwo
      rcases hc (o ∩ U) (ho.inter hU) ⟨hwo, hw⟩ with ⟨x, ⟨hxo, hxU⟩, hxT⟩
      exact ⟨x, hxo, (hST x hxU).mpr hxT⟩
  rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure]
  exact and_congr (hcl S T h)
    (hcl Sᶜ Tᶜ (fun x hx => by
      simpa only [mem_compl_iff] using not_congr (h x hx)))

/-- The closure of the exterior of a positive-radius closed normal ball is the
closed exterior. -/
private theorem closure_norm_gt {r : ℝ} (hr : 0 < r) :
    closure {v : Fin 3 → ℝ | r < ‖v‖} = {v : Fin 3 → ℝ | r ≤ ‖v‖} := by
  apply subset_antisymm
  · intro v hv
    by_contra hlt
    have hlt' : ‖v‖ < r := not_le.mp hlt
    have hpos : 0 < r - ‖v‖ := sub_pos.mpr hlt'
    obtain ⟨u, hu, hdu⟩ := (Metric.mem_closure_iff.mp hv) (r - ‖v‖) hpos
    have hdu' : dist u v < r - ‖v‖ := by simpa [dist_comm] using hdu
    have hbound : ‖u‖ ≤ ‖v‖ + dist u v := by
      calc
        ‖u‖ = ‖v + (u - v)‖ := by rw [show v + (u - v) = u by abel]
        _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
        _ = ‖v‖ + dist u v := by rw [dist_eq_norm]
    have hu' : r < ‖u‖ := hu
    have : ‖u‖ < r := by linarith
    exact (lt_asymm hu' this)
  · intro v hv
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hr hv
    let δ : ℝ := ε / (2 * ‖v‖)
    have hδpos : 0 < δ := div_pos hε (mul_pos (by norm_num) hvpos)
    refine ⟨(1 + δ) • v, ?_, ?_⟩
    · have hnorm : ‖(1 + δ) • v‖ = (1 + δ) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      change r < ‖(1 + δ) • v‖
      rw [hnorm]
      have hvr : r ≤ ‖v‖ := hv
      nlinarith [hvr, mul_pos hδpos hvpos]
    · rw [dist_eq_norm]
      have hsub : v - (1 + δ) • v = (-δ) • v := by
        rw [add_smul, one_smul, neg_smul]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδpos]
      have hδv : δ * ‖v‖ = ε / 2 := by
        dsimp [δ]
        field_simp [ne_of_gt hvpos]
      rw [hδv]
      linarith

/-- Local chart transport: on an open parameter set where membership in the
actual physical set is exactly the model membership, an ambient point is on
the actual frontier iff its parameter is on the model frontier. -/
theorem frontier_transport
    (A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞)
    (S : Set M) (S0 U : Set ArcParameters)
    (hU : IsOpen U) (hUsource : U ⊆ A.source)
    (hmem : ∀ w ∈ U, A w ∈ S ↔ w ∈ S0)
    {w : ArcParameters} (hw : w ∈ U) :
    A w ∈ frontier S ↔ w ∈ frontier S0 := by
  let e := A.toOpenPartialHomeomorph
  have hwsrc : w ∈ e.source := by simpa [e] using hUsource hw
  have hfun : ∀ x, e x = A x := fun x => rfl
  have hlocal : w ∈ frontier (e ⁻¹' S) ↔ w ∈ frontier S0 := by
    refine frontier_congr_of_open hU ?_ hw
    intro x hx
    rw [mem_preimage, hfun x]
    exact hmem x hx
  have hpre : w ∈ e ⁻¹' frontier S ↔ w ∈ frontier (e ⁻¹' S) := by
    have h := congrArg (fun T : Set ArcParameters => w ∈ T) (e.preimage_frontier S)
    simpa [hwsrc] using h
  have hmemfront : A w ∈ frontier S ↔ w ∈ e ⁻¹' frontier S := by
    rw [mem_preimage, hfun w]
  exact hmemfront.trans (hpre.trans hlocal)

/-- The exact frontier of the initial closed model corner. -/
theorem frontier_modelInitial (r : ℝ) (hr : 0 < r) :
    frontier (modelInitial r) = modelInitialFrontier r := by
  have hclosed : IsClosed (modelInitial r) := by
    have h1 : IsClosed {w : ArcParameters | w.1 ≤ 0} :=
      isClosed_Iic.preimage continuous_fst
    have h2 : IsClosed {w : ArcParameters | ‖w.2‖ ≤ r} :=
      (isClosed_le continuous_norm continuous_const).preimage continuous_snd
    exact h1.union h2
  have hcompl : (modelInitial r)ᶜ =
      {w : ArcParameters | 0 < w.1} ∩ {w : ArcParameters | r < ‖w.2‖} := by
    ext w
    simp [modelInitial, not_le]
  have hclosure_compl : closure ((modelInitial r)ᶜ) =
      {w : ArcParameters | 0 ≤ w.1} ∩ {w : ArcParameters | r ≤ ‖w.2‖} := by
    have hprod : {w : ArcParameters | 0 < w.1} ∩ {w : ArcParameters | r < ‖w.2‖} =
        {t : ℝ | 0 < t} ×ˢ {v : Fin 3 → ℝ | r < ‖v‖} := by
      ext w
      simp [mem_prod]
    rw [hcompl, hprod, closure_prod_eq]
    change closure (Set.Ioi (0 : ℝ)) ×ˢ closure {v : Fin 3 → ℝ | r < ‖v‖} =
      {w : ArcParameters | 0 ≤ w.1} ∩ {w : ArcParameters | r ≤ ‖w.2‖}
    rw [closure_Ioi, closure_norm_gt hr]
    ext w
    simp [mem_prod]
  rw [frontier_eq_closure_inter_closure, hclosed.closure_eq, hclosure_compl]
  ext w
  simp only [mem_inter_iff, mem_setOf_eq, modelInitial, modelInitialFrontier]
  constructor
  · rintro ⟨hinit, h0, hrv⟩
    rcases hinit with ht | hv
    · exact Or.inl ⟨le_antisymm ht h0, hrv⟩
    · exact Or.inr ⟨h0, le_antisymm hv hrv⟩
  · rintro (⟨ht, hrv⟩ | ⟨h0, hv⟩)
    · exact ⟨Or.inl ht.le, ht.ge, hrv⟩
    · exact ⟨Or.inr hv.le, h0, hv.ge⟩

/-- The exact frontier of the terminal closed model corner. -/
theorem frontier_modelTerminal (r : ℝ) (hr : 0 < r) :
    frontier (modelTerminal r) = modelTerminalFrontier r := by
  have hclosed : IsClosed (modelTerminal r) := by
    have h1 : IsClosed {w : ArcParameters | 1 ≤ w.1} :=
      isClosed_Ici.preimage continuous_fst
    have h2 : IsClosed {w : ArcParameters | ‖w.2‖ ≤ r} :=
      (isClosed_le continuous_norm continuous_const).preimage continuous_snd
    exact h1.union h2
  have hcompl : (modelTerminal r)ᶜ =
      {w : ArcParameters | w.1 < 1} ∩ {w : ArcParameters | r < ‖w.2‖} := by
    ext w
    simp [modelTerminal, not_le]
  have hclosure_compl : closure ((modelTerminal r)ᶜ) =
      {w : ArcParameters | w.1 ≤ 1} ∩ {w : ArcParameters | r ≤ ‖w.2‖} := by
    have hprod : {w : ArcParameters | w.1 < 1} ∩ {w : ArcParameters | r < ‖w.2‖} =
        {t : ℝ | t < 1} ×ˢ {v : Fin 3 → ℝ | r < ‖v‖} := by
      ext w
      simp [mem_prod]
    rw [hcompl, hprod, closure_prod_eq]
    change closure (Set.Iio (1 : ℝ)) ×ˢ closure {v : Fin 3 → ℝ | r < ‖v‖} =
      {w : ArcParameters | w.1 ≤ 1} ∩ {w : ArcParameters | r ≤ ‖w.2‖}
    rw [closure_Iio, closure_norm_gt hr]
    ext w
    simp [mem_prod]
  rw [frontier_eq_closure_inter_closure, hclosed.closure_eq, hclosure_compl]
  ext w
  simp only [mem_inter_iff, mem_setOf_eq, modelTerminal, modelTerminalFrontier]
  constructor
  · rintro ⟨hterm, hle1, hrv⟩
    rcases hterm with h1 | hv
    · exact Or.inl ⟨le_antisymm hle1 h1, hrv⟩
    · exact Or.inr ⟨hle1, le_antisymm hv hrv⟩
  · rintro (⟨h1, hrv⟩ | ⟨hle1, hv⟩)
    · exact ⟨Or.inl (le_of_eq h1.symm), h1.le, hrv⟩
    · exact ⟨Or.inr hv.le, hle1, hv.ge⟩

/-- DS-137: the genuine local frontier at BOTH relative handle feet, in the
SAME actual chart and for the literal enlarged tail of the DS136 half-radius
family.  The two displayed faces are the actual relative-handle corner:
the retained flat old face `t = 0` (resp. `t = 1`) outside the new tube,
jointly with the new tube lateral sphere `‖v‖ = r` on the retained side. -/
theorem exists_actual_foot_corner_frontier (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
      (∀ (t : ℝ) (v : Fin 3 → ℝ),
        ‖v‖ < (parentTube F x).radius → |t| < ε →
        (t, v) ∈ (F.halfspaces x).chart.source ∧
        (F.halfspaces x).chart (t, v) ∈ D ∧
        ((F.halfspaces x).chart (t, v) ∈
            frontier (enlargedTail (halfFamily F)) ↔
          (t = 0 ∧ halfRadius F x ≤ ‖v‖) ∨
            (0 ≤ t ∧ ‖v‖ = halfRadius F x))) ∧
      (∀ (t : ℝ) (v : Fin 3 → ℝ),
        ‖v‖ < (parentTube F x).radius → |t - 1| < ε →
        (t, v) ∈ (F.halfspaces x).chart.source ∧
        (F.halfspaces x).chart (t, v) ∈ D ∧
        ((F.halfspaces x).chart (t, v) ∈
            frontier (enlargedTail (halfFamily F)) ↔
          (t = 1 ∧ halfRadius F x ≤ ‖v‖) ∨
            (t ≤ 1 ∧ ‖v‖ = halfRadius F x))) := by
  obtain ⟨ε0, hε0pos, hε0le, hmemI, hmemT, hsrcI, hsrcT⟩ :=
    ActualRelativeHandleFootCorner.exists_actual_foot_corner F x
  refine ⟨min ε0 (1 / 8), lt_min hε0pos (by norm_num), min_le_right _ _, ?_, ?_⟩
  · intro t v hv ht
    have hvle : ‖v‖ ≤ (parentTube F x).radius := le_of_lt hv
    have ht0 : |t| < ε0 := lt_of_lt_of_le ht (min_le_left _ _)
    have hsrc := hsrcI t v hvle ht0
    refine ⟨hsrc.1, hsrc.2, ?_⟩
    let U : Set ArcParameters :=
      {w | |w.1| < ε0 ∧ ‖w.2‖ < (parentTube F x).radius}
    have hU : IsOpen U := by
      have hUeq : U = {w : ArcParameters | |w.1| < ε0} ∩
          {w : ArcParameters | ‖w.2‖ < (parentTube F x).radius} := by
        ext w
        simp [U]
      rw [hUeq]
      exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hUsource : U ⊆ (F.halfspaces x).chart.source := by
      intro w hw
      simpa using (hsrcI w.1 w.2 (le_of_lt hw.2) hw.1).1
    have hUmem : ∀ w ∈ U,
        (F.halfspaces x).chart w ∈ enlargedTail (halfFamily F) ↔
          w ∈ modelInitial (halfRadius F x) := by
      intro w hw
      simpa [modelInitial] using hmemI w.1 w.2 (le_of_lt hw.2) hw.1
    have hw : (t, v) ∈ U := ⟨by simpa using ht0, hv⟩
    have htrans := frontier_transport (F.halfspaces x).chart
      (enlargedTail (halfFamily F)) (modelInitial (halfRadius F x)) U hU hUsource
      hUmem (w := (t, v)) hw
    rw [frontier_modelInitial (halfRadius F x) (halfRadius_pos F x)] at htrans
    simpa [modelInitialFrontier] using htrans
  · intro t v hv ht
    have hvle : ‖v‖ ≤ (parentTube F x).radius := le_of_lt hv
    have ht0 : |t - 1| < ε0 := lt_of_lt_of_le ht (min_le_left _ _)
    have hsrc := hsrcT t v hvle ht0
    refine ⟨hsrc.1, hsrc.2, ?_⟩
    let U : Set ArcParameters :=
      {w | |w.1 - 1| < ε0 ∧ ‖w.2‖ < (parentTube F x).radius}
    have hU : IsOpen U := by
      have hUeq : U = {w : ArcParameters | |w.1 - 1| < ε0} ∩
          {w : ArcParameters | ‖w.2‖ < (parentTube F x).radius} := by
        ext w
        simp [U]
      rw [hUeq]
      exact (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hUsource : U ⊆ (F.halfspaces x).chart.source := by
      intro w hw
      simpa using (hsrcT w.1 w.2 (le_of_lt hw.2) hw.1).1
    have hUmem : ∀ w ∈ U,
        (F.halfspaces x).chart w ∈ enlargedTail (halfFamily F) ↔
          w ∈ modelTerminal (halfRadius F x) := by
      intro w hw
      simpa [modelTerminal] using hmemT w.1 w.2 (le_of_lt hw.2) hw.1
    have hw : (t, v) ∈ U := ⟨by simpa using ht0, hv⟩
    have htrans := frontier_transport (F.halfspaces x).chart
      (enlargedTail (halfFamily F)) (modelTerminal (halfRadius F x)) U hU hUsource
      hUmem (w := (t, v)) hw
    rw [frontier_modelTerminal (halfRadius F x) (halfRadius_pos F x)] at htrans
    simpa [modelTerminalFrontier] using htrans

end Poincare4D.ActualFootCornerFrontier

#check @Poincare4D.ActualFootCornerFrontier.frontier_transport
#check @Poincare4D.ActualFootCornerFrontier.frontier_modelInitial
#check @frontier_eq_closure_inter_closure
#check @closure_sdiff_interior
#check @mem_closure_iff
#check @interior_maximal
#check @closure_compl
#check @closure_prod_eq
#check @closure_Ioi
#check @closure_Iio
#check @Set.mem_prod
#check @PartialDiffeomorph.toOpenPartialHomeomorph
#check @OpenPartialHomeomorph.isOpen_image_of_subset_source
#check @OpenPartialHomeomorph.isOpen_inter_preimage
#check @PartialDiffeomorph.toFun'_toOpenPartialHomeomorph
