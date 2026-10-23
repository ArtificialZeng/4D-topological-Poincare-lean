import ActualSmoothLevelTransport
import StandardPairModelTarget
import Poincare4D.Freedman.Proper.CappedBoundary
import AllStrataEndTrace
import CappedComparisonLocalFields
import DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-!
# CL-ACTUAL-PAIR-LOWER-BLOCK (LB-2): generic tools

Everything here is generic in the ORIGINAL `W = CappedCylinder U`. Nothing is assumed beyond the hypotheses.
- `hasInvarianceOfDomain_nativeModelSpace`: invariance of domain for the model vector space `ℝ⁴ × ℝ¹` of `W`, from
  DG's Brouwer-based `invariance_of_domain_isOpen_image_of_finrank_eq`.
- `isOpen_range_of_pt`: a continuous injection of an open subset of the 5-dimensional model `Pt` into `W` has open
  range.
- `level_eq_of_boundary_pullback`: if a point `y` of `{g ≤ ℓ}`, off the ends, is carried by a continuous injection of
  `{g ≤ ℓ}` into `{g ≤ s}` onto a point of the REGULAR level `s`, then `g y = ℓ`.
- `cut_face_level`: the attaching face of an interior cut cell lies on the cut level `c − δ`.
- `mem_topFace_iff`: `(H2 ∪ H3) ∩ slab = {t = 0, ‖a‖ ≤ 2, ‖c‖ ≤ 2}`.
- `exists_lower_collar`: the downward band-flow collar of a compact level piece charted onto the top face.
No regular-neighbourhood, collaring or transversality theorem is used.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualPairLowerBlockTools
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport
open Poincare4D.RegularLevelSmoothTransport Poincare4D.AllStrataCommonCut Poincare4D.ProperJointHandles
open Poincare4D.Geometric23Cancellation DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Invariance of domain for the model vector space `ℝ⁴ × ℝ¹` of the capped cylinder. It is finite-dimensional but
carries no inner-product instance, so DG's Brouwer instance does not apply directly. -/
instance hasInvarianceOfDomain_nativeModelSpace :
    HasInvarianceOfDomain (Euclidean4 × EuclideanSpace ℝ (Fin 1)) where
  invariance_of_domain {x s f} hCont hs hsub := by
    obtain ⟨a, ha1, ha2, ha3⟩ := _root_.mem_nhds_iff.mp hs
    exact _root_.mem_nhds_iff.mpr ⟨f '' a, image_mono ha1,
      invariance_of_domain_isOpen_image_of_finrank_eq rfl ha2 (hCont.mono (ha1.trans hsub))
        (f.injOn.mono (ha1.trans hsub)), mem_image_of_mem f ha3⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}

/-- A continuous injection of an open subset of the model `Pt = (ℝ² × ℝ²) × ℝ` into `W` has OPEN range. -/
theorem isOpen_range_of_pt {D : Set StandardPair.Pt} (hD : IsOpen D) (f : D → CappedCylinder (U:Set P))
    (hf : Continuous f) (hinj : Injective f) : IsOpen (range f) := by
  let e : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] StandardPair.Pt :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [StandardPair.Pt, StandardPair.Base, StandardPair.E2, Euclidean4, Module.finrank_prod])
  have hU : IsOpen (e ⁻¹' D) := hD.preimage e.continuous
  let h : (e ⁻¹' D) → CappedCylinder (U:Set P) := fun u => f ⟨e u, u.2⟩
  have hh : Continuous h := hf.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)
  have hi : Injective h := fun u v huv => Subtype.ext (e.injective (congrArg Subtype.val (hinj huv)))
  have hr : range h = range f := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      refine ⟨⟨e.symm d, by simp⟩, ?_⟩
      show f ⟨e (e.symm d), _⟩ = f d
      congr 1
      exact Subtype.ext (e.apply_symm_apply d)
  rw [← hr]
  exact isOpen_range_of_isOpen_of_continuous_injective nativeModel hU h hh hi

/-- **The level of a pulled-back regular-level point.** Let `y ∈ {g ≤ ℓ}` be off the ends, and let `Ξ` be a
continuous injection of `{g ≤ ℓ}` into `{g ≤ s}` sending `y` to a point of the level `s`, where `s` lies strictly
inside the window of a regular flow `B`. Then `y` lies on the TOP level `ℓ`.

Otherwise `y` has an open chart ball inside `{g < ℓ}`. By invariance of domain its image under `Ξ` is open in `W`,
so `Ξ y` has an open neighbourhood in `{g ≤ s}`. But `B.flow (Ξ y) (−t)` has `g = s + t > s` and tends to `Ξ y`. -/
theorem level_eq_of_boundary_pullback (hgc : Continuous g) {lo hi ℓ s : ℝ} (B : SmoothRegularFlow U g lo hi)
    (y : CappedCylinder (U:Set P)) (hy : g y ≤ ℓ)
    (hyE : y ∉ range (bottom (U:Set P)) ∪ range (top (U:Set P)))
    (Ξ : ({x | g x ≤ ℓ} : Set (CappedCylinder (U:Set P))) → CappedCylinder (U:Set P))
    (hΞc : Continuous Ξ) (hΞi : Injective Ξ) (hΞs : ∀ x, g (Ξ x) ≤ s) (hΞy : g (Ξ ⟨y, hy⟩) = s)
    (hs : s ∈ Icc lo hi) (hshi : s < hi) : g y = ℓ := by
  by_contra hne
  have hlt : g y < ℓ := lt_of_le_of_ne hy hne
  have hint : nativeModel.IsInteriorPoint y := by
    have hnb : y ∉ ((modelWithCornersSelf ℝ Euclidean4).prod (modelWithCornersEuclideanHalfSpace 1)).boundary
        (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hyE
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint y).mpr hnb
  rw [ModelWithCorners.isInteriorPoint_iff] at hint
  set e := extChartAt nativeModel y with he
  have hcs : ContinuousOn e.symm (interior e.target) :=
    (continuousOn_extChartAt_symm y).mono interior_subset
  let O : Set (Euclidean4 × EuclideanSpace ℝ (Fin 1)) := interior e.target ∩ e.symm ⁻¹' {x | g x < ℓ}
  have hO : IsOpen O := hcs.isOpen_inter_preimage isOpen_interior (isOpen_lt hgc continuous_const)
  let f : O → CappedCylinder (U:Set P) := fun u => Ξ ⟨e.symm u.1, show g (e.symm u.1) ≤ ℓ from le_of_lt u.2.2⟩
  have hfc : Continuous f :=
    hΞc.comp ((hcs.comp_continuous continuous_subtype_val (fun u => u.2.1)).subtype_mk _)
  have hfi : Injective f := by
    intro u v huv
    have h1 : e.symm u.1 = e.symm v.1 := congrArg Subtype.val (hΞi huv)
    have hu : u.1 ∈ e.symm.source := interior_subset u.2.1
    have hv : v.1 ∈ e.symm.source := interior_subset v.2.1
    exact Subtype.ext (e.symm.injOn hu hv h1)
  have hopen : IsOpen (range f) := isOpen_range_of_isOpen_of_continuous_injective nativeModel hO f hfc hfi
  have hyy : e.symm (e y) = y := extChartAt_to_inv y
  have hyO : e y ∈ O := ⟨hint, by show g (e.symm (e y)) < ℓ; rw [hyy]; exact hlt⟩
  have hmem : Ξ ⟨y, hy⟩ ∈ range f := ⟨⟨e y, hyO⟩, by
    show Ξ ⟨e.symm (e y), _⟩ = Ξ ⟨y, hy⟩
    congr 1
    exact Subtype.ext hyy⟩
  -- the flow line upward from `Ξ y`
  have hflow : Continuous (fun t : ℝ => B.flow (Ξ ⟨y, hy⟩) (-t)) :=
    B.smooth.continuous.comp (continuous_neg.prodMk continuous_const)
  have h0 : B.flow (Ξ ⟨y, hy⟩) (-0) = Ξ ⟨y, hy⟩ := by rw [neg_zero, B.zero]
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), B.flow (Ξ ⟨y, hy⟩) (-t) ∈ range f :=
    hflow.continuousAt.preimage_mem_nhds (by rw [h0]; exact hopen.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hm1 := min_le_left (ε / 2) (hi - s)
  have hm2 := min_le_right (ε / 2) (hi - s)
  have htpos : 0 < min (ε / 2) (hi - s) := lt_min (by linarith) (by linarith)
  have htε : dist (min (ε / 2) (hi - s)) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    linarith
  obtain ⟨u, hu⟩ := hball htε
  have hle : g (B.flow (Ξ ⟨y, hy⟩) (-min (ε / 2) (hi - s))) ≤ s := by
    rw [← hu]
    exact hΞs _
  have hval : g (B.flow (Ξ ⟨y, hy⟩) (-min (ε / 2) (hi - s))) = s + min (ε / 2) (hi - s) := by
    rw [B.value _ _ (by rw [hΞy]; exact hs) (by rw [hΞy]; constructor <;> linarith [hs.1]), hΞy]
    ring
  linarith

variable {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- **The attaching face of an interior cut cell lies on the cut level.** `cellMap_lower_iff` gives `≤`; points
`(r • x, y)` with `r < 1` are off the face, so above the cut, and tend to `(x, y)` as `r → 1`. -/
theorem cut_face_level (hgc : Continuous g) {F : JointFamily U g f₀ f₁ u v N} {c ε : ℝ} (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : cellSpace F c (.inl p)) (hq : onFace F c (.inl p) q) :
    g (T.cellMap (.inl p) q) = c - T.δ := by
  refine le_antisymm ((T.cellMap_lower_iff _ q).mpr hq) ?_
  have hq1 : ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖ = 1 := hq
  let r : ℝ → cellSpace F c (.inl p) := fun t =>
    (⟨(projIcc 0 1 zero_le_one t : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))), by
      rw [norm_smul, hq1, mul_one, Real.norm_eq_abs, abs_of_nonneg (projIcc 0 1 zero_le_one t).2.1]
      exact (projIcc 0 1 zero_le_one t).2.2⟩, q.2)
  have hrc : Continuous r :=
    Continuous.prodMk (((continuous_subtype_val.comp continuous_projIcc).smul continuous_const).subtype_mk _)
      continuous_const
  have hr1 : r 1 = q := by
    refine Prod.ext (Subtype.ext ?_) rfl
    simp only [r, projIcc_right, one_smul]
  have hlim : Tendsto (fun t => g (T.cellMap (.inl p) (r t))) (𝓝[<] 1) (𝓝 (g (T.cellMap (.inl p) q))) := by
    rw [← hr1]
    exact ((hgc.comp ((T.cellMap_embedding _).continuous.comp hrc)).tendsto 1).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  have hoff : ¬ onFace F c (.inl p) (r t) := by
    show ¬ ‖(projIcc 0 1 zero_le_one t : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖ = 1
    rw [projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩, norm_smul, hq1, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.ne
  exact (not_le.mp (fun h => hoff ((T.cellMap_lower_iff _ _).mp h))).le

/-- The top face of the model block. -/
theorem mem_topFace_iff (p : StandardPair.Pt) :
    p ∈ (StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base ↔
      p.2 = 0 ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2 := by
  simp only [StandardPair.H2, StandardPair.H3, slab, mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨h | h, _, h2⟩
    · have h0 : p.2 = 0 := le_antisymm h2 h.1
      rw [h0] at h
      exact ⟨h0, by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    · have h0 : p.2 = 0 := le_antisymm h2 h.1
      rw [h0] at h
      exact ⟨h0, by linarith [h.2.1], by linarith [h.2.2]⟩
  · rintro ⟨h0, ha, hc⟩
    refine ⟨?_, by rw [h0]; norm_num, by rw [h0]⟩
    rw [h0]
    by_cases h1 : 1 ≤ ‖p.1.1‖
    · exact Or.inl ⟨le_rfl, by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨le_rfl, by linarith, by linarith⟩

/-- **The lower collar.** A piece `K` of the level `ℓ`, off the ends and charted by `Gl` onto the top face, has the
literal downward `B`-collar `Zlow ≃ₜ BOX`, with `Ψlow (B.flow y τ) = (base of Gl y, −τ/εL)`. One formula `Φ`, on the
strip `{‖a‖, ‖c‖ ≤ 2, |t| ≤ 1}`, gives both the collar (on `BOX`, a compact domain, so `Φ` is a closed embedding) and
the frontier law (on the OPEN box, by invariance of domain). -/
theorem exists_lower_collar {lo hi ℓ εL : ℝ} (B : SmoothRegularFlow U g lo hi)
    (hε : 0 < εL) (hlo : lo = ℓ - εL) (hhi : hi = ℓ + εL)
    (K : Set (CappedCylinder (U:Set P))) (hK : ∀ y ∈ K, g y = ℓ)
    (hKe : ∀ y ∈ K, y ∉ range (bottom (U:Set P)) ∧ y ∉ range (top (U:Set P)))
    (Gl : K ≃ₜ ((StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base : Set StandardPair.Pt)) :
    ∃ (Zlow : Set (CappedCylinder (U:Set P)))
      (Ψlow : Zlow ≃ₜ ({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} :
        Set StandardPair.Pt)),
      Zlow ⊆ {x | g x ≤ ℓ} ∧ IsCompact Zlow ∧
      (∀ x ∈ Zlow, x ∉ range (bottom (U:Set P)) ∧ x ∉ range (top (U:Set P))) ∧
      (∀ x : Zlow, g x.val = ℓ + εL * (Ψlow x).val.2) ∧
      (∀ (y : CappedCylinder (U:Set P)) (hy : y ∈ K) (τ : ℝ), τ ∈ Icc 0 εL →
        ∃ h : B.flow y τ ∈ Zlow, (Ψlow ⟨_, h⟩).val = ((Gl ⟨y, hy⟩).val.1, -τ / εL)) ∧
      (∀ (y : CappedCylinder (U:Set P)) (hy : y ∈ K), ∃ h : y ∈ Zlow, (Ψlow ⟨y, h⟩).val = (Gl ⟨y, hy⟩).val) ∧
      ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧ ∀ x : CappedCylinder (U:Set P),
        (x ∈ O ∧ g x ≤ ℓ) ↔
          ∃ h : x ∈ Zlow, -1 < (Ψlow ⟨x, h⟩).val.2 ∧ ‖(Ψlow ⟨x, h⟩).val.1.1‖ < 2 ∧
            ‖(Ψlow ⟨x, h⟩).val.1.2‖ < 2 := by
  have hTF : ∀ q : ((StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base : Set StandardPair.Pt),
      q.val.2 = 0 ∧ ‖q.val.1.1‖ ≤ 2 ∧ ‖q.val.1.2‖ ≤ 2 := fun q => (mem_topFace_iff _).1 q.2
  -- ONE formula on the closed strip
  let S : Set StandardPair.Pt := {p | ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1}
  have hbase : ∀ p ∈ S, ((p.1, 0) : StandardPair.Pt) ∈ (StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base :=
    fun p hp => (mem_topFace_iff _).2 ⟨rfl, hp.1, hp.2.1⟩
  let Φ : S → CappedCylinder (U:Set P) := fun p => B.flow (Gl.symm ⟨(p.1.1, 0), hbase p.1 p.2⟩).val (-εL * p.1.2)
  have hΦc : Continuous Φ :=
    B.smooth.continuous.comp (Continuous.prodMk (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
      (continuous_subtype_val.comp (Gl.symm.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _))))
  have hΦg : ∀ p : S, g (Φ p) = ℓ + εL * p.1.2 := by
    intro p
    have hy : g (Gl.symm ⟨(p.1.1, 0), hbase p.1 p.2⟩).val = ℓ := hK _ (Gl.symm _).2
    have h1 := p.2.2.2.1
    have h2 := p.2.2.2.2
    show g (B.flow _ (-εL * p.1.2)) = _
    rw [B.value _ _ (by rw [hy, hlo, hhi]; constructor <;> linarith)
      (by rw [hy, hlo, hhi]; constructor <;> nlinarith), hy]
    ring
  have hback : ∀ (y : CappedCylinder (U:Set P)) (τ : ℝ), B.flow (B.flow y τ) (-τ) = y := fun y τ => by
    rw [← B.add, neg_add_cancel, B.zero]
  have hΦi : Injective Φ := by
    intro p p' h
    have ht : p.1.2 = p'.1.2 := by
      have := congrArg g h
      rw [hΦg, hΦg] at this
      exact mul_left_cancel₀ hε.ne' (by linarith)
    have hy : (Gl.symm ⟨(p.1.1, 0), hbase p.1 p.2⟩).val = (Gl.symm ⟨(p'.1.1, 0), hbase p'.1 p'.2⟩).val := by
      have := congrArg (fun x => B.flow x (-(-εL * p.1.2))) h
      simp only [Φ] at this
      rw [hback, ht, hback] at this
      exact this
    have hb := congrArg (fun z => z.val.1) (Gl.symm.injective (Subtype.ext hy))
    exact Subtype.ext (Prod.ext hb ht)
  -- the collar: `BOX` is compact, so `Φ` restricted to it is a closed embedding
  let BOX : Set StandardPair.Pt := {p | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2}
  have hBS : ∀ p ∈ BOX, p ∈ S := fun p hp => ⟨hp.2.1, hp.2.2, hp.1.1, hp.1.2.trans zero_le_one⟩
  have hBc : IsCompact BOX := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const)).inter
        ((isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
          (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_fst)) continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : StandardPair.Pt)) (r := 2)).subset ?_
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, abs_le]
      exact ⟨⟨hp.2.1, hp.2.2⟩, by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have : CompactSpace BOX := isCompact_iff_compactSpace.mp hBc
  let ΦB : BOX → CappedCylinder (U:Set P) := fun p => Φ ⟨p.1, hBS p.1 p.2⟩
  have hΦBc : Continuous ΦB := hΦc.comp ((continuous_subtype_val).subtype_mk _)
  have hΦBi : Injective ΦB := fun p p' h => Subtype.ext (congrArg (fun z : S => (z : StandardPair.Pt)) (hΦi h))
  have hemb := (hΦBc.isClosedEmbedding hΦBi).isEmbedding
  let Ψlow : range ΦB ≃ₜ BOX := hemb.toHomeomorph.symm
  have hΨ1 : ∀ x : range ΦB, ΦB (Ψlow x) = x.val := fun x => by
    rw [← hemb.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
  have hΨ2 : ∀ (p : BOX) (h : ΦB p ∈ range ΦB), Ψlow ⟨ΦB p, h⟩ = p := fun p h => hΦBi (hΨ1 _)
  have hsub : range ΦB ⊆ {x | g x ≤ ℓ} := by
    rintro x ⟨p, rfl⟩
    show g (Φ _) ≤ ℓ
    rw [hΦg]
    nlinarith [p.2.1.2]
  -- the open part: the SAME formula on the OPEN box, open by invariance of domain
  let D : Set StandardPair.Pt := {p | ‖p.1.1‖ < 2 ∧ ‖p.1.2‖ < 2 ∧ -1 < p.2 ∧ p.2 < 1}
  have hD : IsOpen D :=
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_fst)) continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
  have hDS : ∀ p ∈ D, p ∈ S := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  let ΦD : D → CappedCylinder (U:Set P) := fun p => Φ ⟨p.1, hDS p.1 p.2⟩
  have hΦDc : Continuous ΦD := hΦc.comp ((continuous_subtype_val).subtype_mk _)
  have hΦDi : Injective ΦD := fun p p' h => Subtype.ext (congrArg (fun z : S => (z : StandardPair.Pt)) (hΦi h))
  refine ⟨range ΦB, Ψlow, hsub, isCompact_range hΦBc, ?_, ?_, ?_, ?_, range ΦD,
    isOpen_range_of_pt hD ΦD hΦDc hΦDi, ?_⟩
  · rintro x ⟨p, rfl⟩
    have hy := hKe _ (Gl.symm ⟨(p.1.1, 0), hbase p.1 (hBS p.1 p.2)⟩).2
    exact ⟨fun h => hy.1 ((B.ends _ _).1.mp h), fun h => hy.2 ((B.ends _ _).2.mp h)⟩
  · intro x
    rw [← hΨ1 x]
    exact hΦg _
  · intro y hy τ hτ
    have hq := hTF (Gl ⟨y, hy⟩)
    have hpB : (((Gl ⟨y, hy⟩).val.1, -τ / εL) : StandardPair.Pt) ∈ BOX := by
      refine ⟨⟨?_, ?_⟩, hq.2.1, hq.2.2⟩
      · show -1 ≤ -τ / εL
        rw [le_div_iff₀ hε]
        linarith [hτ.2]
      · show -τ / εL ≤ 0
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.1]) hε.le
    have hGl : (⟨((Gl ⟨y, hy⟩).val.1, 0), hbase (((Gl ⟨y, hy⟩).val.1, -τ / εL)) (hBS _ hpB)⟩ :
        ((StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base : Set StandardPair.Pt)) = Gl ⟨y, hy⟩ :=
      Subtype.ext (Prod.ext rfl hq.1.symm)
    have hp : ΦB ⟨_, hpB⟩ = B.flow y τ := by
      show B.flow (Gl.symm ⟨((Gl ⟨y, hy⟩).val.1, 0), _⟩).val (-εL * (-τ / εL)) = _
      rw [hGl, Homeomorph.symm_apply_apply]
      congr 1
      field_simp
    refine ⟨⟨_, hp⟩, ?_⟩
    have e1 : (⟨B.flow y τ, ⟨_, hp⟩⟩ : range ΦB) = ⟨ΦB ⟨_, hpB⟩, ⟨_, rfl⟩⟩ := Subtype.ext hp.symm
    exact congrArg Subtype.val ((congrArg Ψlow e1).trans (hΨ2 _ _))
  · intro y hy
    have hq := hTF (Gl ⟨y, hy⟩)
    have hpB : (Gl ⟨y, hy⟩).val ∈ BOX := ⟨⟨by rw [hq.1]; norm_num, by rw [hq.1]⟩, hq.2.1, hq.2.2⟩
    have hGl : (⟨((Gl ⟨y, hy⟩).val.1, 0), hbase (Gl ⟨y, hy⟩).val (hBS _ hpB)⟩ :
        ((StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base : Set StandardPair.Pt)) = Gl ⟨y, hy⟩ :=
      Subtype.ext (Prod.ext rfl hq.1.symm)
    have hp : ΦB ⟨_, hpB⟩ = y := by
      show B.flow (Gl.symm ⟨((Gl ⟨y, hy⟩).val.1, 0), _⟩).val (-εL * (Gl ⟨y, hy⟩).val.2) = _
      rw [hGl, Homeomorph.symm_apply_apply, hq.1, mul_zero]
      exact B.zero y
    refine ⟨⟨_, hp⟩, ?_⟩
    have e1 : (⟨y, ⟨_, hp⟩⟩ : range ΦB) = ⟨ΦB ⟨_, hpB⟩, ⟨_, rfl⟩⟩ := Subtype.ext hp.symm
    exact congrArg Subtype.val ((congrArg Ψlow e1).trans (hΨ2 _ _))
  · intro x
    constructor
    · rintro ⟨⟨d, rfl⟩, hgx⟩
      have hd := d.2
      have ht : d.1.2 ≤ 0 := by
        have := hΦg ⟨d.1, hDS d.1 d.2⟩
        have h2 : g (ΦD d) ≤ ℓ := hgx
        change g (Φ ⟨d.1, hDS d.1 d.2⟩) ≤ ℓ at h2
        nlinarith
      have hpB : d.1 ∈ BOX := ⟨⟨hd.2.2.1.le, ht⟩, hd.1.le, hd.2.1.le⟩
      have hp : ΦB ⟨_, hpB⟩ = ΦD d := rfl
      refine ⟨⟨_, hp⟩, ?_⟩
      have e1 : (⟨ΦD d, ⟨_, hp⟩⟩ : range ΦB) = ⟨ΦB ⟨_, hpB⟩, ⟨_, rfl⟩⟩ := Subtype.ext hp.symm
      have e2 : (Ψlow ⟨ΦD d, ⟨_, hp⟩⟩).val = d.1 := congrArg Subtype.val ((congrArg Ψlow e1).trans (hΨ2 _ _))
      rw [e2]
      exact ⟨hd.2.2.1, hd.1, hd.2.1⟩
    · rintro ⟨h, h1, h2, h3⟩
      have hpD : (Ψlow ⟨x, h⟩).val ∈ D := ⟨h2, h3, h1, lt_of_le_of_lt (Ψlow ⟨x, h⟩).2.1.2 zero_lt_one⟩
      exact ⟨⟨⟨_, hpD⟩, hΨ1 ⟨x, h⟩⟩, hsub h⟩

end Poincare4D.ActualPairLowerBlockTools
