import NativeQRegionFaceTarget
import NativeQRegionGeometryRecovery
import NativeQPositiveLyapunov

/-! Actual native qRegion designated-face first hit: reference CancelFlowQ2
121–170 (until-barrier plus face classification) on the ORIGINAL capped W,
SAME C/K/G and the GIVEN actual Flow Φ integral to the same canonical field.

Inputs consumed: actual six-field q geometry (1e95283c), actual finite Q exit
(aa38b67d) and the actual positive-square Lyapunov derivative (DS198). The
general hi₁ height inequality is derived here from the actual Morse normal form
and the literal Q inequality; it is not the geometry record's axis-only field.
No stay/barrier/first-hit/face certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open GoodCancelConsts NativeQRegionGeometryTargets NativeQRegionFaceTargets
open NativeQPositiveCoefficientTargets NativeQChartFlowODETargets

/-- Pure first-hit step (reference CancelFlowTools 320–349): a barrier keeping the
curve in the closed set `R` until it meets the closed set `F`, together with an
actual exit time from `R`, produces a first hit of `F` with the whole closed
segment in `R` and no earlier hit. -/
theorem exists_first_hit_of_barrier {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    (hγ : Continuous γ) {R F : Set X} (hR : IsClosed R) (hF : IsClosed F) (h0 : γ 0 ∈ R)
    (hbar : ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, γ s ∉ F) → ∀ s ∈ Icc 0 t, γ s ∈ R)
    {T : ℝ} (hT : 0 ≤ T) (hexit : γ T ∉ R) :
    ∃ t₁, 0 ≤ t₁ ∧ γ t₁ ∈ F ∧ (∀ s ∈ Icc 0 t₁, γ s ∈ R) ∧ ∀ s ∈ Ico 0 t₁, γ s ∉ F := by
  let A : Set ℝ := Icc 0 T ∩ γ ⁻¹' F
  have hAc : IsClosed A := isClosed_Icc.inter (hF.preimage hγ)
  have hAne : A.Nonempty := by
    by_contra hne
    apply hexit
    refine hbar T hT (fun s hs hsF => hne ⟨s, hs, hsF⟩) T ⟨hT, le_rfl⟩
  have hAbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  have ht₁A : sInf A ∈ A := hAc.csInf_mem hAne hAbdd
  have hbefore : ∀ s ∈ Ico 0 (sInf A), γ s ∉ F := by
    intro s hs hsF
    have hsA : s ∈ A := ⟨⟨hs.1, hs.2.le.trans ht₁A.1.2⟩, hsF⟩
    exact absurd (csInf_le hAbdd hsA) (not_le.mpr hs.2)
  have hlt : ∀ s ∈ Ico 0 (sInf A), γ s ∈ R := fun s hs =>
    hbar s hs.1 (fun u hu => hbefore u ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩) s ⟨hs.1, le_rfl⟩
  refine ⟨sInf A, ht₁A.1.1, ht₁A.2, ?_, hbefore⟩
  intro s hs
  rcases hs.2.lt_or_eq with h | h
  · exact hlt s ⟨hs.1, h⟩
  · rcases (ht₁A.1.1).eq_or_lt with h0t | h0t
    · rw [h, ← h0t]
      exact h0
    · have hsub : Ico 0 (sInf A) ⊆ γ ⁻¹' R := fun u hu => hlt u hu
      have hcl := closure_minimal hsub (hR.preimage hγ)
      rw [closure_Ico h0t.ne] at hcl
      rw [h]
      exact hcl ⟨ht₁A.1.1, le_rfl⟩

/-- The exact frozen raw consumer `nativeQRegionFaceTarget` on the original W. -/
theorem nativeQRegionFaceTarget_holds [T2Space P] :
    nativeQRegionFaceTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K G
  dsimp only
  intro Φ hcurve x hx
  let CC : CanonicalFullCancelConsts D F hp hq ε := ⟨C,K⟩
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  let Q := NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt
  let Qc := NativeQRegionGeometryTargets.qCoordinateRegion C K hg hε hchart hlt
  let Ex := qExitSet C K hg hε hchart hlt
  let B : Set (CappedCylinder (U:Set P)) := (D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε}
  have geo : NativeQRegionGeometry C K hg hε hchart hlt :=
    NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G
  -- chart radius control
  have hRle : ∀ y : Fin 5 → ℝ, morseNorm 5 y^2<3*ε → morseNorm 5 y≤(D.chart q hq).R :=
    fun y hy => (k.norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2
  have hRle' : ∀ y : Fin 5 → ℝ, morseNorm 5 y^2≤3*ε → morseNorm 5 y≤(D.chart q hq).R := by
    intro y hy
    have h8 := (hchart q hq).2
    have hrm := D.rm_pos q hq
    have hsq : morseNorm 5 y^2<D.rm q hq^2 := by linarith
    have hlt' : morseNorm 5 y<D.rm q hq :=
      (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg y) hrm.le two_ne_zero).1 hsq
    exact hlt'.le.trans (D.hrm q hq).2
  -- actual Morse normal form at q and the literal hi₁ / uB scalars
  have hUBsq : k.uB^2=2*C.data.ν+bufferEta D hp hq ε/2 := by
    have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
    have hη : 0<bufferEta D hp hq ε := buf.eta_pos
    have hUB : k.uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by
      rw [C.nu_eq]
      rfl
    rw [hUB,Real.sq_sqrt (by linarith [C.data.hν] : 0≤2*C.data.ν+bufferEta D hp hq ε/2)]
  have hheight : ∀ y : Fin 5 → ℝ, morseNorm 5 y≤(D.chart q hq).R →
      g ((D.chart q hq).χ y)=g q-CancelModel.uq (D.chart q hq).hk C.data.hkq y^2/2+
        ‖posPart (D.chart q hq).hk y‖^2/2 := by
    intro y hyR
    rw [(D.chart q hq).hnorm y hyR,morseNormalForm_split,
      CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    ring
  have hhi : k.middle.hi₁=g q-C.data.ν-bufferEta D hp hq ε/4 := rfl
  have hiff : ∀ y : Fin 5 → ℝ, morseNorm 5 y≤(D.chart q hq).R →
      (k.middle.hi₁≤g ((D.chart q hq).χ y) ↔
        CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤k.uB^2+‖posPart (D.chart q hq).hk y‖^2) := by
    intro y hyR
    rw [hheight y hyR,hhi,hUBsq]
    constructor <;> intro h <;> linarith
  -- literal Q in chart coordinates
  have hQsymm : ∀ z∈Q, (D.chart q hq).χ.symm z∈Qc ∧
      morseNorm 5 ((D.chart q hq).χ.symm z)^2<3*ε ∧
      (D.chart q hq).χ ((D.chart q hq).χ.symm z)=z := by
    rintro z ⟨y,hy,rfl⟩
    have hsrc := (D.chart q hq).hsrc y (hRle y (geo.norm_sq_lt y hy))
    rw [(D.chart q hq).χ.left_inv hsrc]
    exact ⟨hy,geo.norm_sq_lt y hy,rfl⟩
  have hQB : Q⊆B := by
    rintro z ⟨y,hy,rfl⟩
    exact ⟨y,geo.norm_sq_lt y hy,rfl⟩
  have hQhi : ∀ z∈Q, k.middle.hi₁≤g z := by
    intro z hz
    obtain ⟨hy,hysq,hχ⟩ := hQsymm z hz
    have h := (hiff _ (hRle _ hysq)).2 hy.2.1
    rwa [hχ] at h
  -- the open q ball and continuity of the inverse chart on it
  have hBsrc : {y : Fin 5 → ℝ | morseNorm 5 y^2<3*ε}⊆(D.chart q hq).χ.source :=
    fun y hy => (D.chart q hq).hsrc y (hRle y hy)
  have hBopen : IsOpen B :=
    (D.chart q hq).χ.isOpen_image_of_subset_source
      (isOpen_lt (continuous_morseNorm.pow 2) continuous_const) hBsrc
  have hBtarget : B⊆(D.chart q hq).χ.target := by
    rintro z ⟨y,hy,rfl⟩
    exact (D.chart q hq).χ.map_source (hBsrc hy)
  have hBsymm : ContinuousOn (D.chart q hq).χ.symm B :=
    (D.chart q hq).χ.continuousOn_symm.mono hBtarget
  have hBinv : ∀ z∈B, morseNorm 5 ((D.chart q hq).χ.symm z)^2<3*ε ∧
      (D.chart q hq).χ ((D.chart q hq).χ.symm z)=z := by
    rintro z ⟨y,hy,rfl⟩
    rw [(D.chart q hq).χ.left_inv (hBsrc hy)]
    exact ⟨hy,rfl⟩
  -- closedness of the literal exit set
  have hExc : IsClosed Ex := by
    have hS0 : IsCompact {y : Fin 5 → ℝ | morseNorm 5 y^2≤3*ε ∧
        C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤-(2*K.δ)} := by
      refine (isCompact_morseNorm_le (Real.sqrt (3*ε))).of_isClosed_subset
        ((isClosed_le (continuous_morseNorm.pow 2) continuous_const).inter
          (isClosed_le (continuous_const.mul (CancelModel.continuous_uq (D.chart q hq).hk C.data.hkq))
            continuous_const)) ?_
      intro y hy
      exact Real.le_sqrt_of_sq_le hy.1
    have hsrc0 : {y : Fin 5 → ℝ | morseNorm 5 y^2≤3*ε ∧
        C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤-(2*K.δ)}⊆(D.chart q hq).χ.source :=
      fun y hy => (D.chart q hq).hsrc y (hRle' y hy.1)
    have hlow : IsClosed (qLowerExitRegion C K) :=
      (hS0.image_of_continuousOn ((D.chart q hq).χ.continuousOn.mono hsrc0)).isClosed
    exact hlow.union (isClosed_le hg.continuous continuous_const)
  -- the actual flow curve
  have hcont : Continuous (fun t : ℝ => Φ t x) := Φ.continuous continuous_id continuous_const
  -- actual positive-square monotonicity inside the q ball (DS198)
  have hanti : ∀ s s' : ℝ, s ≤ s' → (∀ v∈Icc s s', Φ v x∈B) →
      ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ s' x))‖^2≤
        ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ s x))‖^2 := by
    intro s s' hss' hall
    have hder : ∀ v∈Icc s s', HasDerivAt
        (fun t => ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ t x))‖^2)
        (2*qPositiveRate k ((D.chart q hq).χ.symm (Φ v x))*
          ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ v x))‖^2) v ∧
        2*qPositiveRate k ((D.chart q hq).χ.symm (Φ v x))*
          ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ v x))‖^2≤0 := by
      intro v hv
      have H := (NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof
        D F hp hq hg hε hchart hlt CC).2 Φ hcurve x v (hall v hv)
      exact ⟨H.1,H.2.1⟩
    have hmono : AntitoneOn
        (fun t => ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ t x))‖^2) (Icc s s') := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s s')
        (f' := fun v => 2*qPositiveRate k ((D.chart q hq).χ.symm (Φ v x))*
          ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ v x))‖^2)
        (fun v hv => (hder v hv).1.continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
      · exact (hder v (interior_subset hv)).1.hasDerivWithinAt
      · exact (hder v (interior_subset hv)).2
    exact hmono ⟨le_rfl,hss'⟩ ⟨hss',le_rfl⟩ hss'
  -- until-barrier: remain in Q until the literal exit set is met
  have hbar : ∀ t, 0≤t → (∀ s∈Icc 0 t, Φ s x∉Ex) → ∀ s∈Icc 0 t, Φ s x∈Q := by
    intro t _ht hF
    have hSc : IsClosed ({s : ℝ | Φ s x∈Q}∩Icc 0 t) :=
      (geo.isCompact_region.isClosed.preimage hcont).inter isClosed_Icc
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hSc
      (by show Φ 0 x∈Q; rw [Φ.map_zero_apply]; exact hx) ?_
    rintro s ⟨hsQ,hsI⟩
    have hsQ' : Φ s x∈Q := hsQ
    have hsF : Φ s x∉Ex := hF s ⟨hsI.1,hsI.2.le⟩
    obtain ⟨hyQ,hysq,hχy⟩ := hQsymm _ hsQ'
    have hu : -(2*K.δ)<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ s x)) := by
      by_contra hcon
      apply hsF
      left
      exact ⟨_,⟨hysq.le,not_lt.mp hcon⟩,hχy⟩
    have hgs : k.middle.hi₁<g (Φ s x) := by
      by_contra hcon
      apply hsF
      right
      exact not_lt.mp hcon
    -- the open set of admissible points
    let O : Set (CappedCylinder (U:Set P)) :=
      (B∩(fun w => C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm w))⁻¹'
        Ioi (-(2*K.δ)))∩g⁻¹' Ioi k.middle.hi₁
    have hOopen : IsOpen O :=
      (ContinuousOn.isOpen_inter_preimage
        (continuousOn_const.mul ((CancelModel.continuous_uq (D.chart q hq).hk C.data.hkq).comp_continuousOn
          hBsymm)) hBopen isOpen_Ioi).inter (isOpen_Ioi.preimage hg.continuous)
    have hsO : Φ s x∈O := ⟨⟨hQB hsQ',hu⟩,hgs⟩
    obtain ⟨δ',hδ',hball⟩ := Metric.isOpen_iff.mp (hOopen.preimage hcont) s hsO
    refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨s+δ',by simpa using hδ',fun s' hs' => ?_⟩
    have hseg : ∀ v∈Icc s s', Φ v x∈O := by
      intro v hv
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hv.1,hv.2,hs'.1,hs'.2]
    obtain ⟨⟨hs'B,hs'u⟩,hs'g⟩ := hseg s' ⟨hs'.1.le,le_rfl⟩
    obtain ⟨hs'sq,hs'χ⟩ := hBinv _ hs'B
    have hmon := hanti s s' hs'.1.le (fun v hv => (hseg v hv).1.1)
    have hνnn : 0≤GoodCancelConsts.νMax C K hg hε hchart hlt :=
      (norm_nonneg _).trans hyQ.2.2
    have hpos : ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ s' x))‖≤
        GoodCancelConsts.νMax C K hg hε hchart hlt := by
      have h2 : ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ s x))‖^2≤
          (GoodCancelConsts.νMax C K hg hε hchart hlt)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hyQ.2.2 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hνnn two_ne_zero).1 (hmon.trans h2)
    have hcoord : (D.chart q hq).χ.symm (Φ s' x)∈Qc := by
      refine ⟨(show -(2*K.δ)<_ from hs'u).le,?_,hpos⟩
      have hh : k.middle.hi₁≤g ((D.chart q hq).χ ((D.chart q hq).χ.symm (Φ s' x))) := by
        rw [hs'χ]
        exact (show k.middle.hi₁<g (Φ s' x) from hs'g).le
      exact (hiff _ (hRle _ hs'sq)).1 hh
    show Φ s' x∈Q
    rw [← hs'χ]
    exact ⟨_,hcoord,rfl⟩
  -- actual finite exit from Q and the first designated hit
  obtain ⟨T,hT,hTnot⟩ := NativeQRegionExit.nativeQRegionExitTarget_proof
    D F hp hq hg hε hchart hlt C K G Φ hcurve x hx
  obtain ⟨t₁,ht₁,hF₁,hall,hbefore⟩ := exists_first_hit_of_barrier hcont
    geo.isCompact_region.isClosed hExc (by simpa only [Φ.map_zero_apply] using hx) hbar hT hTnot
  refine ⟨t₁,ht₁,hall,hbefore,?_⟩
  have ht₁Q : Φ t₁ x∈Q := hall t₁ ⟨ht₁,le_rfl⟩
  obtain ⟨hyQ,_hysq,_hχy⟩ := hQsymm _ ht₁Q
  have hF₁' : Φ t₁ x∈qLowerExitRegion C K ∨ g (Φ t₁ x)≤k.middle.hi₁ := hF₁
  rcases hF₁' with hlow | hle
  · left
    obtain ⟨y0,hy0,hy0x⟩ := hlow
    have hsrc0 := (D.chart q hq).hsrc y0 (hRle' y0 hy0.1)
    have hsy : (D.chart q hq).χ.symm (Φ t₁ x)=y0 := by
      rw [← hy0x,(D.chart q hq).χ.left_inv hsrc0]
    have hge := hyQ.1
    rw [hsy] at hge ⊢
    exact le_antisymm hy0.2 hge
  · right
    exact le_antisymm hle (hQhi _ ht₁Q)

#print axioms nativeQRegionFaceTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFace
