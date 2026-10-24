import TerminalCompactChartMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalShadowChartPiecesNext
open Set Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- **UNPROVED specification (CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES).** These are finite compact pieces with GLOBALLY
smooth canonical-chart coordinates of the ORIGINAL native terminal annular band.
- Every endpoint is retained, and the cover is the whole parameter space.
- The literal half-circle parameter forms are pinned.
- The marking is pointwise, and it is transported to the SAME-Stage shadow.

NOT claimed: changed `C_j` arcs, localization, framing, Whitney, DET, 4.3. -/
def terminalShadowChartPiecesTarget : Prop :=
  -- (1) the ORIGINAL finite block: smooth canonical-chart pieces of the native annular band, whole parameter space
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∃ (m : ℕ) (c : Fin m → ChartIndex n) (D : Fin m → Set (ℝ × ℝ))
      (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (⋃ j, θ j '' D j) = univ ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      ∀ j p (hp : p ∈ D j), chartMap sign (c j) ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p)) ∧
  -- (2) the SAME original Stage: the same pieces through the original terminal block mark the actual shadow
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∃ (m : ℕ) (c : Fin m → ChartIndex (T.kinkCount N i.1)) (D : Fin m → Set (ℝ × ℝ))
      (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (⋃ j, θ j '' D j) = univ ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      ∀ j p (hp : p ∈ D j), stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) (c j) ⟨b j p, hb j p hp⟩) =
        shadow T N (originalCircle T N i) r s (θ j p))

end Poincare4D.ActualTerminalShadowChartPiecesNext


noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalShadowChartPiecesProof
open Set Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalShadowChartPiecesNext
open ActualTerminalShadowSmoothPieces (localRayPoint outsideRayPoint localPhysicalRay outsidePhysicalRay)
open ActualInteriorPhysicalReadouts (ReadoutIndex)

abbrev E := ℝ × ℝ

def square : Set E := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

/-- The clamped interval parameter (`v` itself on `[0,1]`). -/
def clamp (v : ℝ) : I := projIcc (0:ℝ) 1 zero_le_one v

/-- The literal original half-circle parameters. -/
def thetaL (p : E) : loopCircle × I := (((p.1/2 : ℝ) : loopCircle), clamp p.2)
def thetaO (p : E) : loopCircle × I := ((((1+p.1)/2 : ℝ) : loopCircle), clamp p.2)

/-- The affine original clock: the band parameter `v ∈ [0,1]` runs over the original times `[r,s]`. -/
def clock (r s : I) (p : E) : E := (p.1, (1 - p.2) * (r:ℝ) + p.2 * (s:ℝ))

theorem continuous_thetaL : Continuous thetaL :=
  ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_fst.div_const 2)).prodMk
    (continuous_projIcc.comp continuous_snd)

theorem continuous_thetaO : Continuous thetaO :=
  ((AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_const.add continuous_fst).div_const 2)).prodMk
    (continuous_projIcc.comp continuous_snd)

theorem clock_contDiff (r s : I) : ContDiff ℝ ∞ (clock r s) := by
  unfold clock
  fun_prop

/-- On the square the clock is literally the original (half-angle, time) pair. -/
theorem clock_eq (r s : I) {p : E} (hp : p ∈ square) :
    clock r s p = (((⟨p.1, hp.1⟩ : I) : ℝ), ((Icc.convexComb r s (clamp p.2) : I) : ℝ)) := by
  refine Prod.ext rfl ?_
  change (1 - p.2) * (r:ℝ) + p.2 * (s:ℝ) = (Icc.convexComb r s (clamp p.2) : ℝ)
  rw [Icc.coe_convexComb, clamp, projIcc_of_mem _ hp.2]

theorem clock_mem (r s : I) {p : E} (hp : p ∈ square) : clock r s p ∈ square := by
  rw [clock_eq r s hp]
  exact ⟨hp.1, (Icc.convexComb r s (clamp p.2)).2⟩

theorem band_local {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I) {p : E} (hp : p ∈ square) :
    nativeBand sign k r s (thetaL p) = FiniteKinkPlumbing.localInclusion sign k
      (localRayPoint (sign k) ⟨p.1, hp.1⟩ (Icc.convexComb r s (clamp p.2))) :=
  (ActualTerminalShadowSmoothPieces.original_halves n sign k ⟨p.1, hp.1⟩
    (Icc.convexComb r s (clamp p.2))).1

theorem band_outside {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I) {p : E} (hp : p ∈ square) :
    nativeBand sign k r s (thetaO p) = FiniteKinkPlumbing.outsideInclusion sign
      (outsideRayPoint (sign k) k ⟨p.1, hp.1⟩ (Icc.convexComb r s (clamp p.2))) :=
  (ActualTerminalShadowSmoothPieces.original_halves n sign k ⟨p.1, hp.1⟩
    (Icc.convexComb r s (clamp p.2))).2

/-- Reindex a finite family of pieces by `Fin m`. -/
theorem reindex {X : Type*} {ι : Type} [Finite ι] {n : ℕ}
    (mark : ∀ i : ChartIndex n, sourceSet i → X) (f : loopCircle × I → X)
    (c : ι → ChartIndex n) (D : ι → Set E) (b : ι → E → Ambient) (θ : ι → E → loopCircle × I)
    (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j))
    (h1 : ∀ j, IsCompact (D j)) (h2 : ∀ j, ContDiff ℝ ∞ (b j)) (h3 : ∀ j, ContinuousOn (θ j) (D j))
    (h4 : (⋃ j, θ j '' D j) = univ)
    (h5 : ∀ j, D j ⊆ square ∧ ((∀ p, θ j p = thetaL p) ∨ (∀ p, θ j p = thetaO p)))
    (h6 : ∀ j p (hp : p ∈ D j), mark (c j) ⟨b j p, hb j p hp⟩ = f (θ j p)) :
    ∃ (m : ℕ) (c' : Fin m → ChartIndex n) (D' : Fin m → Set E) (b' : Fin m → E → Ambient)
      (θ' : Fin m → E → loopCircle × I) (hb' : ∀ j p, p ∈ D' j → b' j p ∈ sourceSet (c' j)),
      (∀ j, IsCompact (D' j)) ∧ (∀ j, ContDiff ℝ ∞ (b' j)) ∧ (∀ j, ContinuousOn (θ' j) (D' j)) ∧
      (⋃ j, θ' j '' D' j) = univ ∧
      (∀ j, D' j ⊆ square ∧ ((∀ p, θ' j p = thetaL p) ∨ (∀ p, θ' j p = thetaO p))) ∧
      ∀ j p (hp : p ∈ D' j), mark (c' j) ⟨b' j p, hb' j p hp⟩ = f (θ' j p) := by
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, c ∘ e.symm, D ∘ e.symm, b ∘ e.symm, θ ∘ e.symm,
    fun j p hp => hb (e.symm j) p hp, fun j => h1 _, fun j => h2 _, fun j => h3 _, ?_,
    fun j => h5 _, fun j p hp => h6 _ p hp⟩
  rw [← h4]
  exact e.symm.surjective.iUnion_comp (fun j => θ j '' D j)

/-- The finite smooth canonical-chart pieces of the ORIGINAL native band, indexed by a finite type. -/
theorem block_pieces {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r:ℝ)) (hrs : r < s) (hs : (s:ℝ) < 1) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ChartIndex n) (D : ι → Set E) (b : ι → E → Ambient)
      (θ : ι → E → loopCircle × I) (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (⋃ j, θ j '' D j) = univ ∧
      (∀ j, D j ⊆ square ∧ ((∀ p, θ j p = thetaL p) ∨ (∀ p, θ j p = thetaO p))) ∧
      ∀ j p (hp : p ∈ D j), chartMap sign (c j) ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p) := by
  classical
  haveI := ActualTerminalCompactChartCover.finite_chartIndex n
  haveI : Finite (ReadoutIndex n) := ActualInteriorPhysicalReadouts.interiorPhysicalReadoutTarget_holds.1 n
  obtain ⟨Dc, bc, hcov, hc⟩ :=
    ActualTerminalCompactChartCover.terminalCompactChartTarget_holds.2 n sign k r s hr hrs hs
  obtain ⟨DP, FP, hPcov, hP⟩ := ActualTerminalShadowSmoothPieces.localPieces (sign k)
  have hsq : IsCompact square := isCompact_Icc.prod isCompact_Icc
  -- local half: pulled-back original local pieces ∩ pulled-back compact chart sets
  let KL : ActualTerminalShadowSmoothPieces.Piece → ChartIndex n → Set E := fun j i =>
    (square ∩ clock r s ⁻¹' DP j) ∩ thetaL ⁻¹' Dc i
  have hKL : ∀ j i, IsCompact (KL j i) := fun j i =>
    (hsq.inter_right ((hP j).1.isClosed.preimage (clock_contDiff r s).continuous)).inter_right
      ((hc i).1.isClosed.preimage continuous_thetaL)
  let bL : ∀ j i, KL j i → sourceSet i := fun j i p => bc i ⟨thetaL p, p.2.2⟩
  have hbL : ∀ j i, Continuous (bL j i) := fun j i =>
    (hc i).2.1.comp ((continuous_thetaL.comp continuous_subtype_val).subtype_mk _)
  have hlocal : ∀ j i, ∃ (D'' : ReadoutIndex n → Set E) (G : ReadoutIndex n → E → Ambient),
      (⋃ q, D'' q) = KL j i ∧ ∀ q, IsCompact (D'' q) ∧ ContDiff ℝ ∞ (G q) ∧
        ∀ p ∈ D'' q, ∃ hp : p ∈ KL j i, G q p = (bL j i ⟨p, hp⟩ : Ambient) := by
    intro j i
    apply ActualInteriorPhysicalReadouts.compact_readout_pieces sign i (KL j i) (hKL j i) (bL j i) (hbL j i)
      (FP j ∘ clock r s) ((hP j).2.1.comp (clock_contDiff r s))
    intro p
    left
    refine ⟨k, localRayPoint (sign k) ⟨p.1.1, p.2.1.1.1⟩ (Icc.convexComb r s (clamp p.1.2)), ?_, ?_⟩
    · rw [← band_local sign k r s p.2.1.1]
      exact ((hc i).2.2 ⟨thetaL p.1, p.2.2⟩).symm
    · change localPhysicalRay (sign k) _ _ = FP j (clock r s p.1)
      have hm : clock r s p.1 ∈ DP j := p.2.1.2
      rw [clock_eq r s p.2.1.1] at hm ⊢
      exact ((hP j).2.2 _ _ hm).symm
  -- outside half: the whole square through the globally smooth outside branch
  let KO : ChartIndex n → Set E := fun i => square ∩ thetaO ⁻¹' Dc i
  have hKO : ∀ i, IsCompact (KO i) := fun i =>
    hsq.inter_right ((hc i).1.isClosed.preimage continuous_thetaO)
  let bO : ∀ i, KO i → sourceSet i := fun i p => bc i ⟨thetaO p, p.2.2⟩
  have hbO : ∀ i, Continuous (bO i) := fun i =>
    (hc i).2.1.comp ((continuous_thetaO.comp continuous_subtype_val).subtype_mk _)
  have houtside : ∀ i, ∃ (D'' : ReadoutIndex n → Set E) (G : ReadoutIndex n → E → Ambient),
      (⋃ q, D'' q) = KO i ∧ ∀ q, IsCompact (D'' q) ∧ ContDiff ℝ ∞ (G q) ∧
        ∀ p ∈ D'' q, ∃ hp : p ∈ KO i, G q p = (bO i ⟨p, hp⟩ : Ambient) := by
    intro i
    apply ActualInteriorPhysicalReadouts.compact_readout_pieces sign i (KO i) (hKO i) (bO i) (hbO i)
      (ActualTerminalShadowSmoothPieces.outsideExtension (sign k) k ∘ clock r s)
      ((ActualTerminalShadowSmoothPieces.outsideExtension_contDiff (sign k) k).comp (clock_contDiff r s))
    intro p
    right
    refine ⟨outsideRayPoint (sign k) k ⟨p.1.1, p.2.1.1⟩ (Icc.convexComb r s (clamp p.1.2)), ?_, ?_⟩
    · rw [← band_outside sign k r s p.2.1]
      exact ((hc i).2.2 ⟨thetaO p.1, p.2.2⟩).symm
    · change outsidePhysicalRay (sign k) k _ _ =
        ActualTerminalShadowSmoothPieces.outsideExtension (sign k) k (clock r s p.1)
      rw [clock_eq r s p.2.1]
      exact (ActualTerminalShadowSmoothPieces.outsideExtension_agrees (sign k) k _ _).symm
  let DLoc : ActualTerminalShadowSmoothPieces.Piece → ChartIndex n → ReadoutIndex n → Set E :=
    fun j i => Classical.choose (hlocal j i)
  let GLoc : ActualTerminalShadowSmoothPieces.Piece → ChartIndex n → ReadoutIndex n → E → Ambient :=
    fun j i => Classical.choose (Classical.choose_spec (hlocal j i))
  have hDLoc : ∀ j i, (⋃ q, DLoc j i q) = KL j i := fun j i =>
    (Classical.choose_spec (Classical.choose_spec (hlocal j i))).1
  have hGLoc : ∀ j i q, IsCompact (DLoc j i q) ∧ ContDiff ℝ ∞ (GLoc j i q) ∧
      ∀ p ∈ DLoc j i q, ∃ hp : p ∈ KL j i, GLoc j i q p = (bL j i ⟨p, hp⟩ : Ambient) := fun j i =>
    (Classical.choose_spec (Classical.choose_spec (hlocal j i))).2
  let DOut : ChartIndex n → ReadoutIndex n → Set E := fun i => Classical.choose (houtside i)
  let GOut : ChartIndex n → ReadoutIndex n → E → Ambient :=
    fun i => Classical.choose (Classical.choose_spec (houtside i))
  have hDOut : ∀ i, (⋃ q, DOut i q) = KO i := fun i =>
    (Classical.choose_spec (Classical.choose_spec (houtside i))).1
  have hGOut : ∀ i q, IsCompact (DOut i q) ∧ ContDiff ℝ ∞ (GOut i q) ∧
      ∀ p ∈ DOut i q, ∃ hp : p ∈ KO i, GOut i q p = (bO i ⟨p, hp⟩ : Ambient) := fun i =>
    (Classical.choose_spec (Classical.choose_spec (houtside i))).2
  let ι : Type := (ActualTerminalShadowSmoothPieces.Piece × ChartIndex n × ReadoutIndex n) ⊕
    (ChartIndex n × ReadoutIndex n)
  let c : ι → ChartIndex n := Sum.elim (fun y => y.2.1) (fun y => y.1)
  let D : ι → Set E := Sum.elim (fun y => DLoc y.1 y.2.1 y.2.2) (fun y => DOut y.1 y.2)
  let b : ι → E → Ambient := Sum.elim (fun y => GLoc y.1 y.2.1 y.2.2) (fun y => GOut y.1 y.2)
  let θ : ι → E → loopCircle × I := Sum.elim (fun _ => thetaL) (fun _ => thetaO)
  have hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j) := by
    rintro (⟨j, i, q⟩ | ⟨i, q⟩) p hp
    · obtain ⟨hK, heq⟩ := (hGLoc j i q).2.2 p hp
      change GLoc j i q p ∈ sourceSet i
      rw [heq]
      exact (bL j i ⟨p, hK⟩).2
    · obtain ⟨hK, heq⟩ := (hGOut i q).2.2 p hp
      change GOut i q p ∈ sourceSet i
      rw [heq]
      exact (bO i ⟨p, hK⟩).2
  refine ⟨ι, inferInstance, c, D, b, θ, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨j, i, q⟩ | ⟨i, q⟩)
    · exact (hGLoc j i q).1
    · exact (hGOut i q).1
  · rintro (⟨j, i, q⟩ | ⟨i, q⟩)
    · exact (hGLoc j i q).2.1
    · exact (hGOut i q).2.1
  · rintro (⟨j, i, q⟩ | ⟨i, q⟩)
    · exact continuous_thetaL.continuousOn
    · exact continuous_thetaO.continuousOn
  · apply eq_univ_of_forall
    rintro ⟨z, w⟩
    obtain ⟨u, hz | hz⟩ := ActualTerminalRayBlockInteriorProof.loop_halves z
    · let p : E := ((u:ℝ), (w:ℝ))
      have hp : p ∈ square := ⟨u.2, w.2⟩
      have h1 : clock r s p ∈ ⋃ j, DP j := by rw [hPcov]; exact clock_mem r s hp
      obtain ⟨j, hj⟩ := mem_iUnion.mp h1
      have h2 : thetaL p ∈ ⋃ i, Dc i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp h2
      have h3 : p ∈ ⋃ q, DLoc j i q := by rw [hDLoc j i]; exact ⟨⟨hp, hj⟩, hi⟩
      obtain ⟨q, hq⟩ := mem_iUnion.mp h3
      refine mem_iUnion.mpr ⟨Sum.inl (j, i, q), p, hq, ?_⟩
      change thetaL p = (z, w)
      rw [hz]
      exact Prod.ext rfl (projIcc_val zero_le_one w)
    · let p : E := ((u:ℝ), (w:ℝ))
      have hp : p ∈ square := ⟨u.2, w.2⟩
      have h2 : thetaO p ∈ ⋃ i, Dc i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp h2
      have h3 : p ∈ ⋃ q, DOut i q := by rw [hDOut i]; exact ⟨hp, hi⟩
      obtain ⟨q, hq⟩ := mem_iUnion.mp h3
      refine mem_iUnion.mpr ⟨Sum.inr (i, q), p, hq, ?_⟩
      change thetaO p = (z, w)
      rw [hz]
      exact Prod.ext rfl (projIcc_val zero_le_one w)
  · rintro (⟨j, i, q⟩ | ⟨i, q⟩)
    · refine ⟨fun p hp => ((hGLoc j i q).2.2 p hp).1.1.1, Or.inl fun _ => rfl⟩
    · refine ⟨fun p hp => ((hGOut i q).2.2 p hp).1.1, Or.inr fun _ => rfl⟩
  · rintro (⟨j, i, q⟩ | ⟨i, q⟩) p hp
    · obtain ⟨hK, heq⟩ := (hGLoc j i q).2.2 p hp
      change chartMap sign i ⟨GLoc j i q p, _⟩ = nativeBand sign k r s (thetaL p)
      rw [show (⟨GLoc j i q p, hb (Sum.inl (j, i, q)) p hp⟩ : sourceSet i) = bL j i ⟨p, hK⟩ from
        Subtype.ext heq]
      exact (hc i).2.2 ⟨thetaL p, hK.2⟩
    · obtain ⟨hK, heq⟩ := (hGOut i q).2.2 p hp
      change chartMap sign i ⟨GOut i q p, _⟩ = nativeBand sign k r s (thetaO p)
      rw [show (⟨GOut i q p, hb (Sum.inr (i, q)) p hp⟩ : sourceSet i) = bO i ⟨p, hK⟩ from
        Subtype.ext heq]
      exact (hc i).2.2 ⟨thetaO p, hK.2⟩

/-- Clause (1) of the frozen target, indexed by `Fin m`. -/
theorem block_fin {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r:ℝ)) (hrs : r < s) (hs : (s:ℝ) < 1) :
    ∃ (m : ℕ) (c : Fin m → ChartIndex n) (D : Fin m → Set E) (b : Fin m → E → Ambient)
      (θ : Fin m → E → loopCircle × I) (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (⋃ j, θ j '' D j) = univ ∧
      (∀ j, D j ⊆ square ∧ ((∀ p, θ j p = thetaL p) ∨ (∀ p, θ j p = thetaO p))) ∧
      ∀ j p (hp : p ∈ D j), chartMap sign (c j) ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p) := by
  obtain ⟨ι, _, c, D, b, θ, hb, h1, h2, h3, h4, h5, h6⟩ := block_pieces sign k r s hr hrs hs
  exact reindex (chartMap sign) (nativeBand sign k r s) c D b θ hb h1 h2 h3 h4 h5 h6

theorem terminalShadowChartPiecesTarget_holds : terminalShadowChartPiecesTarget := by
  refine ⟨fun n sign k r s hr hrs hs => block_fin sign k r s hr hrs hs, ?_⟩
  intro T N i r s hr hrs hs
  obtain ⟨m, c, D, b, θ, hb, h1, h2, h3, h4, h5, h6⟩ := block_fin (T.sign N i.1) i.2 r s hr hrs hs
  refine ⟨m, c, D, b, θ, hb, h1, h2, h3, h4, h5, fun j p hp => ?_⟩
  rw [h6 j p hp]
  exact (ActualTerminalShadowSmoothPieces.original_stage_ray T N i (θ j p).1
    (Icc.convexComb r s (θ j p).2)).symm

end Poincare4D.ActualTerminalShadowChartPiecesProof

#print axioms Poincare4D.ActualTerminalShadowChartPiecesProof.terminalShadowChartPiecesTarget_holds
