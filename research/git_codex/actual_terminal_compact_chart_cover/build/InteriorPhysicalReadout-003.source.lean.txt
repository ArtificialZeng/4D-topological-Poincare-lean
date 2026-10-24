import InteriorPhysicalReadoutRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualInteriorPhysicalReadouts
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions
open ActualFiniteRegularBoundaryAtlas (PhysicalReadout)
open PlumbingOrientationTransitions (localChange localChange_involutive)
open ActualClosedReadoutTransitionsNext (Index change)
open ActualClosedReadoutTransitionsProof (change_contDiff readout_relation)
open GlobalPlumbingSeam

theorem encode_contDiff {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n) (b : Bool) :
    ContDiff ℝ ∞ (encode sign i b) := by
  cases i with
  | localPiece k => exact contDiff_id
  | outside => exact contDiff_id
  | seam a =>
    cases b
    · exact (localChange (sign a.1) a.2).contDiff
    · exact contDiff_id.sub contDiff_const

theorem readoutChange_contDiff {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n)
    (j : ReadoutIndex n) : ContDiff ℝ ∞ (readoutChange sign i j) :=
  (encode_contDiff sign i j.1).comp (change_contDiff sign j.2)

/-- Canonical seam coordinates have two actual physical readouts, with exact affine
inverse. This assertion includes the seam itself; it assumes no smooth readout. -/
theorem chart_physical_readout {n : ℕ} (sign : Fin n → Bool)
    (i : ChartIndex n) (p : sourceSet i) :
    ∃ (b : Bool) (w : Ambient), PhysicalReadout sign (chartMap sign i p) w ∧
      encode sign i b w = (p : Ambient) := by
  cases i with
  | localPiece k =>
    refine ⟨false,p,Or.inl ⟨k,GlobalPlumbingInteriorCharts.localLift (sign k) p,rfl,?_⟩,rfl⟩
    exact GlobalPlumbingInteriorCharts.realization_localLift (sign k) p
  | outside =>
    exact ⟨false,p,Or.inr ⟨FiniteNormalGerms.outsideLift p,rfl,rfl⟩,rfl⟩
  | seam a =>
    by_cases hp : p ∈ lowPiece
    · let q := tubeMap (sign a.1) a.2 (lowTube ⟨p,hp⟩)
      let w := KinkyPlumbing.closedRealization (sign a.1)
        (by norm_num : normalRadius ≤ portRadius) q
      refine ⟨false,w,Or.inl ⟨a.1,q,?_,rfl⟩,?_⟩
      · exact (finiteSeamMap_low sign a ⟨p,hp⟩).symm
      · have hw : w = localChange (sign a.1) a.2 (p : Ambient) := by
          dsimp only [w,q]
          rw [tubeMap_realization]
          cases a.2 <;> rfl
        change localChange (sign a.1) a.2 w = (p : Ambient)
        rw [hw,localChange_involutive]
    · let q := FiniteKinkGeneratorTubes.translatedOutside a.1
        (highCorridor a.2 ⟨p,not_low_mem_high hp⟩)
      let w : Ambient := ((q.1:Plane),(q.2:Plane))
      refine ⟨true,w,Or.inr ⟨q,?_,rfl⟩,?_⟩
      · exact (finiteSeamMap_high sign a ⟨p,not_low_mem_high hp⟩).symm
      · have hw : w = (p : Ambient) + (FiniteKinkPorts.center a,0) := by
          have h := finiteSeamMap_high_coordinates a ⟨p,not_low_mem_high hp⟩
          simpa [w,q,FiniteNormalGerms.outsideCoordinates,Prod.add_def,add_comm] using h
        change w - (FiniteKinkPorts.center a,0) = (p : Ambient)
        rw [hw,add_sub_cancel_right]

theorem chart_coordinate_eq_change {n : ℕ} (sign : Fin n → Bool)
    (i : ChartIndex n) (p : sourceSet i) (v : Ambient)
    (hv : PhysicalReadout sign (chartMap sign i p) v) :
    ∃ j : ReadoutIndex n, (p : Ambient) = readoutChange sign i j v := by
  obtain ⟨b,w,hw,he⟩ := chart_physical_readout sign i p
  obtain ⟨j,hj⟩ := readout_relation sign _ v w hv hw
  exact ⟨(b,j), he.symm.trans (congrArg (encode sign i b) hj)⟩

theorem interiorPhysicalReadoutTarget_holds : interiorPhysicalReadoutTarget :=
  ⟨fun _ => inferInstance,fun _ => readoutChange_contDiff,
    fun _ => chart_coordinate_eq_change⟩

theorem exact_readout_consumer : interiorPhysicalReadoutTarget :=
  raw_interiorPhysicalReadoutTarget interiorPhysicalReadoutTarget_holds

/-- Refine one compact physical parameter piece by the finite actual affine
readouts. Every new extension is globally smooth, and the cover is exact. -/
theorem compact_readout_pieces {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (b : K → sourceSet i) (hb : Continuous b)
    (F : (ℝ × ℝ) → Ambient) (hF : ContDiff ℝ ∞ F)
    (hphysical : ∀ p : K, PhysicalReadout sign (chartMap sign i (b p)) (F p)) :
    ∃ (D : ReadoutIndex n → Set (ℝ × ℝ))
      (G : ReadoutIndex n → (ℝ × ℝ) → Ambient),
      (⋃ j, D j) = K ∧
      (∀ j, IsCompact (D j) ∧ ContDiff ℝ ∞ (G j) ∧
        ∀ p ∈ D j, ∃ hp : p ∈ K, G j p = (b ⟨p,hp⟩ : Ambient)) := by
  classical
  let _ := isCompact_iff_compactSpace.mp hK
  let S : ReadoutIndex n → Set K := fun j =>
    {p | (b p : Ambient) = readoutChange sign i j (F p)}
  have hS : ∀ j, IsClosed (S j) := fun j =>
    isClosed_eq (continuous_subtype_val.comp hb)
      ((readoutChange_contDiff sign i j).continuous.comp
        (hF.continuous.comp continuous_subtype_val))
  let D : ReadoutIndex n → Set (ℝ × ℝ) := fun j => Subtype.val '' S j
  let G := fun j => readoutChange sign i j ∘ F
  refine ⟨D,G,?_,fun j => ⟨(hS j).isCompact.image continuous_subtype_val,
    (readoutChange_contDiff sign i j).comp hF,?_⟩⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨j,q,_,rfl⟩ := mem_iUnion.mp hp
      exact q.property
    · intro hp
      obtain ⟨j,hj⟩ := chart_coordinate_eq_change sign i (b ⟨p,hp⟩) (F p)
        (hphysical ⟨p,hp⟩)
      exact mem_iUnion.mpr ⟨j,⟨⟨p,hp⟩,hj,rfl⟩⟩
  · rintro p ⟨q,hq,rfl⟩
    exact ⟨q.property,hq.symm⟩

end Poincare4D.ActualInteriorPhysicalReadouts
