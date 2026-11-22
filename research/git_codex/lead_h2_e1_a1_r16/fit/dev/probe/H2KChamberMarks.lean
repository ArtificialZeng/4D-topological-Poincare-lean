import H2KBevelMarks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

structure ChamberSpec (O : AnchoredOutput seed) (i : ℕ) where
  carrier : Set (W U)
  compact : IsCompact carrier
  lowerCut : CutRole
  upperCut : CutRole
  cut_ne : lowerCut ≠ upperCut
  lowerEnd : Bool
  lower_in : rawCut O i lowerCut ⊆ carrier
  upper_in : rawCut O i upperCut ⊆ carrier
  readLower {C : Set (W U)}
      (D : RidgeDepthData O i (!lowerEnd,lowerCut) C) (hC : C ⊆ germRegion O i (!lowerEnd,lowerCut))
      {x : W U} (hx : x ∈ C) (hg : ridgeDepth O i (!lowerEnd) x = 0) (hf : 0 ≤ D.cut x) :
      x ∈ carrier
  readUpper {C : Set (W U)}
      (D : RidgeDepthData O i (lowerEnd,upperCut) C) (hC : C ⊆ germRegion O i (lowerEnd,upperCut))
      {x : W U} (hx : x ∈ C) (hg : ridgeDepth O i lowerEnd x = 0) (hf : D.cut x ≤ 0) :
      x ∈ carrier

def yLowerEnd (O : AnchoredOutput seed) (i : ℕ) : Bool :=
  decide (lowerSide (canonicalWindows O) i = .top)

def ySpec (O : AnchoredOutput seed) (i : ℕ) : ChamberSpec O i where
  carrier := rawY O i
  compact := rawY_compact O i
  lowerCut := .first
  upperCut := .middle
  cut_ne := by decide
  lowerEnd := yLowerEnd O i
  lower_in := rawFirst_in_Y O i
  upper_in := rawMiddle_in_Y O i
  readLower D hC := by
    intro x hx hg hf
    exact (rawYQZ_read D hC hx).1.2 ⟨hg.ge,hf⟩
  readUpper D hC := by
    intro x hx hg hf
    exact (rawYQZ_read D hC hx).1.2 ⟨hg.ge,hf⟩

def qSpec (O : AnchoredOutput seed) (i : ℕ) : ChamberSpec O i where
  carrier := rawQ O i
  compact := rawQ_compact O i
  lowerCut := .middle
  upperCut := .finish
  cut_ne := by decide
  lowerEnd := !yLowerEnd O i
  lower_in := rawMiddle_in_Q O i
  upper_in := rawFinish_in_Q O i
  readLower D hC := by
    intro x hx hg hf
    exact (rawYQZ_read D hC hx).2.1.2 ⟨hg.ge,hf⟩
  readUpper D hC := by
    intro x hx hg hf
    exact (rawYQZ_read D hC hx).2.1.2 ⟨hg.ge,hf⟩

namespace ChamberSpec

variable {O : AnchoredOutput seed} {i : ℕ} (S : ChamberSpec O i)

def lowBand : RawSideBand O i (S.lowerEnd,S.upperCut) true S.carrier :=
  if hn : 0 < cutIndex O i S.upperCut then
    sideBandOfBox (chosenBox O i _ hn) (chosenClearance_spec O i _).2.2 true
      (fun _ hx hg hf => S.readUpper _ (chosenClearance_spec O i _).2.2 hx hg hf)
  else emptySideBand O i _ true S.carrier

def highBand : RawSideBand O i (!S.lowerEnd,S.lowerCut) false S.carrier :=
  if hn : 0 < cutIndex O i S.lowerCut then
    sideBandOfBox (chosenBox O i _ hn) (chosenClearance_spec O i _).2.2 false
      (fun _ hx hg hf => S.readLower _ (chosenClearance_spec O i _).2.2 hx hg hf)
  else emptySideBand O i _ false S.carrier

def lowerFace : Set (W U) :=
  rawCut O i S.lowerCut ∪ (capAt O i S.lowerEnd S.carrier \ S.lowBand.crop)

def upperFace : Set (W U) :=
  rawCut O i S.upperCut ∪ (capAt O i (!S.lowerEnd) S.carrier \ S.highBand.crop)

theorem bands_disjoint : Disjoint S.lowBand.mark.carrier S.highBand.mark.carrier :=
  (capAt_opposite O i S.lowerEnd S.carrier S.carrier).mono
    S.lowBand.carrier_in S.highBand.carrier_in

def bandMarks : RelTriad U := disjointTriadUnion S.lowBand.mark S.highBand.mark S.bands_disjoint

private theorem lowerFace_lowBand {x : W U} (hx : x ∈ S.lowBand.mark.carrier) :
    x ∈ S.lowerFace ↔ x ∈ S.lowBand.mark.lower := by
  have hcap := S.lowBand.carrier_in hx
  have hcut := otherCut_off_germ O i S.cut_ne (S.lowBand.carrier_zone hx)
  have h := S.lowBand.cap_end x hx
  change x ∉ S.lowBand.crop ↔ x ∈ S.lowBand.mark.lower at h
  simpa [lowerFace,hcap,hcut] using h

private theorem lowerFace_highBand {x : W U} (hx : x ∈ S.highBand.mark.carrier) :
    x ∈ S.lowerFace ↔ x ∈ S.highBand.mark.lower := by
  have hcap : x ∉ capAt O i S.lowerEnd S.carrier := fun hh =>
    disjoint_left.1 (capAt_opposite O i S.lowerEnd S.carrier S.carrier) hh (S.highBand.carrier_in hx)
  have h := S.highBand.cut_end x hx
  change x ∈ rawCut O i S.lowerCut ↔ x ∈ S.highBand.mark.lower at h
  simpa [lowerFace,hcap] using h

private theorem upperFace_lowBand {x : W U} (hx : x ∈ S.lowBand.mark.carrier) :
    x ∈ S.upperFace ↔ x ∈ S.lowBand.mark.upper := by
  have hcap : x ∉ capAt O i (!S.lowerEnd) S.carrier := fun hh =>
    disjoint_left.1 (capAt_opposite O i S.lowerEnd S.carrier S.carrier) (S.lowBand.carrier_in hx) hh
  have h := S.lowBand.cut_end x hx
  change x ∈ rawCut O i S.upperCut ↔ x ∈ S.lowBand.mark.upper at h
  simpa [upperFace,hcap] using h

private theorem upperFace_highBand {x : W U} (hx : x ∈ S.highBand.mark.carrier) :
    x ∈ S.upperFace ↔ x ∈ S.highBand.mark.upper := by
  have hcap := S.highBand.carrier_in hx
  have hcut := otherCut_off_germ O i S.cut_ne.symm (S.highBand.carrier_zone hx)
  have h := S.highBand.cap_end x hx
  change x ∉ S.highBand.crop ↔ x ∈ S.highBand.mark.upper at h
  simpa [upperFace,hcap,hcut] using h

def rawMarking : RelTriad U :=
  extendProduct S.bandMarks S.compact
    ((rawCut_compact O i _).union ((capAt_compact O i _ S.compact).inter_right S.lowBand.crop_open.isClosed_compl))
    ((rawCut_compact O i _).union ((capAt_compact O i _ S.compact).inter_right S.highBand.crop_open.isClosed_compl))
    (union_subset (S.lowBand.carrier_in.trans inter_subset_left) (S.highBand.carrier_in.trans inter_subset_left))
    (union_subset S.lower_in (sdiff_subset.trans inter_subset_left))
    (union_subset S.upper_in (sdiff_subset.trans inter_subset_left))
    (by
      intro x hx
      change x ∈ S.lowBand.mark.side ∪ S.highBand.mark.side at hx
      rw [S.lowBand.side_eq,S.highBand.side_eq] at hx
      change x ∈ S.lowerFace ↔ x ∈ S.lowBand.mark.lower ∪ S.highBand.mark.lower
      rcases hx with hx | hx
      · exact (S.lowerFace_lowBand hx).trans
          (or_iff_left fun h => disjoint_left.1 S.bands_disjoint hx (S.highBand.mark.lower_in h)).symm
      · exact (S.lowerFace_highBand hx).trans
          (or_iff_right fun h => disjoint_left.1 S.bands_disjoint (S.lowBand.mark.lower_in h) hx).symm)
    (by
      intro x hx
      change x ∈ S.lowBand.mark.side ∪ S.highBand.mark.side at hx
      rw [S.lowBand.side_eq,S.highBand.side_eq] at hx
      change x ∈ S.upperFace ↔ x ∈ S.lowBand.mark.upper ∪ S.highBand.mark.upper
      rcases hx with hx | hx
      · exact (S.upperFace_lowBand hx).trans
          (or_iff_left fun h => disjoint_left.1 S.bands_disjoint hx (S.highBand.mark.upper_in h)).symm
      · exact (S.upperFace_highBand hx).trans
          (or_iff_right fun h => disjoint_left.1 S.bands_disjoint (S.lowBand.mark.upper_in h) hx).symm)

@[simp] theorem rawMarking_carrier : S.rawMarking.carrier = S.carrier := rfl

end ChamberSpec

end Poincare4D.H2K
