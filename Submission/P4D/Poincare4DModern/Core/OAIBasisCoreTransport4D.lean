import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AsymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Explicit normal transport annuli from the zero-section axes of a
smooth model torus to its two disjoint offset attaching circles.
The annuli use opposite normal rays, allowing sibling outlets to meet
only at their common axis intersection on the parent core. These
are core transports, not yet full smooth framed germ adapters. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

abbrev BasisCoreTime := Set.Icc (0 : ℝ) 1
abbrev BasisCoreAnnulus := BoundaryS1 × BasisCoreTime

def basisCoreAntipode : BoundaryS1 :=
  ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩

def basisCoreTimeOne : BasisCoreTime :=
  ⟨1, by norm_num⟩

/-- `false` is the A-axis, `true` is the B-axis. -/
def basisCoreAngles (side : Bool) (θ : BoundaryS1) : BoundaryS1 × BoundaryS1 :=
  if side then (basisCoreAntipode, θ) else (θ, basisCoreAntipode)

def basisCoreNormal (side : Bool) : Euc2 :=
  if side then torusAntiE0 else torusBaseE0

lemma basisCoreNormal_norm (side : Bool) : ‖basisCoreNormal side‖ = 1 := by
  cases side <;> simp [basisCoreNormal, norm_torusBaseE0, norm_torusAntiE0]

private lemma basisCoreAntipode_dist : ‖torusAntiE0 - torusBaseE0‖ = 2 := by
  have h : torusAntiE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 := by
    ext i
    fin_cases i <;> norm_num [torusAntiE0, torusBaseE0]
  rw [h, norm_smul, norm_torusBaseE0, Real.norm_eq_abs]
  norm_num

lemma basisCoreAngles_punct_gt (side : Bool) (θ : BoundaryS1) :
    (1 / 16 : ℝ) <
      ‖(basisCoreAngles side θ).1.1 - torusBaseE0‖ ^ 2 +
      ‖(basisCoreAngles side θ).2.1 - torusBaseE0‖ ^ 2 := by
  cases side <;>
    simp only [basisCoreAngles, Bool.false_eq_true, ↓reduceIte, basisCoreAntipode,
      basisCoreAntipode_dist] <;>
    nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]

private lemma basisCoreNormal_scaled_norm (side : Bool) (t : BasisCoreTime) :
    ‖(t : ℝ) • basisCoreNormal side‖ = (t : ℝ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, basisCoreNormal_norm, mul_one]

def basisCoreModelPoint (side : Bool) (p : BasisCoreAnnulus) : Euc4 :=
  torusThickMap (basisCoreAngles side p.1).1.1 (basisCoreAngles side p.1).2.1
    ((p.2 : ℝ) • basisCoreNormal side)

theorem basisCoreModelPoint_mem (side : Bool) (p : BasisCoreAnnulus) :
    basisCoreModelPoint side p ∈ modelPuncturedTorus4D := by
  refine ⟨(basisCoreAngles side p.1,
    ⟨(p.2 : ℝ) • basisCoreNormal side,
      mem_closedBall_zero_iff.mpr (by rw [basisCoreNormal_scaled_norm]; exact p.2.2.2)⟩),
    ⟨(basisCoreAngles_punct_gt side p.1).le, mem_univ _⟩, rfl⟩

theorem basisCoreModelPoint_inv (side : Bool) (p : BasisCoreAnnulus) :
    torusThickInvTheta (basisCoreModelPoint side p) = (basisCoreAngles side p.1).1.1 ∧
    torusThickInvPhi (basisCoreModelPoint side p) = (basisCoreAngles side p.1).2.1 ∧
    torusThickInvV (basisCoreModelPoint side p) = (p.2 : ℝ) • basisCoreNormal side := by
  apply torusThickInv_leftInverse
  · exact mem_sphere_zero_iff_norm.mp (basisCoreAngles side p.1).1.2
  · exact mem_sphere_zero_iff_norm.mp (basisCoreAngles side p.1).2.2
  · rw [basisCoreNormal_scaled_norm]
    exact p.2.2.2

theorem basisCoreModelPoint_continuous (side : Bool) :
    Continuous (basisCoreModelPoint side) := by
  have hθ : Continuous (fun p : BasisCoreAnnulus => (basisCoreAngles side p.1).1.1) := by
    cases side
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_const
  have hφ : Continuous (fun p : BasisCoreAnnulus => (basisCoreAngles side p.1).2.1) := by
    cases side
    · exact continuous_const
    · exact continuous_subtype_val.comp continuous_fst
  have hn : Continuous (fun p : BasisCoreAnnulus => (p.2 : ℝ) • basisCoreNormal side) :=
    (continuous_subtype_val.comp continuous_snd).smul continuous_const
  unfold basisCoreModelPoint torusThickMap
  exact contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.comp hn))).smul hθ).prodMk
      ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ)
        (1 : Fin 2)).continuous.comp hn))).smul hφ))

theorem basisCoreModelPoint_injective (side : Bool) :
    Injective (basisCoreModelPoint side) := by
  intro p q h
  obtain ⟨hpθ, hpφ, hpv⟩ := basisCoreModelPoint_inv side p
  obtain ⟨hqθ, hqφ, hqv⟩ := basisCoreModelPoint_inv side q
  have hv : (p.2 : ℝ) • basisCoreNormal side = (q.2 : ℝ) • basisCoreNormal side := by
    rw [← hpv, h, hqv]
  have ht := congrArg norm hv
  rw [basisCoreNormal_scaled_norm, basisCoreNormal_scaled_norm] at ht
  apply Prod.ext
  · apply Subtype.ext
    cases side
    · exact hpθ.symm.trans ((congrArg torusThickInvTheta h).trans hqθ)
    · exact hpφ.symm.trans ((congrArg torusThickInvPhi h).trans hqφ)
  · exact Subtype.ext ht

private theorem basisCore_modelCore_subset :
    modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, rfl⟩

private theorem basisCore_modelCore_invV {w : Euc4}
    (hw : w ∈ modelPuncturedTorusCore) : torusThickInvV w = 0 := by
  rcases hw with ⟨q, _, rfl⟩
  exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.1.2)
    (mem_sphere_zero_iff_norm.mp q.2.2) (by simpa : ‖(0 : Euc2)‖ ≤ 1)).2.2

section Ambient

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- Exact core transport in the given stage chart. -/
def basisCoreTransport (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) (p : BasisCoreAnnulus) : M :=
  S.torusMap j (basisCoreModelPoint side p)

theorem basisCoreTransport_range_subset_torus (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) :
    range (basisCoreTransport S j side) ⊆ S.torusMap j '' modelPuncturedTorus4D := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, basisCoreModelPoint_mem side p, rfl⟩

theorem basisCoreTransport_range_subset_thickening (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) :
    range (basisCoreTransport S j side) ⊆ S.toThickened.thickening := by
  rw [S.thickening_eq]
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨j, basisCoreTransport_range_subset_torus S j side hx⟩)

theorem basisCoreTransport_embedding (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) :
    IsEmbedding (basisCoreTransport S j side) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace BasisCoreTime := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (basisCoreTransport S j side) :=
    (S.contMDiffOn_torusMap j).continuousOn.comp_continuous
      (basisCoreModelPoint_continuous side)
      (fun p => S.torus_subset_dom j (basisCoreModelPoint_mem side p))
  have hi : Injective (basisCoreTransport S j side) := fun p q h =>
    basisCoreModelPoint_injective side (S.injOn_torus j (basisCoreModelPoint_mem side p)
      (basisCoreModelPoint_mem side q) h)
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- Precisely the end on the zero section belongs to the full root core,
even including its base and all other torus summands. -/
theorem basisCoreTransport_mem_rootCore_iff (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) (p : BasisCoreAnnulus) :
    basisCoreTransport S j side p ∈ S.toThickened.coreSurface ↔ (p.2 : ℝ) = 0 := by
  have hm := basisCoreModelPoint_mem side p
  have hinv := basisCoreModelPoint_inv side p
  constructor
  · intro h
    rw [S.coreSurface_eq] at h
    rcases h with hbase | htor
    · have hgt : (1 / 16 : ℝ) < ‖torusThickInvTheta (basisCoreModelPoint side p) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (basisCoreModelPoint side p) - torusBaseE0‖ ^ 2 := by
        rw [hinv.1, hinv.2.1]
        exact basisCoreAngles_punct_gt side p.1
      have hbase' : basisCoreTransport S j side p ∈
          S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) :=
        image_mono (image_mono inter_subset_left) hbase
      exact False.elim (torusMap_not_mem_base_of_punct_gt S j hm hgt hbase')
    · obtain ⟨l, hl⟩ := mem_iUnion.mp htor
      obtain ⟨w, hw, he⟩ := hl
      have hlj : l = j := by
        by_contra hne
        exact Set.disjoint_left.mp (S.torus_pw_disjoint hne)
          ⟨w, basisCore_modelCore_subset hw, he⟩ ⟨_, hm, rfl⟩
      subst l
      have he' : w = basisCoreModelPoint side p :=
        S.injOn_torus j (basisCore_modelCore_subset hw) hm he
      have hv := congrArg torusThickInvV he'
      rw [basisCore_modelCore_invV hw, hinv.2.2] at hv
      have ht := congrArg norm hv
      rw [norm_zero, basisCoreNormal_scaled_norm] at ht
      exact ht.symm
  · intro ht
    rw [S.coreSurface_eq]
    right
    refine mem_iUnion.mpr ⟨j, basisCoreModelPoint side p, ?_, rfl⟩
    refine ⟨basisCoreAngles side p.1, (basisCoreAngles_punct_gt side p.1).le, ?_⟩
    simp [basisCoreModelPoint, ht]

/-- On a fixed torus, A and B transport annuli share only the common
zero-section node. The antipodal parameter identifies that node exactly. -/
theorem basisCoreTransport_AB_eq_iff (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (p q : BasisCoreAnnulus) :
    basisCoreTransport S j false p = basisCoreTransport S j true q ↔
      (p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0 ∧
        p.1 = basisCoreAntipode ∧ q.1 = basisCoreAntipode := by
  constructor
  · intro h
    have he : basisCoreModelPoint false p = basisCoreModelPoint true q :=
      S.injOn_torus j (basisCoreModelPoint_mem false p) (basisCoreModelPoint_mem true q) h
    obtain ⟨hpθ, hpφ, hpv⟩ := basisCoreModelPoint_inv false p
    obtain ⟨hqθ, hqφ, hqv⟩ := basisCoreModelPoint_inv true q
    have hv : (p.2 : ℝ) • basisCoreNormal false = (q.2 : ℝ) • basisCoreNormal true :=
      hpv.symm.trans ((congrArg torusThickInvV he).trans hqv)
    have ht := congrArg (fun v : Euc2 => v 0) hv
    have ht' : (p.2 : ℝ) = - (q.2 : ℝ) := by
      simpa [basisCoreNormal, torusAntiE0, torusBaseE0] using ht
    have hp0 : (p.2 : ℝ) = 0 := by linarith [p.2.2.1, q.2.2.1]
    have hq0 : (q.2 : ℝ) = 0 := by linarith [p.2.2.1, q.2.2.1]
    have hθ := hpθ.symm.trans ((congrArg torusThickInvTheta he).trans hqθ)
    have hφ := hpφ.symm.trans ((congrArg torusThickInvPhi he).trans hqφ)
    exact ⟨hp0, hq0, Subtype.ext hθ, Subtype.ext hφ.symm⟩
  · rintro ⟨hp, hq, hpθ, hqθ⟩
    simp [basisCoreTransport, basisCoreModelPoint, basisCoreAngles, hp, hq, hpθ, hqθ]

/-- Annuli belonging to distinct torus summands are disjoint,
irrespective of their factors. -/
theorem basisCoreTransport_disjoint_of_sites_ne (S : SmoothModelSurfaceStage4D b)
    {j l : Fin S.toThickened.genus} (hjl : j ≠ l) (side₁ side₂ : Bool) :
    Disjoint (range (basisCoreTransport S j side₁)) (range (basisCoreTransport S l side₂)) :=
  (S.torus_pw_disjoint hjl).mono
    (basisCoreTransport_range_subset_torus S j side₁)
    (basisCoreTransport_range_subset_torus S l side₂)

/-- At the other end of the A-transport the old offset attaching circle
is recovered exactly, in its given parametrization. -/
theorem basisCoreTransport_A_at_one (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (θ : BoundaryS1) :
    basisCoreTransport S j false (θ, basisCoreTimeOne) =
      (S.toThickened.basisA j).map
        ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ := by
  rw [S.basisA_core_eq j θ]
  simp [basisCoreTransport, basisCoreModelPoint, basisCoreAngles, basisCoreNormal,
    basisCoreAntipode, basisCoreTimeOne]

theorem basisCoreTransport_B_at_one (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (θ : BoundaryS1) :
    basisCoreTransport S j true (θ, basisCoreTimeOne) =
      (S.toThickened.basisB j).map
        ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ := by
  rw [S.basisB_core_eq j θ]
  simp [basisCoreTransport, basisCoreModelPoint, basisCoreAngles, basisCoreNormal,
    basisCoreAntipode, basisCoreTimeOne]

end Ambient

#print axioms basisCoreTransport_embedding
#print axioms basisCoreTransport_mem_rootCore_iff
#print axioms basisCoreTransport_AB_eq_iff
#print axioms basisCoreTransport_A_at_one
#print axioms basisCoreTransport_B_at_one

end Poincare4DModern.Core
