import PCTSSmoothLocalAnalytic
import PCTSSmoothDischarge

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient normalRadius portRadius)

def portEquiv {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) : Ambient ≃L[ℝ] Ambient where
  toLinearEquiv :=
    { toLinearMap := (portMap sign a).toLinearMap
      invFun := portMap sign a
      left_inv := portMap_portMap sign a
      right_inv := portMap_portMap sign a }
  continuous_toFun := (portMap sign a).continuous
  continuous_invFun := (portMap sign a).continuous

def localDiskF {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (lam : ℝ → ℝ)
    (q : Ambient) : Ambient :=
  portMap sign (k,j) (collarRealR (sign k) lam (toCollar q)) + (FiniteKinkPorts.center (k,j),0)

def localPhaseNeg (δ ε η τ₀ : ℝ) : Set Ambient :=
  negWindow δ ε τ₀ ∩ {q | η < q.1.re ∧ q.1.re < 1/2-η}

def localNeg {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (C : PieceParameters sign k) (τ₀ : ℝ) : Set Ambient :=
  localPhaseNeg (ExplicitFiniteGeneratorTubes.radius sign k) C.ε C.η τ₀ ∩
    localDiskF sign k j C.lam ⁻¹' diskSource (k,j)

theorem isOpen_localPhaseNeg (δ ε η τ₀ : ℝ) : IsOpen (localPhaseNeg δ ε η τ₀) :=
  (isOpen_negWindow δ ε τ₀).inter
    ((isOpen_lt continuous_const contDiff_re_fst.continuous).inter
      (isOpen_lt contDiff_re_fst.continuous continuous_const))

theorem localDiskF_smooth {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (τ₀ : ℝ) :
    ContDiffOn ℝ ∞ (localDiskF sign k j T.coordinates.lam)
      (localPhaseNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀) := by
  intro q hq
  have hζ : ‖q.2‖ < 1/16 := hq.1.1.1.1.2.1.trans_le T.coordinates.small
  have hf := local_polar_contDiffAt_neg (sign k) T.coordinates.lam
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile q hq.1.2 hζ
  exact (((portMap sign (k,j)).contDiff.contDiffAt.comp q hf).add contDiffAt_const).contDiffWithinAt

theorem localDiskF_invertible {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hn : q.1.im < 0) : (fderiv ℝ (localDiskF sign k j T.coordinates.lam) q).IsInvertible := by
  have hζ := hq.1.2.1.trans_le T.coordinates.small
  have hD : -q.1.im < normalRadius := by have hh := prepared_depth_pos T q hq; linarith
  have hf := local_polar_contDiffAt_neg (sign k) T.coordinates.lam
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile q hn hζ
  obtain ⟨e,he⟩ := corrected_local_invertible (sign k) T.coordinates.lam
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile q hn hζ hD
  have hh := ((portMap sign (k,j)).hasFDerivAt.comp q
    ((hf.differentiableAt (by simp)).hasFDerivAt)).add_const (FiniteKinkPorts.center (k,j),0)
  rw [← he] at hh
  exact ⟨e.trans (portEquiv sign (k,j)),hh.fderiv.symm⟩

theorem local_disk_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q : Ambient) (τ₀ : ℝ)
    (hq : q ∈ localNeg sign k j T.coordinates τ₀) :
    pieceMap T.coordinates N q = diskChart sign (k,j) ⟨_,hq.2⟩ := by
  have hreg : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
    unfold regDepth
    apply Real.sqrt_pos.2
    have hn : q.1.im < 0 := hq.1.1.2
    nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)]
  obtain ⟨hm,he⟩ := pieceMap_local_formula T.coordinates N q hq.1.1.1.1 hreg hq.1.2.1.le hq.1.2.2.le
  let p : GlobalSelfPlumbing.LocalPatch (sign k) := (homeo sign k).symm ⟨_,hm⟩
  have hF : localDiskF sign k j T.coordinates.lam q = diskPoint sign (k,j) p := by
    simp only [localDiskF,diskPoint,p,Homeomorph.apply_symm_apply]
  have hs : diskPoint sign (k,j) p ∈ diskSource (k,j) := hF ▸ hq.2
  have hc : (⟨localDiskF sign k j T.coordinates.lam q,hq.2⟩ : diskSource (k,j)) =
      ⟨diskPoint sign (k,j) p,hs⟩ := Subtype.ext hF
  rw [hc]
  exact he.trans (diskChart_diskPoint sign (k,j) p hs).symm

/-- The two canonical port patches cover every actual negative central local point. -/
theorem local_patches_cover {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (τ₀ : ℝ) (q : Ambient)
    (hq : q ∈ localPhaseNeg (ExplicitFiniteGeneratorTubes.radius sign k)
      T.coordinates.ε T.coordinates.η τ₀) :
    q ∈ localNeg sign k false T.coordinates τ₀ ∨ q ∈ localNeg sign k true T.coordinates τ₀ := by
  have hreg : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
    unfold regDepth
    apply Real.sqrt_pos.2
    have hn : q.1.im < 0 := hq.1.2
    nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)]
  obtain ⟨hm,he⟩ := pieceMap_local_formula T.coordinates N q hq.1.1.1 hreg hq.2.1.le hq.2.2.le
  let p : GlobalSelfPlumbing.LocalPatch (sign k) := (homeo sign k).symm ⟨_,hm⟩
  have hint : FiniteKinkPlumbing.localInclusion sign k p ∈ blockInterior sign := by
    change localPoint sign k T.coordinates.lam q hm ∉ FiniteKinkBoundary.boundarySet sign
    rw [← he]
    intro hb
    have hz := (pieceMap_boundary T N q hq.1.1.1).mp hb
    exact (show q.1.im < 0 from hq.1.2).ne hz
  have hg := (localInclusion_interior_iff sign k p).mp hint
  have hF (j : Bool) : localDiskF sign k j T.coordinates.lam q = diskPoint sign (k,j) p := by
    simp only [localDiskF,diskPoint,p,Homeomorph.apply_symm_apply]
  rcases hg with h1|h2
  · right
    refine ⟨hq,?_⟩
    change localDiskF sign k true T.coordinates.lam q ∈ diskSource (k,true)
    rw [hF true]
    refine ⟨(diskPoint_dist sign (k,true) p).trans_lt (by norm_num [portRadius]),?_⟩
    change ‖(portMap sign (k,true) (homeo sign k p : Ambient) + (FiniteKinkPorts.center (k,true),0)).2‖ < normalRadius
    simp only [portMap,↓reduceIte,Prod.snd_add,add_zero]
    change ‖KinkyPlumbing.planeTwist (sign k) (homeo sign k p : Ambient).1‖ < normalRadius
    rw [norm_planeTwist]
    exact h1
  · left
    refine ⟨hq,?_⟩
    change localDiskF sign k false T.coordinates.lam q ∈ diskSource (k,false)
    rw [hF false]
    refine ⟨(diskPoint_dist sign (k,false) p).trans_lt (by norm_num [portRadius]),?_⟩
    change ‖(portMap sign (k,false) (homeo sign k p : Ambient) + (FiniteKinkPorts.center (k,false),0)).2‖ < normalRadius
    simp only [portMap,Bool.false_eq_true,↓reduceIte,Prod.snd_add,add_zero,ContinuousLinearMap.id_apply]
    exact h2

/-- Both canonical directions on each of the two canonical port-chart patches
of the entire open central local phase piece. The patches cover that piece. -/
theorem local_canonical_compat (hJ : junctionSmallTarget)
    (hI : FundamentalInjectivityProduced hJ) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) (j : Bool)
    (i : Option (FiniteKinkPorts.Label n)) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := localNeg sign k j T.coordinates τ₀
    compatOn (fun q : S => producedMap hJ sign k N ε₀ hε₀ q)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
      (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
  let T := chosenTube hJ sign k ε₀ hε₀
  let S := localNeg sign k j T.coordinates τ₀
  have hS : IsOpen S := (localDiskF_smooth T j τ₀).continuousOn.isOpen_inter_preimage
    (isOpen_localPhaseNeg _ _ _ _) (isOpen_diskSource _)
  apply canonical_compat_of_chart sign S hS _ ?_ (some (k,j))
    (localDiskF sign k j T.coordinates.lam) ((localDiskF_smooth T j τ₀).mono inter_subset_left) ?_
    (fun q hq => hq.2) ?_ i
  · intro q q' he
    have hh := negWindow_injective hJ hI sign k N ε₀ hε₀ τ₀
      (a₁ := ⟨q,q.2.1.1⟩) (a₂ := ⟨q',q'.2.1.1⟩) he
    exact Subtype.ext (congrArg (fun x : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
      T.coordinates.ε τ₀ => (x : Ambient)) hh)
  · intro q hq
    exact localDiskF_invertible T j q hq.1.1.1.1 hq.1.1.2
  · intro q
    exact local_disk_formula T N j q τ₀ q.2

end PCTS
end Poincare4D.ParentCollarLead
