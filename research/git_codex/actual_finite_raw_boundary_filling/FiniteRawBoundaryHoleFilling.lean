import FiniteRawBoundaryAnnulus

/-! Actual finite raw-boundary port fillings from outside-base paths.
The independent path supplier is instantiated in the terminal module. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFiniteRawBoundaryFilling
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval
open ActualRawCorrectedTraceBridge (portBase normalBase normalPhase smallDiskCone
  smallDiskCone_surjective smallDiskCone_isQuotientMap smallDiskCone_fibers portCircle)

/-- The precise independent geometric path interface. No instance is assumed. -/
structure OutsidePathData (n : ℕ) where
  path : FiniteKinkPorts.Label n → C(I,FiniteKinkPorts.Base n)
  start : ∀ a, path a 0 = (FiniteKinkPorts.outsidePort ⟨a,(portBase,normalBase)⟩).1
  outer : ∀ a, ‖(path a 1 : Plane)‖ = FiniteKinkPorts.outerRadius n

def transportedMeridian {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : C(I × loopCircle,RawBoundary s) :=
  ⟨fun p => ⟨FiniteKinkPlumbing.outsideInclusion s (d.path a p.1,normalPhase (s a.1) p.2),by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
      exact Or.inr (ActualRawCorrectedTraceBridge.normalPhase_norm (s a.1) p.2)⟩,
    by
      apply Continuous.subtype_mk
      apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      apply Continuous.prodMk ((d.path a).continuous.comp continuous_fst)
      unfold normalPhase
      fun_prop⟩

def outerNormalCap {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : C(GlobalPlumbingPushOff.NormalDisk,RawBoundary s) :=
  ⟨fun w => ⟨FiniteKinkPlumbing.outsideInclusion s (d.path a 1,w),by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
      exact Or.inl (d.outer a)⟩,
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def capCircle {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : C(loopCircle,RawBoundary s) :=
  ⟨fun θ => outerNormalCap s d a (normalPhase (s a.1) θ),by
    apply (outerNormalCap s d a).continuous.comp
    unfold normalPhase
    fun_prop⟩

def portMeridianHomotopy {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : (portMeridian s a).Homotopy (capCircle s d a) where
  toContinuousMap := transportedMeridian s d a
  map_zero_left θ := by
    apply Subtype.ext
    change FiniteKinkPlumbing.outsideInclusion s (d.path a 0,normalPhase (s a.1) θ) = _
    rw [d.start a]
    rfl
  map_one_left _ := rfl

def capCircleContraction {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : (capCircle s d a).Homotopy
      (ContinuousMap.const loopCircle (outerNormalCap s d a GlobalPlumbingCore.normalZero)) where
  toFun p := outerNormalCap s d a ⟨(1-(p.1:ℝ)) • (normalPhase (s a.1) p.2 : Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2),
      ActualRawCorrectedTraceBridge.normalPhase_norm]
    nlinarith [p.1.property.1,show (0:ℝ) ≤ normalRadius by norm_num [normalRadius]]⟩
  continuous_toFun := by
    apply (outerNormalCap s d a).continuous.comp
    apply Continuous.subtype_mk
    unfold normalPhase
    fun_prop
  map_zero_left θ := by
    change outerNormalCap s d a _ = outerNormalCap s d a (normalPhase (s a.1) θ)
    apply congrArg (outerNormalCap s d a)
    apply Subtype.ext
    simp
  map_one_left θ := by
    change outerNormalCap s d a _ = outerNormalCap s d a GlobalPlumbingCore.normalZero
    apply congrArg (outerNormalCap s d a)
    apply Subtype.ext
    simp [GlobalPlumbingCore.normalZero]

def portLongitudeContraction {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : (portLongitude s a).Homotopy
      (ContinuousMap.const loopCircle
        (outerNormalCap s d (oppositePort a) GlobalPlumbingCore.normalZero)) :=
  ((portAnnulusHomotopy s a).trans (portMeridianHomotopy s d (oppositePort a))).trans
    (capCircleContraction s d (oppositePort a))

def portConeFilling {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : C(I × loopCircle,RawBoundary s) :=
  (portLongitudeContraction s d a).symm.toContinuousMap

theorem portConeFilling_fibers {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) (p q : I × loopCircle) (h : smallDiskCone p = smallDiskCone q) :
    portConeFilling s d a p = portConeFilling s d a q := by
  rcases smallDiskCone_fibers p q h with he | ⟨hp,hq⟩
  · rw [he]
  · rcases p with ⟨t,θ⟩
    rcases q with ⟨u,φ⟩
    dsimp at hp hq
    subst t
    subst u
    change (portLongitudeContraction s d a).symm (0,θ) =
      (portLongitudeContraction s d a).symm (0,φ)
    simp only [ContinuousMap.Homotopy.apply_zero,ContinuousMap.const_apply]

/-- The whole small disk maps continuously into the actual finite boundary. -/
def portFillingDisk {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : C(GlobalPlumbingCore.SmallDisk,RawBoundary s) :=
  ⟨fun z => portConeFilling s d a (surjInv smallDiskCone_surjective z),by
    apply smallDiskCone_isQuotientMap.continuous_iff.mpr
    have he : (fun z => portConeFilling s d a (surjInv smallDiskCone_surjective z)) ∘
        smallDiskCone = portConeFilling s d a := by
      funext p
      apply portConeFilling_fibers
      exact surjInv_eq smallDiskCone_surjective (smallDiskCone p)
    rw [he]
    exact (portConeFilling s d a).continuous⟩

theorem portFillingDisk_on_cone {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) (p : I × loopCircle) :
    portFillingDisk s d a (smallDiskCone p) = portConeFilling s d a p := by
  apply portConeFilling_fibers
  exact surjInv_eq smallDiskCone_surjective (smallDiskCone p)

theorem portFillingDisk_rim {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) (θ : loopCircle) :
    portFillingDisk s d a
      ⟨(portCircle θ:Plane),sphere_subset_closedBall (portCircle θ).property⟩ =
      portLongitude s a θ := by
  have he : (⟨(portCircle θ:Plane),sphere_subset_closedBall (portCircle θ).property⟩ :
      GlobalPlumbingCore.SmallDisk) = smallDiskCone (1,θ) := by
    apply Subtype.ext
    simp [smallDiskCone]
  rw [he,portFillingDisk_on_cone]
  exact (portLongitudeContraction s d a).symm.apply_one θ

end Poincare4D.ActualFiniteRawBoundaryFilling
