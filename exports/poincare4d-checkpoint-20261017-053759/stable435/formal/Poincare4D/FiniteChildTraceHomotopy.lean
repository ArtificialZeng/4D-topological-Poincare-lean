import Poincare4D.FiniteChildrenCollarAbsorption

/-! The actual full child marking contracts componentwise in the actual family
of child spaces. A normal disk contraction reaches the outer core circle, then
the genuine finite-kink core disk contracts that circle. The target remains the
disjoint union of children; it is not replaced by a single connected space. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteChildTraceHomotopy
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkMarkedAttachment (Trace Children)

variable {ι : Type*} {count : ι → ℕ} {n : ℕ}

def normalAt (t : I) (w : closedBall (0 : Plane) normalRadius) :
    closedBall (0 : Plane) normalRadius :=
  ⟨(1 - (t : ℝ)) • (w : Plane), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    calc
      (1 - (t : ℝ)) * ‖(w : Plane)‖ ≤ ‖(w : Plane)‖ := by
        nlinarith [norm_nonneg (w : Plane), t.2.1]
      _ ≤ normalRadius := mem_closedBall_zero_iff.mp w.2⟩

theorem continuous_normalAt :
    Continuous (fun p : I × closedBall (0 : Plane) normalRadius => normalAt p.1 p.2) := by
  unfold normalAt
  fun_prop

@[simp] theorem normalAt_zero (w : closedBall (0 : Plane) normalRadius) : normalAt 0 w = w := by
  ext; simp [normalAt]

@[simp] theorem normalAt_one (w : closedBall (0 : Plane) normalRadius) :
    normalAt 1 w = GlobalPlumbingCore.normalZero := by ext; simp [normalAt,GlobalPlumbingCore.normalZero]

def outerMap (sign : Fin n → Bool) : C(FiniteKinkPorts.OuterTorus n,FiniteKinkPlumbing.Space sign) :=
  ⟨FiniteKinkPlumbing.outerMark sign,(FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).continuous⟩

def outerCore (sign : Fin n → Bool) : C(FiniteKinkPorts.OuterTorus n,FiniteKinkPlumbing.Space sign) :=
  (outerMap sign).comp ⟨fun a => (a.1,GlobalPlumbingCore.normalZero),continuous_fst.prodMk continuous_const⟩

def normalHomotopy (sign : Fin n → Bool) : (outerMap sign).Homotopy (outerCore sign) where
  toFun := fun p => outerMap sign (p.2.1,normalAt p.1 p.2.2)
  continuous_toFun := (outerMap sign).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_normalAt.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  map_zero_left a := by simp
  map_one_left a := by simp; rfl

def sourceZero (n : ℕ) : FiniteKinkCore.SourceDisk n :=
  ⟨0,mem_closedBall_zero_iff.mpr (by simpa using (FiniteKinkPorts.outerRadius_pos n).le)⟩

def sourceRadial (n : ℕ) (t : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    FiniteKinkCore.SourceDisk n :=
  ⟨(1 - (t : ℝ)) • (z : Plane), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2), mem_sphere_zero_iff_norm.mp z.2]
    nlinarith [t.2.1,FiniteKinkPorts.outerRadius_pos n]⟩

theorem continuous_sourceRadial (n : ℕ) :
    Continuous (fun p : I × sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) => sourceRadial n p.1 p.2) := by
  unfold sourceRadial
  fun_prop

@[simp] theorem sourceRadial_zero (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    sourceRadial n 0 z = ⟨(z : Plane),mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.2).le⟩ := by
  ext; simp [sourceRadial]

@[simp] theorem sourceRadial_one (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    sourceRadial n 1 z = sourceZero n := by ext; simp [sourceRadial,sourceZero]

/-- The actual chosen point lies in the corresponding actual child, even when
that child's kink count is zero. -/
def basepoint (sign : Fin n → Bool) : FiniteKinkPlumbing.Space sign :=
  FiniteOuterCoordinates.coreDisk sign ((FiniteOuterCoordinates.sourceCell n).symm (sourceZero n))

def diskHomotopy (sign : Fin n → Bool) :
    (outerCore sign).Homotopy (ContinuousMap.const (FiniteKinkPorts.OuterTorus n) (basepoint sign)) where
  toFun := fun p => FiniteOuterCoordinates.coreDisk sign
    ((FiniteOuterCoordinates.sourceCell n).symm (sourceRadial n p.1 p.2.1))
  continuous_toFun := (FiniteOuterCoordinates.coreDisk sign).continuous.comp
    ((FiniteOuterCoordinates.sourceCell n).symm.continuous.comp
      ((continuous_sourceRadial n).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  map_zero_left a := by
    change FiniteKinkCore.coreDisk sign
      (FiniteOuterCoordinates.sourceCell n ((FiniteOuterCoordinates.sourceCell n).symm
        (sourceRadial n 0 a.1))) = _
    rw [Homeomorph.apply_symm_apply,sourceRadial_zero]
    exact FiniteKinkCore.core_outerCircle sign a.1
  map_one_left a := by rw [sourceRadial_one]; rfl

/-- This is the full solid-torus marking, not just its central circle. -/
def outerHomotopy (sign : Fin n → Bool) :
    (outerMap sign).Homotopy (ContinuousMap.const (FiniteKinkPorts.OuterTorus n) (basepoint sign)) :=
  (normalHomotopy sign).trans (diskHomotopy sign)

def componentConstants (sign : ∀ k, Fin (count k) → Bool) : C(Trace count,Children sign) :=
  ⟨fun a => ⟨a.1,basepoint (sign a.1)⟩,
    by
      apply continuous_sigma
      intro k
      change Continuous (fun _ : FiniteKinkPorts.OuterTorus (count k) =>
        (⟨k,basepoint (sign k)⟩ : Children sign))
      exact continuous_const⟩

/-- Product-distribution retains the discrete component index through time. -/
def distribute : I × Trace count ≃ₜ Σ k : ι, FiniteKinkPorts.OuterTorus (count k) × I :=
  (Homeomorph.prodComm I (Trace count)).trans Homeomorph.sigmaProdDistrib

def familyHomotopy (sign : ∀ k, Fin (count k) → Bool) :
    (Σ k : ι, FiniteKinkPorts.OuterTorus (count k) × I) → Children sign :=
  fun p => ⟨p.1,outerHomotopy (sign p.1) (p.2.2,p.2.1)⟩

theorem continuous_familyHomotopy (sign : ∀ k, Fin (count k) → Bool) :
    Continuous (familyHomotopy sign) :=
  continuous_sigma fun k => continuous_sigmaMk.comp
    ((outerHomotopy (sign k)).continuous.comp (continuous_snd.prodMk continuous_fst))

/-- Joint contraction to a point in each corresponding child. No finiteness,
nonempty index family, or connectedness of the whole Sigma target is assumed. -/
def traceHomotopy (sign : ∀ k, Fin (count k) → Bool) :
    (FiniteChildrenCollarAbsorption.outerMap sign).Homotopy (componentConstants sign) where
  toFun := familyHomotopy sign ∘ distribute
  continuous_toFun := (continuous_familyHomotopy sign).comp distribute.continuous
  map_zero_left a := by
    change (⟨a.1,outerHomotopy (sign a.1) (0,a.2)⟩ : Children sign) = _
    rw [Homotopy.apply_zero]
    rfl
  map_one_left a := by
    change (⟨a.1,outerHomotopy (sign a.1) (1,a.2)⟩ : Children sign) = _
    rw [Homotopy.apply_one]
    rfl

theorem traceHomotopy_component (sign : ∀ k, Fin (count k) → Bool) (t : I) (a : Trace count) :
    (traceHomotopy sign (t,a)).1 = a.1 := rfl

theorem traceHomotopy_apply (sign : ∀ k, Fin (count k) → Bool) (t : I) (k : ι)
    (a : FiniteKinkPorts.OuterTorus (count k)) :
    traceHomotopy sign (t,⟨k,a⟩) = ⟨k,outerHomotopy (sign k) (t,a)⟩ := rfl

end Poincare4D.FiniteChildTraceHomotopy
