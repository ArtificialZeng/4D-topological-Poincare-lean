import UniformNormalNeighborhood
import Mathlib.Analysis.Normed.Group.Continuity

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualNormalTubeObstacleAvoidance

variable {E S L : Type*} [NormedAddCommGroup E] [TopologicalSpace S] [TopologicalSpace L]
variable {r : ℝ} {O : Set L}

/-- Literal inclusion of the SMALL normal disk into the OLD disk. -/
def smallNormalInclusion {epsilon : ℝ} (he : epsilon≤r)
    (w : {x : E // ‖x‖<epsilon} × S) : {x : E // ‖x‖<r} × S :=
  (⟨w.1.val,w.1.property.trans_le he⟩,w.2)

/-- Restricted target specified by the ORIGINAL normal projection, independently
of the image of a desired smaller map. -/
def restrictedNormalTarget (O : Set L) (N : L→E) (epsilon : ℝ) : Set L :=
  {z | z∈O ∧ ‖N z‖<epsilon}

variable (e : ({x : E // ‖x‖<r} × S) ≃ₜ O) (N : L→E)
variable (hN : ∀w, N (e w).val=w.1.val)

include hN in
theorem normalProjection_inverse (z : O) : (e.symm z).1.val=N z.val := by
  simpa only [e.apply_symm_apply] using (hN (e.symm z)).symm

def restrictedNormalMap {epsilon : ℝ} (he : epsilon≤r)
    (w : {x : E // ‖x‖<epsilon} × S) : restrictedNormalTarget O N epsilon :=
  ⟨(e (smallNormalInclusion he w)).val,⟨(e _).property,by rw [hN]; exact w.1.property⟩⟩

def restrictedNormalInverse {epsilon : ℝ} (z : restrictedNormalTarget O N epsilon) :
    {x : E // ‖x‖<epsilon} × S :=
  (⟨(e.symm ⟨z.val,z.property.1⟩).1.val,by
      rw [normalProjection_inverse e N hN]
      exact z.property.2⟩,(e.symm ⟨z.val,z.property.1⟩).2)

theorem restrictedNormal_left_inv {epsilon : ℝ} (he : epsilon≤r)
    (w : {x : E // ‖x‖<epsilon} × S) :
    restrictedNormalInverse e N hN (restrictedNormalMap e N hN he w)=w := by
  have h := e.symm_apply_apply (smallNormalInclusion he w)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun q : {x : E // ‖x‖<r} × S => q.1.val) h
  · simpa only [restrictedNormalInverse,restrictedNormalMap,smallNormalInclusion] using
      congrArg (fun q : {x : E // ‖x‖<r} × S => q.2) h

theorem restrictedNormal_right_inv {epsilon : ℝ} (he : epsilon≤r)
    (z : restrictedNormalTarget O N epsilon) :
    restrictedNormalMap e N hN he (restrictedNormalInverse e N hN z)=z := by
  apply Subtype.ext
  simpa only [restrictedNormalMap,restrictedNormalInverse,smallNormalInclusion] using
    congrArg (fun q : O => q.val) (e.apply_symm_apply ⟨z.val,z.property.1⟩)

theorem continuous_smallNormalInclusion {epsilon : ℝ} (he : epsilon≤r) :
    Continuous (smallNormalInclusion (E:=E) (S:=S) he) := by
  have hx : Continuous (fun w : {x : E // ‖x‖<epsilon} × S => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (hx.subtype_mk _).prodMk continuous_snd

theorem continuous_restrictedNormalMap {epsilon : ℝ} (he : epsilon≤r) :
    Continuous (restrictedNormalMap e N hN he) := by
  exact ((continuous_subtype_val.comp e.continuous).comp
    (continuous_smallNormalInclusion he)).subtype_mk _

theorem continuous_restrictedNormalInverse {epsilon : ℝ} :
    Continuous (restrictedNormalInverse (O:=O) e N hN (epsilon:=epsilon)) := by
  have hi : Continuous (fun z : restrictedNormalTarget O N epsilon =>
      (⟨z.val,z.property.1⟩ : O)) := continuous_subtype_val.subtype_mk _
  have hold := e.symm.continuous.comp hi
  exact ((continuous_subtype_val.comp (continuous_fst.comp hold)).subtype_mk _).prodMk
    (continuous_snd.comp hold)

/-- Restrict an ALREADY PROVED normal product by its original projection. -/
def restrictedNormalHomeomorph {epsilon : ℝ} (he : epsilon≤r) :
    ({x : E // ‖x‖<epsilon} × S) ≃ₜ restrictedNormalTarget O N epsilon where
  toFun := restrictedNormalMap e N hN he
  invFun := restrictedNormalInverse e N hN
  left_inv := restrictedNormal_left_inv e N hN he
  right_inv := restrictedNormal_right_inv e N hN he
  continuous_toFun := continuous_restrictedNormalMap e N hN he
  continuous_invFun := continuous_restrictedNormalInverse e N hN

theorem isOpen_restrictedNormalTarget (hO : IsOpen O) (hcont : ContinuousOn N O)
    (epsilon : ℝ) : IsOpen (restrictedNormalTarget O N epsilon) :=
  hcont.norm.isOpen_inter_preimage hO isOpen_Iio

end Poincare4D.ActualNormalTubeObstacleAvoidance
