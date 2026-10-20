import LocalCutFrontier

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.LocalCutFrontierSlices

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]

def sliceSource (φ : OpenPartialHomeomorph (ℝ×Y) W) : Set Y :=
  {z | (0,z)∈φ.source}

def sliceTarget (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W) : Set W :=
  φ.target∩frontier A

theorem isOpen_sliceSource (φ : OpenPartialHomeomorph (ℝ×Y) W) :
    IsOpen (sliceSource φ) :=
  φ.open_source.preimage (continuous_const.prodMk continuous_id)

/-- The actual slice target is open in the frontier subtype, with no
closedness or regularity assumption on the global cut set. -/
theorem isOpen_frontierTarget (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W) :
    IsOpen {w : frontier A | (w:W)∈φ.target} :=
  φ.open_target.preimage continuous_subtype_val

/-- Insert the zero normal coordinate; this simply identifies the actual
open transverse source with the zero slice inside the original source. -/
def zeroSliceHomeomorph (φ : OpenPartialHomeomorph (ℝ×Y) W) :
    sliceSource φ ≃ₜ {z : ℝ×Y | z∈φ.source ∧ z.1=0} where
  toFun z := ⟨(0,z.val),z.property,rfl⟩
  invFun z := ⟨z.val.2,by
    have he : (0,z.val.2)=z.val := Prod.ext z.property.2.symm rfl
    change (0,z.val.2)∈φ.source
    rw [he]
    exact z.property.1⟩
  left_inv z := rfl
  right_inv z := Subtype.ext (Prod.ext z.property.2.symm rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val

theorem image_zeroSlice (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0) :
    φ '' {z : ℝ×Y | z∈φ.source ∧ z.1=0}=sliceTarget φ A := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨φ.map_source hz.1,(mem_frontier_iff φ A hcut hz.1).mpr hz.2⟩
  · intro hw
    have hz : φ.symm w∈φ.source := φ.map_target hw.1
    have hf : φ (φ.symm w)∈frontier A := by
      rw [φ.right_inv hw.1]
      exact hw.2
    exact ⟨φ.symm w,⟨hz,(mem_frontier_iff φ A hcut hz).mp hf⟩,φ.right_inv hw.1⟩

/-- The genuine local frontier slice. The library's homeomorphism on an
arbitrary subset of an open-partial-homeomorphism source supplies the
restriction; no new inverse or local-flatness certificate is assumed. -/
def sliceHomeomorph (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0) :
    sliceSource φ ≃ₜ sliceTarget φ A :=
  (zeroSliceHomeomorph φ).trans
    (φ.homeomorphOfImageSubsetSource (fun _ hz=>hz.1) (image_zeroSlice φ A hcut))

@[simp] theorem sliceHomeomorph_apply (φ : OpenPartialHomeomorph (ℝ×Y) W)
    (A : Set W) (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0)
    (z : sliceSource φ) :
    (sliceHomeomorph φ A hcut z:W)=φ (0,(z:Y)) := rfl

@[simp] theorem sliceHomeomorph_symm_apply (φ : OpenPartialHomeomorph (ℝ×Y) W)
    (A : Set W) (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0)
    (w : sliceTarget φ A) :
    ((sliceHomeomorph φ A hcut).symm w:Y)=(φ.symm (w:W)).2 := rfl

/-- A supplied zero-normal source point gives an actual nonempty slice and
its unchanged point lies in the actual frontier target. -/
theorem slice_at (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0)
    (p : Y) (hp : (0,p)∈φ.source) :
    p∈sliceSource φ ∧ φ (0,p)∈sliceTarget φ A :=
  ⟨hp,φ.map_source hp,(mem_frontier_iff φ A hcut hp).mpr rfl⟩

/-- The literal zero-slice map is an embedding into the original W. -/
theorem isEmbedding_slice (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0) :
    IsEmbedding (fun z : sliceSource φ=>φ (0,(z:Y))) := by
  exact IsEmbedding.subtypeVal.comp (sliceHomeomorph φ A hcut).isEmbedding

/-- The image of the actual slice map is exactly the actual target/frontier
intersection, not an abstract replacement of the original frontier. -/
theorem range_slice (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0) :
    range (fun z : sliceSource φ=>φ (0,(z:Y)))=sliceTarget φ A := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact (sliceHomeomorph φ A hcut z).property
  · intro hw
    obtain ⟨z,hz⟩ := (sliceHomeomorph φ A hcut).surjective ⟨w,hw⟩
    exact ⟨z,congrArg Subtype.val hz⟩

/-- For any actual frontier point in the chart target, its old inverse has
zero normal component; its Y component gives its explicit slice coordinate. -/
theorem inverse_frontier_slice (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0)
    {w : W} (hw : w∈φ.target) (hf : w∈frontier A) :
    (φ.symm w).1=0 ∧ (φ.symm w).2∈sliceSource φ ∧
      φ (0,(φ.symm w).2)=w := by
  have hz := φ.map_target hw
  have hf' : φ (φ.symm w)∈frontier A := by
    rw [φ.right_inv hw]
    exact hf
  have hzero := (mem_frontier_iff φ A hcut hz).mp hf'
  have he : (0,(φ.symm w).2)=φ.symm w := Prod.ext hzero.symm rfl
  exact ⟨hzero,by change (0,(φ.symm w).2)∈φ.source; rwa [he],by rw [he,φ.right_inv hw]⟩

end Poincare4D.LocalCutFrontierSlices
