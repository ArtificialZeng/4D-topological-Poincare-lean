import ActualMultiChildShellSets

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDepthDesign (stdPath continuous_stdPath injective_stdPath)
open ActualDesignDatum (childChart prototypeExterior continuous_toPair_parameter injective_toPair_parameter)
open ActualDesignOpenCharts (toPair childHomeo childHomeo_toPair clampB continuous_clampB clampB_of_le)

def parentPortCoordinates (T : LevelTree) (n : ℕ) (v : Vertex T n) :
    Parameters ≃ₜ range (stdPath T n v) :=
  ((continuous_stdPath T n v).isClosedEmbedding (injective_stdPath T n v)).isEmbedding.toHomeomorph

def selectedHostCoordinates (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    Parameters ≃ₜ range (selectedHostPlacement T n v k) :=
  ((continuous_selectedHostPlacement T n v k).isClosedEmbedding
    (injective_selectedHostPlacement T n v k)).isEmbedding.toHomeomorph

theorem selectedHostPlacement_preimage_child_interior (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    selectedHostPlacement T n v k ⁻¹' interior (portChildTube T n v k) =
      interior (range (signedTubeParam₀ (xor (T.sign n v k) true))) := by
  let e := selectedHostCoordinates T n v k
  let A := range (selectedHostPlacement T n v k)
  let B := portChildTube T n v k
  let i : A → Parameters := Subtype.val
  have hBA : B ⊆ interior A := portChildTube_subset_host_interior T n v k
  have hPull : i ⁻¹' interior B = interior (i ⁻¹' B) := by
    apply le_antisymm (preimage_interior_subset_interior_preimage continuous_subtype_val)
    intro z hz
    obtain ⟨U,hU,hEq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := i ⁻¹' B))
    have hzB : z.val ∈ B :=
      show z ∈ i ⁻¹' B from interior_subset hz
    have hzU : z.val ∈ U := by
      change z ∈ i ⁻¹' U
      rw [hEq]
      exact hz
    have hSub : U ∩ interior A ⊆ B := by
      intro x hx
      let y : A := ⟨x,interior_subset hx.2⟩
      have hy : y ∈ i ⁻¹' U := hx.1
      rw [hEq] at hy
      exact show y ∈ i ⁻¹' B from interior_subset hy
    exact interior_maximal hSub (hU.inter isOpen_interior) ⟨hzU,hBA hzB⟩
  change e ⁻¹' (i ⁻¹' interior B) = _
  rw [hPull,e.isOpenMap.preimage_interior_eq_interior_preimage e.continuous]
  exact congrArg interior (selectedHostPlacement_preimage_child T n v k)

def selectedHostExterior (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Set Parameters :=
  range (selectedHostPlacement T n v k) \ interior (portChildTube T n v k)

def selectedHostExteriorPlacement (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    C(prototypeExterior (xor (T.sign n v k) true),selectedHostExterior T n v k) where
  toFun p := ⟨selectedHostPlacement T n v k p.val,⟨p.val,rfl⟩,by
    intro hp
    have h' : p.val ∈ selectedHostPlacement T n v k ⁻¹' interior (portChildTube T n v k) := hp
    rw [selectedHostPlacement_preimage_child_interior] at h'
    exact p.property h'⟩
  continuous_toFun := ((continuous_selectedHostPlacement T n v k).comp continuous_subtype_val).subtype_mk _

/-- The exact ambient parent point in the selected original host's signed chart coordinates. -/
def selectedRawHostRead (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) (x : range (stdPath T n v)) : Real.Angle × ℂ :=
  (childHomeo (T.sign n v) k).symm (toPair ((parentPortCoordinates T n v).symm x))

theorem continuous_selectedRawHostRead (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Continuous (selectedRawHostRead T n v k) :=
  (childHomeo (T.sign n v) k).symm.continuous.comp
    (continuous_toPair_parameter.comp (parentPortCoordinates T n v).symm.continuous)

theorem selectedRawHostRead_placement (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) (p : Parameters) :
    selectedRawHostRead T n v k
      ⟨selectedHostPlacement T n v k p,⟨childChart (T.sign n v) k p,rfl⟩⟩ = toPair p := by
  let e := parentPortCoordinates T n v
  change (childHomeo (T.sign n v) k).symm
    (toPair (e.symm (e (childChart (T.sign n v) k p)))) = _
  rw [Homeomorph.symm_apply_apply, ← childHomeo_toPair, Homeomorph.symm_apply_apply]

def rawSelectedHostClamp (p : Real.Angle × ℂ) : Parameters :=
  (p.1,clampB 2 two_pos p.2)

theorem continuous_rawSelectedHostClamp : Continuous rawSelectedHostClamp :=
  continuous_fst.prodMk ((continuous_clampB 2 two_pos).comp continuous_snd)

theorem rawSelectedHostClamp_toPair_of_le (p : Real.Angle × ℂ) (hp : ‖p.2‖ ≤ 2) :
    toPair (rawSelectedHostClamp p) = p :=
  Prod.ext rfl (clampB_of_le 2 two_pos hp)

theorem rawSelectedHostClamp_placement (p : Parameters) :
    rawSelectedHostClamp (toPair p) = p :=
  injective_toPair_parameter (rawSelectedHostClamp_toPair_of_le _
    (mem_closedBall_zero_iff.mp p.2.property))

theorem rawSelectedHostClamp_norm_eq_two (p : Real.Angle × ℂ) (hr : 2 < ‖p.2‖) :
    ‖((rawSelectedHostClamp p).2 : ℂ)‖ = 2 := by
  change ‖((2 / max 2 ‖p.2‖) : ℝ) • p.2‖ = 2
  rw [max_eq_right hr.le,norm_smul,Real.norm_of_nonneg (div_nonneg two_pos.le (norm_nonneg _)),
    div_mul_cancel₀ 2 (ne_of_gt (two_pos.trans hr))]

/-- The clamp from the complete literal parent to the selected host, in its exact original chart. -/
def selectedParentHostClamp (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    C(range (stdPath T n v),range (selectedHostPlacement T n v k)) :=
  ⟨fun x => selectedHostCoordinates T n v k (rawSelectedHostClamp (selectedRawHostRead T n v k x)),
    (selectedHostCoordinates T n v k).continuous.comp
      (continuous_rawSelectedHostClamp.comp (continuous_selectedRawHostRead T n v k))⟩

theorem selectedParentHostClamp_placement (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) (p : Parameters) :
    selectedParentHostClamp T n v k
      ⟨selectedHostPlacement T n v k p,⟨childChart (T.sign n v) k p,rfl⟩⟩ =
      selectedHostCoordinates T n v k p := by
  change selectedHostCoordinates T n v k (rawSelectedHostClamp
    (selectedRawHostRead T n v k
      ⟨selectedHostPlacement T n v k p,⟨childChart (T.sign n v) k p,rfl⟩⟩)) = _
  rw [selectedRawHostRead_placement,rawSelectedHostClamp_placement]

theorem selectedHostPlacement_clamp_read_of_le (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) (x : range (stdPath T n v))
    (hx : ‖(selectedRawHostRead T n v k x).2‖ ≤ 2) :
    selectedHostPlacement T n v k (rawSelectedHostClamp (selectedRawHostRead T n v k x)) = x.val := by
  let e := parentPortCoordinates T n v
  let H := childHomeo (T.sign n v) k
  have hq : childChart (T.sign n v) k (rawSelectedHostClamp (selectedRawHostRead T n v k x)) =
      e.symm x := by
    apply injective_toPair_parameter
    rw [← childHomeo_toPair,rawSelectedHostClamp_toPair_of_le _ hx]
    exact H.apply_symm_apply _
  change stdPath T n v (childChart (T.sign n v) k
    (rawSelectedHostClamp (selectedRawHostRead T n v k x))) = x.val
  rw [hq]
  exact congrArg Subtype.val (e.apply_symm_apply x)

end Poincare4D.ActualFrontier
