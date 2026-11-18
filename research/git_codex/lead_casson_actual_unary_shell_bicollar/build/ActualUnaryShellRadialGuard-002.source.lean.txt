import ActualUnaryTailShellInterface

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Filter Real Function
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge norm_twist)
open ActualBoundaryPsi (norm_signedTubeParam₀_snd)
open ActualDesignDatum (PrototypeAmbient prototypeOpenChart prototypeOpenChart_source prototypeOpenChart_read)
open ActualDesignOpenCharts (toPair)
open BingShrinking.Whitehead (tubeChart norm_snd_le_of_mem_levelTube tubeChart_mem_levelTube)

def rawRadialClosedDisk (r : ℝ) : Set PrototypeAmbient := {p | ‖p.2‖ ≤ r}

def rawRadialOpenDisk (r : ℝ) : Set PrototypeAmbient := {p | ‖p.2‖ < r}

theorem rawRadialClosedDisk_compact (r : ℝ) : IsCompact (rawRadialClosedDisk r) := by
  have he : rawRadialClosedDisk r = (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) r := by
    ext x
    simp [rawRadialClosedDisk]
  rw [he]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem rawRadialOpenDisk_open (r : ℝ) : IsOpen (rawRadialOpenDisk r) :=
  isOpen_lt continuous_snd.norm continuous_const

def closedParametersOfRaw (p : rawRadialClosedDisk 2) : Parameters :=
  (p.val.1,⟨p.val.2,mem_closedBall_zero_iff.mpr p.property⟩)

def strictParametersOfRaw (p : rawRadialOpenDisk 2) : Parameters :=
  (p.val.1,⟨p.val.2,mem_closedBall_zero_iff.mpr (show ‖p.val.2‖ < 2 from p.property).le⟩)

theorem continuous_strictParametersOfRaw : Continuous strictParametersOfRaw :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem signedTubeParam₀_strict_ambient (s : Bool) (p : Parameters) :
    ‖((signedTubeParam₀ s p).2 : ℂ)‖ < 2 := by
  rw [norm_signedTubeParam₀_snd]
  have h : ‖(p.1.toCircle : ℂ) ^ 2 * (p.2 : ℂ)‖ ≤ 2 := by
    rw [norm_twist]
    exact mem_closedBall_zero_iff.mp p.2.property
  exact (norm_snd_le_of_mem_levelTube (tubeChart_mem_levelTube h)).trans_lt
    (by norm_num : (1 / 4 + 1 / 64 : ℝ) < 2)

/-- The raw parent points whose exact normalized physical read lies in its
actual open interior, with the original ambient solid-torus bound. -/
def unaryParentRawInterior (T : LevelTree) (b : End T) (n : ℕ) : Set PrototypeAmbient :=
  Subtype.val '' {p : rawRadialOpenDisk 2 |
    (signedParentCoordinates T b n (strictParametersOfRaw p)).val ∈ interior (signedTube T b n)}

theorem unaryParentRawInterior_open (T : LevelTree) (b : End T) (n : ℕ) :
    IsOpen (unaryParentRawInterior T b n) :=
  (rawRadialOpenDisk_open 2).isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_interior.preimage (continuous_subtype_val.comp
      ((signedParentCoordinates T b n).continuous.comp continuous_strictParametersOfRaw)))

theorem unaryParentRawInterior_contains_signedChild (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : Parameters) :
    toPair (signedTubeParam₀ (xor (signedBranchPortSign T b n) true) p) ∈ unaryParentRawInterior T b n := by
  let s := xor (signedBranchPortSign T b n) true
  let x : rawRadialOpenDisk 2 := ⟨toPair (signedTubeParam₀ s p),signedTubeParam₀_strict_ambient s p⟩
  refine ⟨x,?_,rfl⟩
  change (signedParentCoordinates T b n (signedTubeParam₀ s p)).val ∈ interior (signedTube T b n)
  apply signedTube_succ_interior T b n
  refine ⟨parameterGauge true (signedBranchPortSign T b n) p,?_⟩
  rw [signedBranchChild_read T b n hu,ActualDesignDatum.parameterGauge_involutive,signedParentCoordinates_read]

/-- This is the admitted source of the very same extended Whitehead
chart. It already records its physical image is interior to the parent. -/
def unaryRawRadialGuard (T : LevelTree) (b : End T) (n : ℕ) : Set PrototypeAmbient :=
  let e := prototypeOpenChart (xor (signedBranchPortSign T b n) true)
  e.source ∩ e ⁻¹' unaryParentRawInterior T b n

theorem unaryRawRadialGuard_open (T : LevelTree) (b : End T) (n : ℕ) :
    IsOpen (unaryRawRadialGuard T b n) :=
  (prototypeOpenChart (xor (signedBranchPortSign T b n) true)).continuousOn.isOpen_inter_preimage
    (prototypeOpenChart (xor (signedBranchPortSign T b n) true)).open_source
    (unaryParentRawInterior_open T b n)

theorem rawRadialClosedDisk_two_subset_unaryRawRadialGuard (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    rawRadialClosedDisk 2 ⊆ unaryRawRadialGuard T b n := by
  intro p hp
  let q := closedParametersOfRaw ⟨p,hp⟩
  let s := xor (signedBranchPortSign T b n) true
  have hq : toPair q = p := rfl
  change p ∈ (prototypeOpenChart s).source ∧ prototypeOpenChart s p ∈ unaryParentRawInterior T b n
  rw [← hq,prototypeOpenChart_read]
  exact ⟨prototypeOpenChart_source s q,unaryParentRawInterior_contains_signedChild T b n hu q⟩

/-- A single positive outer margin works for every original angular and
normal phase. Compactness keeps the complete enlarged disk in the chart. -/
theorem exists_larger_rawRadialClosedDisk_subset {U : Set PrototypeAmbient}
    (hU : IsOpen U) (hsub : rawRadialClosedDisk 2 ⊆ U) :
    ∃ r > 2, rawRadialClosedDisk r ⊆ U := by
  let D : ℕ → Set PrototypeAmbient := fun n => rawRadialClosedDisk (2 + 1 / ((n : ℝ)+1))
  have hanti : Antitone D := by
    intro m n h p hp
    change ‖p.2‖ ≤ 2 + 1 / ((n : ℝ)+1) at hp
    change ‖p.2‖ ≤ 2 + 1 / ((m : ℝ)+1)
    have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have hnm : (m : ℝ)+1 ≤ (n : ℝ)+1 := by linarith
    have hdiv := one_div_le_one_div_of_le hm hnm
    linarith
  have hc : ∀ n, IsCompact (D n) := fun _ => rawRadialClosedDisk_compact _
  have hi : (⋂ n, D n) ⊆ rawRadialClosedDisk 2 := by
    intro p hp
    change ‖p.2‖ ≤ 2
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    have hk : ‖p.2‖ ≤ 2 + 1 / ((n : ℝ)+1) := mem_iInter.mp hp n
    linarith
  obtain ⟨n,hn⟩ := exists_subset_nhds_of_isCompact' (V := D)
    (fun i j => ⟨max i j,hanti (le_max_left i j),hanti (le_max_right i j)⟩)
    hc (fun n => (hc n).isClosed) (hU.mem_nhdsSet.mpr (hi.trans hsub))
  have hpos : (0 : ℝ) < 1 / ((n : ℝ)+1) := by positivity
  exact ⟨2 + 1 / ((n : ℝ)+1),by linarith,hn⟩

theorem exists_unaryRawOuterRadius (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    ∃ r > 2, rawRadialClosedDisk r ⊆ unaryRawRadialGuard T b n :=
  exists_larger_rawRadialClosedDisk_subset (unaryRawRadialGuard_open T b n)
    (rawRadialClosedDisk_two_subset_unaryRawRadialGuard T b n hu)

end Poincare4D.ActualFrontier
