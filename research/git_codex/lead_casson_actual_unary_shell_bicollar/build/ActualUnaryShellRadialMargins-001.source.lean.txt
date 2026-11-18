import ActualUnaryShellRadialChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignDatum (PrototypeAmbient)
open ActualDesignOpenCharts (toPair)
open ActualDepthDesign (stdPath)

def physicalRadialClosedDisk (T : LevelTree) (b : End T) (n : ℕ) (r : ℝ) : Set Parameters :=
  unaryShellRadialChart T b n '' ((Subtype.val : unaryRawRadialGuard T b n → PrototypeAmbient) ⁻¹'
    rawRadialClosedDisk r)

def physicalRadialOpenDisk (T : LevelTree) (b : End T) (n : ℕ) (r : ℝ) : Set Parameters :=
  unaryShellRadialChart T b n '' ((Subtype.val : unaryRawRadialGuard T b n → PrototypeAmbient) ⁻¹'
    rawRadialOpenDisk r)

theorem physicalRadialOpenDisk_open (T : LevelTree) (b : End T) (n : ℕ) (r : ℝ) :
    IsOpen (physicalRadialOpenDisk T b n r) :=
  (unaryShellRadialChart_openEmbedding T b n).isOpenMap _
    ((rawRadialOpenDisk_open r).preimage continuous_subtype_val)

theorem physicalRadialClosedDisk_compact (T : LevelTree) (b : End T) (n : ℕ) (r : ℝ)
    (hr : rawRadialClosedDisk r ⊆ unaryRawRadialGuard T b n) :
    IsCompact (physicalRadialClosedDisk T b n r) := by
  let f : rawRadialClosedDisk r → unaryRawRadialGuard T b n :=
    fun p => ⟨p.val,hr p.property⟩
  let : CompactSpace (rawRadialClosedDisk r) :=
    isCompact_iff_compactSpace.mp (rawRadialClosedDisk_compact r)
  have hc : Continuous (unaryShellRadialChart T b n ∘ f) :=
    (unaryShellRadialChart T b n).continuous.comp (continuous_subtype_val.subtype_mk _)
  have he : physicalRadialClosedDisk T b n r = range (unaryShellRadialChart T b n ∘ f) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z.val,hz⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨f z,z.property,rfl⟩
  rw [he]
  exact isCompact_range hc

theorem physicalRadialClosedDisk_subset_openDisk (T : LevelTree) (b : End T) (n : ℕ)
    {r R : ℝ} (h : r < R) :
    physicalRadialClosedDisk T b n r ⊆ physicalRadialOpenDisk T b n R := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,lt_of_le_of_lt hp h,rfl⟩

theorem unaryShellRadialChart_child_range (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    signedTube T b (n+1) ⊆ range (unaryShellRadialChart T b n) := by
  intro x hx
  rw [signedBranchChild_range_read T b n hu] at hx
  obtain ⟨_,⟨q,rfl⟩,rfl⟩ := hx
  let w : unaryRawRadialGuard T b n := ⟨toPair q,
    rawRadialClosedDisk_two_subset_unaryRawRadialGuard T b n hu
      (show ‖(q.2 : ℂ)‖ ≤ 2 from mem_closedBall_zero_iff.mp q.2.property)⟩
  exact ⟨w,unaryShellRadialChart_read_original T b n w q rfl⟩

theorem physicalRadialClosedDisk_two_eq_child (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    physicalRadialClosedDisk T b n 2 = signedTube T b (n+1) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (unaryShellRadialChart_child_iff T b n hu p).mpr hp
  · intro hx
    obtain ⟨p,rfl⟩ := unaryShellRadialChart_child_range T b n hu hx
    exact ⟨p,(unaryShellRadialChart_child_iff T b n hu p).mp hx,rfl⟩

/-- The full original grandchild has one uniform strict inward margin
under the inverse of this very same collar chart. -/
theorem exists_unaryRawInnerRadius (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 2 ∧ signedTube T b (n+2) ⊆ physicalRadialOpenDisk T b n r := by
  let X := signedTube T b (n+2)
  let c := unaryShellRadialChart T b n
  let e := (unaryShellRadialChart_openEmbedding T b n).isEmbedding.toHomeomorph
  let f : X → range c := fun x => ⟨x.val,unaryShellRadialChart_child_range T b n hu
    (interior_subset (signedTube_succ_interior T b (n+1) x.property))⟩
  let g : X → unaryRawRadialGuard T b n := e.symm ∘ f
  have hg : Continuous g := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hread (x : X) : c (g x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply (f x))
  let ρ : X → ℝ := fun x => ‖(g x).val.2‖
  have hρ : Continuous ρ := (continuous_snd.comp (continuous_subtype_val.comp hg)).norm
  have hlt (x : X) : ρ x < 2 := by
    apply (unaryShellRadialChart_childInterior_iff T b n hu (g x)).mp
    change c (g x) ∈ interior (signedTube T b (n+1))
    rw [hread]
    exact signedTube_succ_interior T b (n+1) x.property
  let : CompactSpace X := isCompact_iff_compactSpace.mp (signedTube_compact T b (n+2))
  have hne : (univ : Set X).Nonempty := by
    let p : Parameters := (0,⟨0,mem_closedBall_self (by norm_num)⟩)
    exact ⟨⟨stdPath T (n+2) (b.val (n+2)) p,⟨p,rfl⟩⟩,mem_univ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn hne hρ.continuousOn
  let r := (ρ x + 2) / 2
  have hrpos : 0 < r := by dsimp [r]; linarith [norm_nonneg (g x).val.2]
  have hrlt : r < 2 := by dsimp [r]; linarith [hlt x]
  refine ⟨r,hrpos,hrlt,?_⟩
  intro y hy
  let z : X := ⟨y,hy⟩
  refine ⟨g z,?_,hread z⟩
  change ρ z < r
  have hz : ρ z ≤ ρ x := hx (mem_univ z)
  dsimp [r]
  linarith [hlt x]

/-- A common real radial window between the compact actual grandchild
and the boundary, together with room on the original outside. -/
structure UnaryShellRadialWindow (T : LevelTree) (b : End T) (n : ℕ) where
  unary : T.kinkCount n (b.val n) = 1
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_lt : lower < 2
  upper_lt : 2 < upper
  upper_inside : rawRadialClosedDisk upper ⊆ unaryRawRadialGuard T b n
  grandchild_inside : signedTube T b (n+2) ⊆ physicalRadialOpenDisk T b n lower

theorem exists_unaryShellRadialWindow (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    Nonempty (UnaryShellRadialWindow T b n) := by
  obtain ⟨lower,hpos,hlo,hchild⟩ := exists_unaryRawInnerRadius T b n hu
  obtain ⟨upper,hup,hchart⟩ := exists_unaryRawOuterRadius T b n hu
  exact ⟨⟨hu,lower,upper,hpos,hlo,hup,hchart,hchild⟩⟩

end Poincare4D.ActualFrontier
