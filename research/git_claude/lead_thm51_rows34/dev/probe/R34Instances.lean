import R34Row4
import ZeroKinkCoreComplement

/-!
# LEAD-CL-THM51-R34, module 4: honest instances on the actual zero-kink tower

`zeroTree` is the tower whose only kinky handle has no kink: its finite stage is the literal block
`FiniteKinkPlumbing.Space zeroSign`, i.e. `D² × D²` in the coordinates
`ZeroKinkCoreComplement.wholeCoordinates`.

Terms delivered (all on the corrected carrier, all proved):
* `zeroInternal m n : InternalTower zeroTree m zeroTree n` — a genuinely smaller tower
  (`‖w‖ ≤ λ(‖z‖)·normalRadius`, `λ = 1` exactly on the attaching region).  NOT the identity.
* `zeroCompression m : TorusCompression (zeroTorus m)` — a torus in the actual complement
  `T − C₁` with its Lemma-4.2 cap; `zeroCompression m |>.sphere` is the surgered sphere.
* `zeroDiskFilling m : DiskFilling (zeroLongitude m)` — the cap as a disk filling of the longitude.
* `zeroRow3Output : Row3Output (carriedSpines zeroTree 2)` — DEGENERATE: the tower has no second
  stage, every family is empty.
* `constantMove` : `RelativeCoreMove` for EVERY tree (the trivial move, empty support).
* `zeroCleanCollar` — DEGENERATE: no port.
`linearTree` (one kink at every node) is the tree of the nondegenerate filling in `R34Transfer`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex rootVertex_unique)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContractR3
open Reembedding44.ZeroKinkCoreComplement (zeroSign BaseDisk NormalDisk wholeCoordinates)

/-! ## Two trees -/

/-- The tower with a single kinky handle without kinks. -/
def zeroTree : LevelTree where
  width := fun d => match d with | 0 => 1 | _+1 => 0
  width_zero := rfl
  kinkCount := fun _ _ => 0
  sign := fun _ _ => zeroSign
  children := fun _ =>
    ⟨fun v => Fin.elim0 v,fun a => Fin.elim0 a.2,fun v => Fin.elim0 v,fun a => Fin.elim0 a.2⟩

/-- The unramified tower: one positive kink at every node. -/
def linearTree : LevelTree where
  width := fun _ => 1
  width_zero := rfl
  kinkCount := fun _ _ => 1
  sign := fun _ _ _ => false
  children := fun _ =>
    ⟨fun v => ⟨v,0⟩,fun a => a.1,fun _ => rfl,
      fun _ => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩

theorem linearTree_noTerminal : CoreCassonTarget.NoTerminalVertices linearTree :=
  fun _ _ => Nat.one_pos

theorem linearTree_lowNonterminal (m : ℕ) : LowNonterminal linearTree m :=
  fun _ _ _ => Nat.one_pos

/-! ## The zero-kink stage is the literal block -/

/-- The root block of the zero tower in its finite stage. -/
def zeroRoot (m : ℕ) : C(FiniteKinkPlumbing.Space zeroSign,Stage zeroTree m) :=
  blockIn zeroTree m 0 (Nat.zero_le _) (rootVertex zeroTree)

theorem zeroRoot_injective (m : ℕ) : Function.Injective (zeroRoot m) :=
  blockIn_injective zeroTree m 0 (Nat.zero_le _) (rootVertex zeroTree)

theorem zeroRoot_surjective (m : ℕ) : Function.Surjective (zeroRoot m) := by
  rintro ⟨x,hx⟩
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
  rcases d with ⟨_ | d,hlt⟩
  · have hv := rootVertex_unique zeroTree v
    subst hv
    exact ⟨p,Subtype.ext hp⟩
  · exact Fin.elim0 v

/-- The finite stage of the zero tower IS the block. -/
def zeroStage (m : ℕ) : FiniteKinkPlumbing.Space zeroSign ≃ₜ Stage zeroTree m :=
  (Equiv.ofBijective (zeroRoot m) ⟨zeroRoot_injective m,zeroRoot_surjective m⟩).toHomeomorphOfContinuousClosed
    (zeroRoot m).continuous (zeroRoot m).continuous.isClosedMap

/-- Disk-bundle coordinates on the finite stage of the zero tower. -/
def coords (m : ℕ) : Stage zeroTree m ≃ₜ BaseDisk × NormalDisk :=
  (zeroStage m).symm.trans wholeCoordinates

theorem coords_zeroRoot (m : ℕ) (q : FiniteKinkPlumbing.Space zeroSign) :
    coords m (zeroRoot m q) = wholeCoordinates q := by
  change wholeCoordinates ((zeroStage m).symm (zeroStage m q)) = _
  rw [Homeomorph.symm_apply_apply]

theorem coords_symm (m : ℕ) (p : BaseDisk × NormalDisk) :
    (coords m).symm p = zeroRoot m (wholeCoordinates.symm p) := rfl

theorem outside_surjective : Function.Surjective (FiniteKinkPlumbing.outsideInclusion zeroSign) := by
  intro x
  have hx : x ∈ range (FiniteKinkPlumbing.localsInclusion zeroSign) ∪
      range (FiniteKinkPlumbing.outsideInclusion zeroSign) := by
    rw [FiniteKinkPlumbing.inclusions_cover]
    exact mem_univ x
  rcases hx with ⟨⟨k,p⟩,_⟩ | hx
  · exact Fin.elim0 k
  · exact hx

theorem whole_outside (p : FiniteKinkPorts.Outside 0) :
    ((wholeCoordinates (FiniteKinkPlumbing.outsideInclusion zeroSign p)).1 : ℂ) = (p.1 : ℂ) ∧
    (wholeCoordinates (FiniteKinkPlumbing.outsideInclusion zeroSign p)).2 = p.2 := by
  have hb : (p.1 : ℂ) ∈ closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 0) := p.1.property.1
  have he : FiniteKinkPlumbing.outsideInclusion zeroSign p =
      wholeCoordinates.symm (⟨(p.1 : ℂ),hb⟩,p.2) := rfl
  rw [he,Homeomorph.apply_symm_apply]
  exact ⟨rfl,rfl⟩

/-! ## The shrinking map -/

/-- The scale `λ(z) = (1 + ‖z‖/R)/2`: equal to `1` exactly on the attaching circle. -/
def scale (z : BaseDisk) : ℝ := (1 + ‖(z : ℂ)‖ / FiniteKinkPorts.outerRadius 0) / 2

theorem scale_bounds (z : BaseDisk) : 0 < scale z ∧ scale z ≤ 1 := by
  have hR := FiniteKinkPorts.outerRadius_pos 0
  have hz : ‖(z : ℂ)‖ ≤ FiniteKinkPorts.outerRadius 0 := mem_closedBall_zero_iff.mp z.property
  have h0 : 0 ≤ ‖(z : ℂ)‖ / FiniteKinkPorts.outerRadius 0 := div_nonneg (norm_nonneg _) hR.le
  have h1 : ‖(z : ℂ)‖ / FiniteKinkPorts.outerRadius 0 ≤ 1 := (div_le_one hR).mpr hz
  unfold scale
  constructor <;> linarith

theorem scale_eq_one_iff (z : BaseDisk) : scale z = 1 ↔ ‖(z : ℂ)‖ = FiniteKinkPorts.outerRadius 0 := by
  have hR := FiniteKinkPorts.outerRadius_pos 0
  unfold scale
  constructor
  · intro h
    have h1 : ‖(z : ℂ)‖ / FiniteKinkPorts.outerRadius 0 = 1 := by linarith
    exact (div_eq_one_iff_eq hR.ne').mp h1
  · intro h
    rw [h,div_self hR.ne']
    norm_num

theorem continuous_scale : Continuous scale := by
  unfold scale
  fun_prop

/-- `(z,w) ↦ (z,λ(z)·w)`. -/
def shrink (p : BaseDisk × NormalDisk) : BaseDisk × NormalDisk :=
  (p.1,⟨scale p.1 • (p.2 : ℂ),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (scale_bounds p.1).1.le]
    have hw : ‖(p.2 : ℂ)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp p.2.property
    nlinarith [(scale_bounds p.1).1,(scale_bounds p.1).2,norm_nonneg (p.2 : ℂ)]⟩)

theorem continuous_shrink : Continuous shrink :=
  continuous_fst.prodMk (Continuous.subtype_mk
    ((continuous_scale.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)) _)

theorem shrink_injective : Function.Injective shrink := by
  rintro ⟨z,w⟩ ⟨z',w'⟩ h
  have hz : z = z' := congrArg Prod.fst h
  subst hz
  have hw : scale z • (w : ℂ) = scale z • (w' : ℂ) := congrArg (fun q => ((q.2 : NormalDisk) : ℂ)) h
  exact Prod.ext rfl (Subtype.ext (smul_right_injective ℂ (scale_bounds z).1.ne' hw))

theorem shrink_fixed (p : BaseDisk × NormalDisk)
    (h : ‖(p.1 : ℂ)‖ = FiniteKinkPorts.outerRadius 0) : shrink p = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change scale p.1 • (p.2 : ℂ) = p.2
  rw [(scale_eq_one_iff p.1).mpr h,one_smul]

theorem shrink_norm (p : BaseDisk × NormalDisk) :
    ‖((shrink p).2 : ℂ)‖ ≤ scale (shrink p).1 * normalRadius := by
  change ‖scale p.1 • (p.2 : ℂ)‖ ≤ scale p.1 * normalRadius
  rw [norm_smul,Real.norm_of_nonneg (scale_bounds p.1).1.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.property) (scale_bounds p.1).1.le

/-! ## The root mark and the physical boundary in coordinates -/

theorem zero_rootMark (m : ℕ) (a : RootTorus zeroTree) :
    rootMark zeroTree m a = zeroRoot m (FiniteCorrectedOuterMark.correctedMark zeroSign a) := rfl

theorem outerMark_coords (b : FiniteKinkPorts.OuterTorus 0) :
    ‖((wholeCoordinates (FiniteKinkPlumbing.outerMark zeroSign b)).1 : ℂ)‖ =
      FiniteKinkPorts.outerRadius 0 := by
  change ‖((wholeCoordinates (FiniteKinkPlumbing.outsideInclusion zeroSign
    (FiniteKinkPorts.outerMark b))).1 : ℂ)‖ = _
  rw [(whole_outside _).1]
  exact mem_sphere_zero_iff_norm.mp b.1.property

theorem rootMark_coords (m : ℕ) (a : RootTorus zeroTree) :
    ‖((coords m (rootMark zeroTree m a)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius 0 := by
  rw [zero_rootMark,coords_zeroRoot]
  have hm : FiniteCorrectedOuterMark.correctedMark zeroSign a ∈
      range (FiniteKinkPlumbing.outerMark zeroSign) := by
    rw [← FiniteCorrectedOuterMark.range_correctedMark]
    exact mem_range_self a
  obtain ⟨b,hb⟩ := hm
  rw [← hb]
  exact outerMark_coords b

theorem mem_rootMark_of_rim (m : ℕ) (x : Stage zeroTree m)
    (h : ‖((coords m x).1 : ℂ)‖ = FiniteKinkPorts.outerRadius 0) :
    x ∈ range (rootMark zeroTree m) := by
  obtain ⟨q,rfl⟩ := zeroRoot_surjective m x
  obtain ⟨p,rfl⟩ := outside_surjective q
  rw [coords_zeroRoot,(whole_outside p).1] at h
  have hq : FiniteKinkPlumbing.outsideInclusion zeroSign p ∈
      range (FiniteCorrectedOuterMark.correctedMark zeroSign) := by
    rw [FiniteCorrectedOuterMark.range_correctedMark]
    exact ⟨(⟨(p.1 : ℂ),mem_sphere_zero_iff_norm.mpr h⟩,p.2),rfl⟩
  obtain ⟨a,ha⟩ := hq
  exact ⟨a,by rw [zero_rootMark,ha]⟩

theorem physicalBoundary_coords (m : ℕ) (x : Stage zeroTree m) (hx : x ∈ physicalBoundary zeroTree m) :
    ‖((coords m x).1 : ℂ)‖ = FiniteKinkPorts.outerRadius 0 ∨ ‖((coords m x).2 : ℂ)‖ = normalRadius := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx.1
  obtain ⟨v,q,hq,rfl⟩ := mem_iUnion.mp hd
  rcases d with ⟨_ | d,hlt⟩
  · have hv := rootVertex_unique zeroTree v
    subst hv
    obtain ⟨p,rfl⟩ := outside_surjective q
    have hp := (FiniteKinkBoundary.outsideBoundary_iff p).mp
      ((FiniteKinkBoundary.outsideInclusion_mem_iff zeroSign p).mp hq)
    change ‖((coords m (zeroRoot m _)).1 : ℂ)‖ = _ ∨ ‖((coords m (zeroRoot m _)).2 : ℂ)‖ = _
    rw [coords_zeroRoot,(whole_outside p).1,(whole_outside p).2]
    exact hp
  · exact Fin.elim0 v

theorem rootMark_mem_physicalBoundary (m : ℕ) (a : RootTorus zeroTree) :
    rootMark zeroTree m a ∈ physicalBoundary zeroTree m := by
  constructor
  · refine mem_iUnion.mpr ⟨⟨0,Nat.succ_pos m⟩,mem_iUnion.mpr ⟨rootVertex zeroTree,
      FiniteCorrectedOuterMark.correctedMark zeroSign a,?_,rfl⟩⟩
    have hm : FiniteCorrectedOuterMark.correctedMark zeroSign a ∈
        range (FiniteKinkPlumbing.outerMark zeroSign) := by
      rw [← FiniteCorrectedOuterMark.range_correctedMark]
      exact mem_range_self a
    obtain ⟨b,hb⟩ := hm
    rw [← hb]
    apply (FiniteKinkBoundary.outsideInclusion_mem_iff zeroSign (FiniteKinkPorts.outerMark b)).mpr
    exact (FiniteKinkBoundary.outsideBoundary_iff _).mpr
      (Or.inl (mem_sphere_zero_iff_norm.mp b.1.property))
  · intro hs
    obtain ⟨d,hd⟩ := mem_iUnion.mp hs
    obtain ⟨c,-⟩ := mem_iUnion.mp hd
    exact Fin.elim0 c.2

/-! ## Instance 1: a genuinely smaller internal tower -/

/-- The internal map in coordinates. -/
def zeroInto (m n : ℕ) : C(Stage zeroTree n,Stage zeroTree m) :=
  ⟨fun x => (coords m).symm (shrink (coords n x)),
    (coords m).symm.continuous.comp (continuous_shrink.comp (coords n).continuous)⟩

theorem zeroInto_coords (m n : ℕ) (x : Stage zeroTree n) :
    coords m (zeroInto m n x) = shrink (coords n x) := (coords m).apply_symm_apply _

theorem zeroInto_rootMark (m n : ℕ) (a : RootTorus zeroTree) :
    zeroInto m n (rootMark zeroTree n a) = rootMark zeroTree m a := by
  change (coords m).symm (shrink (coords n (rootMark zeroTree n a))) = _
  rw [shrink_fixed _ (rootMark_coords n a),zero_rootMark,coords_zeroRoot,coords_symm,
    Homeomorph.symm_apply_apply,zero_rootMark]

/-- **Honest instance.** The zero tower of height `n+1` inside the zero tower of height `m+1`,
strictly thinner away from the attaching region. -/
def zeroInternal (m n : ℕ) : InternalTower zeroTree m zeroTree n where
  into := zeroInto m n
  embedding := ((zeroInto m n).continuous.isClosedEmbedding (fun x y h =>
    (coords n).injective (shrink_injective ((coords m).symm.injective h)))).isEmbedding
  rootKinks_eq := rfl
  root_eq := fun a => zeroInto_rootMark m n a
  boundary_meet := by
    apply Subset.antisymm
    · rintro x ⟨⟨y,rfl⟩,hb⟩
      apply mem_rootMark_of_rim
      have hn := shrink_norm (coords n y)
      rw [← zeroInto_coords m n y] at hn
      rcases physicalBoundary_coords m _ hb with h | h
      · exact h
      · rw [h] at hn
        have hs := scale_bounds (coords m (zeroInto m n y)).1
        have hr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
        exact (scale_eq_one_iff _).mp (le_antisymm hs.2 (by nlinarith))
    · rintro x ⟨a,rfl⟩
      exact ⟨⟨rootMark zeroTree n a,zeroInto_rootMark m n a⟩,rootMark_mem_physicalBoundary m a⟩

/-- The instance is not the identity: the internal tower misses a point of the old tower. -/
theorem zeroInternal_proper (m n : ℕ) : ∃ x : Stage zeroTree m, x ∉ range (zeroInternal m n).into := by
  have hr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let p : BaseDisk × NormalDisk :=
    (⟨0,by simp [(FiniteKinkPorts.outerRadius_pos 0).le]⟩,
      ⟨(normalRadius : ℂ),by simp⟩)
  refine ⟨(coords m).symm p,?_⟩
  rintro ⟨y,hy⟩
  have hn := shrink_norm (coords n y)
  rw [← zeroInto_coords m n y] at hn
  have he : coords m (zeroInto m n y) = p := by
    change coords m ((zeroInternal m n).into y) = p
    rw [hy,Homeomorph.apply_symm_apply]
  rw [he] at hn
  have hs : scale p.1 = 1/2 := by simp [scale,p]
  have hw : ‖((p.2 : NormalDisk) : ℂ)‖ = normalRadius := by simp [p]
  rw [hs,hw] at hn
  linarith

/-- The cores agree: `C¹₁ = C⁰₁` (agreement at the only level). -/
theorem lowerSpine_zero_coords (m : ℕ) (D : Spines zeroTree m) (x : Stage zeroTree m) :
    x ∈ lowerSpine D 0 ↔ ((coords m x).2 : ℂ) = 0 := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      obtain ⟨v,z,rfl⟩ := mem_iUnion.mp hd
      rcases d with ⟨_ | d,hlt⟩
      · have hv := rootVertex_unique zeroTree v
        subst hv
        change ((coords m (zeroRoot m _)).2 : ℂ) = 0
        rw [coords_zeroRoot]
        exact (Reembedding44.ZeroKinkCoreComplement.mem_core_iff _).mp (mem_range_self z)
      · simp at hlt
    · obtain ⟨d,-⟩ := mem_iUnion.mp hx
      exact Fin.elim0 d
  · intro h
    obtain ⟨q,rfl⟩ := zeroRoot_surjective m x
    rw [coords_zeroRoot] at h
    obtain ⟨z,hz⟩ := (Reembedding44.ZeroKinkCoreComplement.mem_core_iff q).mpr h
    exact Or.inl (mem_iUnion.mpr ⟨⟨0,Nat.succ_pos 0⟩,mem_iUnion.mpr ⟨rootVertex zeroTree,z,by
      change zeroRoot m _ = zeroRoot m q
      rw [← hz]
      rfl⟩⟩)

theorem zeroInternal_agreement (m n : ℕ) (D : Spines zeroTree m) (D' : Spines zeroTree n) :
    (zeroInternal m n).Agreement D D' 0 (Nat.zero_le _) (Nat.zero_le _) := by
  have hpos : ∀ z : BaseDisk, scale z ≠ 0 := fun z => (scale_bounds z).1.ne'
  apply Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    apply (lowerSpine_zero_coords m D _).mpr
    change ((coords m (zeroInto m n y)).2 : ℂ) = 0
    rw [zeroInto_coords]
    change scale (coords n y).1 • ((coords n y).2 : ℂ) = 0
    rw [(lowerSpine_zero_coords n D' y).mp hy,smul_zero]
  · intro x hx
    have h0 := (lowerSpine_zero_coords m D x).mp hx
    refine ⟨(coords n).symm (coords m x),?_,?_⟩
    · apply (lowerSpine_zero_coords n D' _).mpr
      rw [Homeomorph.apply_symm_apply]
      exact h0
    · apply (coords m).injective
      change coords m (zeroInto m n _) = _
      rw [zeroInto_coords,Homeomorph.apply_symm_apply]
      refine Prod.ext rfl (Subtype.ext ?_)
      change scale (coords m x).1 • ((coords m x).2 : ℂ) = (coords m x).2
      rw [h0,smul_zero]

/-! ## Instance 2: a compressed torus in the actual complement `T − C₁` -/

/-- A point of the actual complement from coordinates with nonzero normal part. -/
def offCore (m : ℕ) (p : BaseDisk × NormalDisk) (h : (p.2 : ℂ) ≠ 0) :
    SpineComplement (carriedSpines zeroTree m) 0 :=
  ⟨(coords m).symm p,fun hx => h (by
    have := (lowerSpine_zero_coords m _ _).mp hx
    rwa [Homeomorph.apply_symm_apply] at this)⟩

theorem half_normal_pos : (0 : ℝ) < normalRadius / 2 := by norm_num [normalRadius]

/-- Base point `2z`, `‖z‖ ≤ 1`. -/
def baseOf (z : UnitDisk) : BaseDisk :=
  ⟨(2 : ℝ) • (z : ℂ),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num)]
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have : FiniteKinkPorts.outerRadius 0 = 4 := by norm_num [FiniteKinkPorts.outerRadius]
    rw [this]
    linarith⟩

/-- Normal point `(normalRadius/2)·w`, `‖w‖ = 1`. -/
def normalOf (w : S1) : NormalDisk :=
  ⟨(normalRadius / 2) • (w : ℂ),by
    rw [mem_closedBall_zero_iff,norm_smul,mem_sphere_zero_iff_norm.mp w.property,mul_one,
      Real.norm_of_nonneg half_normal_pos.le]
    linarith [half_normal_pos]⟩

theorem normalOf_ne (w : S1) : ((normalOf w : NormalDisk) : ℂ) ≠ 0 := by
  change (normalRadius / 2) • (w : ℂ) ≠ 0
  have hw : (w : ℂ) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.mp w.property
    rw [h,norm_zero] at this
    exact zero_ne_one this
  exact smul_ne_zero half_normal_pos.ne' hw

theorem continuous_baseOf : Continuous baseOf := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.const_smul (2 : ℝ)

theorem continuous_normalOf : Continuous normalOf := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.const_smul (normalRadius / 2)

/-- The torus in coordinates. -/
def torusCoord (p : S1 × S1) : BaseDisk × NormalDisk := (baseOf (rim p.1),normalOf p.2)

/-- The cap in coordinates. -/
def capCoord (z : UnitDisk) : BaseDisk × NormalDisk := (baseOf z,normalOf one)

theorem continuous_torusCoord : Continuous torusCoord :=
  (continuous_baseOf.comp (continuous_rim.comp continuous_fst)).prodMk
    (continuous_normalOf.comp continuous_snd)

theorem continuous_capCoord : Continuous capCoord := continuous_baseOf.prodMk continuous_const

/-- The torus `(u,w) ↦ (2u,(normalRadius/2)·w)` around the actual core. -/
def zeroTorus (m : ℕ) : C(S1 × S1,SpineComplement (carriedSpines zeroTree m) 0) where
  toFun p := offCore m (torusCoord p) (normalOf_ne p.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (coords m).symm.continuous.comp continuous_torusCoord

/-- **Honest instance.** The longitude of the torus bounds the parallel copy of the core disk. -/
def zeroCompression (m : ℕ) : TorusCompression (zeroTorus m) where
  phase := one
  cap :=
    { toFun := fun z => offCore m (capCoord z) (normalOf_ne one)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (coords m).symm.continuous.comp continuous_capCoord }
  cap_boundary := fun _ => rfl

/-- The longitude `u ↦ (2u,(normalRadius/2)·1)` of the torus. -/
def zeroLongitude (m : ℕ) : C(S1,SpineComplement (carriedSpines zeroTree m) 0) :=
  (zeroTorus m).comp ⟨fun u => (u,one),continuous_id.prodMk continuous_const⟩

/-- **Honest instance.** The cap is a disk filling of the longitude in the actual complement. -/
def zeroDiskFilling (m : ℕ) : DiskFilling (zeroLongitude m) where
  disk := (zeroCompression m).cap
  boundary_eq := fun _ => rfl

/-- The surgered sphere of the instance, in the actual complement. -/
def zeroSphere (m : ℕ) : C(CylinderSphere,SpineComplement (carriedSpines zeroTree m) 0) :=
  (zeroCompression m).sphere

/-! ## Instance 3: the row-3 output of the zero tower (degenerate) -/

/-- DEGENERATE: the zero tower has no second stage. -/
def zeroRow3Output : Row3Output (carriedSpines zeroTree 2) where
  filling := fun v => Fin.elim0 v
  torus := fun v _ => Fin.elim0 v
  torus_eq := fun v _ _ => Fin.elim0 v
  compression := fun v _ => Fin.elim0 v
  dualCap := fun v _ => Fin.elim0 v
  dualCap_boundary := fun v _ _ => Fin.elim0 v

/-! ## Instance 4: the trivial relative move, for every tree -/

/-- The constant move with empty support. -/
def constantMove {T : LevelTree} {m : ℕ} (D : Spines T m) (j : Fin (m+1)) (d : ℕ) (hd : d ≤ m)
    (v : Vertex T d) : RelativeCoreMove D j d hd v where
  move := ⟨fun p => blockIn T m d hd v (FiniteKinkCore.coreDisk (T.sign d v) p.2),
    (blockIn T m d hd v).continuous.comp ((FiniteKinkCore.coreDisk (T.sign d v)).continuous.comp
      continuous_snd)⟩
  start_eq := fun _ => rfl
  support := ∅
  support_compact := isCompact_empty
  support_interior := fun _ h => absurd h (notMem_empty _)
  fixed := fun _ _ _ => rfl
  off_spine := fun _ _ h => absurd h (notMem_empty _)
  off_boundary := fun _ _ h => absurd h (notMem_empty _)

/-! ## Instance 5: the clean collar of the zero internal tower (degenerate) -/

/-- DEGENERATE: the zero tower has no port. -/
def zeroCleanCollar (m n d : ℕ) (hd : d ≤ m) : CleanCollar (zeroInternal m n) d hd where
  annuli := fun a => Fin.elim0 a.2
  disjoint := fun a _ _ => Fin.elim0 a.2
  other_torus := fun a _ _ => Fin.elim0 a.2

end Poincare4D.Thm51Rows34
