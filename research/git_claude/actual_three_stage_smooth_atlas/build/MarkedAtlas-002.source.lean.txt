import BlockAtlas

/-!
# CL-ACTUAL-THREE-STAGE-SMOOTH-ATLAS, CP4: the depth-1 marked smooth structure on the ORIGINAL complement

`depthOneMarkedAtlas_holds : depthOneMarkedAtlasTarget`.

- **`W` (`depthOneSet`).** The points of `ThreeStageLowSpineComplement T` of the form `blockIn T 1 v p` with
  `p` off the physical boundary of the actual block `v`.
  - `W` is open by the proved quotient openness `TorusNeighborhood.isOpen_blockIn_image`.
  - It contains every non-boundary point of block `v` off the spine, by definition.
- **Charts (`wFamily`).** Each CP3 block chart is restricted to the part off the spine and pushed through
  `blockIn`.
  - The spine is compact, hence closed (`isCompact_lowSpine`).
  - `blockIn` composed with an open embedding with non-boundary range is an open embedding
    (`isOpenEmbedding_blockIn_comp`). This uses the proved `isEmbedding_blockIn` and `isOpen_blockIn_image`.
  - Transitions are the CP3 transitions, by injectivity of `blockIn`.
  - The generic CP3 machinery gives the half-space atlas, smoothness and interiority.
- **Marked chart (`markedChart`).** The annulus `|‖p_i‖ − 1| < collarWidth/2` is mapped by
  `markFwd = (c + tw(rs (faceRadius − 1) p₂), tw(rs (innerRadius − 1) p₁))`, where `rs a` shifts the
  modulus by `a`. This lands in the right-port disk chart of kink `j`.
  - The inverse is `markInv`; both are smooth.
  - The value is literally `innerOpenPoint T v j (annulusMark p)` (`gMap_markFwd`). The realization
    `(rs (innerRadius − 1) p₁, rs (faceRadius − 1) p₂)` is `collarAmbient (p₁/‖p₁‖, p₂/‖p₂‖)` with radial
    parameters `innerCentre + (‖p₁‖ − 1, ‖p₂‖ − 1)`. This is the affine rescaling with slope `1` that fixes
    the unit torus.
  - Off-spine membership is the proved `innerChart_holds`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open TorusNeighborhood (innerOpenPoint collarWidth unitDir)

/-! ### The low spine is closed -/

theorem isCompact_lowSpine (T : LevelTree) : IsCompact (lowSpine T) := by
  unfold lowSpine ThreeStageMeridian.coreImage
  refine ((isCompact_iUnion fun u => ?_).union (isCompact_iUnion fun v => ?_)).union
    (isCompact_iUnion fun w => isCompact_range (ThreeStageMeridian.attachCylinder T w).continuous)
  · exact (isCompact_range (FiniteKinkCore.coreDisk _).continuous).image (blockIn T 0 u).continuous
  · exact (isCompact_range (FiniteKinkCore.coreDisk _).continuous).image (blockIn T 1 v).continuous

theorem isClosed_lowSpine (T : LevelTree) : IsClosed (lowSpine T) := (isCompact_lowSpine T).isClosed

/-! ### The open set `W` of block `v` in the original complement, and its charts -/

section depthOne

variable (T : LevelTree) (v : Vertex T 1)

/-- The non-boundary points of the actual block `v`, as an open set of the original complement. -/
def depthOneSet : Set (ThreeStageLowSpineComplement T) :=
  Subtype.val ⁻¹' (blockIn T 1 v '' blockInterior (T.sign 1 v))

theorem isOpen_depthOneSet : IsOpen (depthOneSet T v) :=
  (TorusNeighborhood.isOpen_blockIn_image T v _ (isOpen_blockInterior _) (fun _ hp => hp)).preimage
    continuous_subtype_val

theorem blockIn_mem_prefix (x : FiniteKinkPlumbing.Space (T.sign 1 v)) : blockIn T 1 v x ∈ threeStagePrefix T :=
  mem_iUnion.mpr ⟨⟨1, by norm_num⟩, mem_iUnion.mpr ⟨v, mem_range_self _⟩⟩

/-- An open embedding into the actual block with non-boundary range stays an open embedding into the
quotient. -/
theorem isOpenEmbedding_blockIn_comp {X : Type*} [TopologicalSpace X] {φ : X → FiniteKinkPlumbing.Space (T.sign 1 v)}
    (hφ : IsOpenEmbedding φ) (hr : range φ ⊆ blockInterior (T.sign 1 v)) : IsOpenEmbedding (blockIn T 1 v ∘ φ) := by
  refine ⟨(DistinguishedTorus.isEmbedding_blockIn T 1 v).comp hφ.isEmbedding, ?_⟩
  rw [range_comp]
  exact TorusNeighborhood.isOpen_blockIn_image T v _ hφ.isOpen_range (fun p hp => hr hp)

/-- The quotient value of a block chart. -/
def gMap (i : Option (Label (T.kinkCount 1 v))) (x : blockSrc i) : BlockUnion T :=
  blockIn T 1 v (blockMap (T.sign 1 v) i x).val

theorem isOpenEmbedding_gMap (i : Option (Label (T.kinkCount 1 v))) : IsOpenEmbedding (gMap T v i) := by
  have h := (blockFamily (T.sign 1 v)).emb i
  have h' : IsOpenEmbedding (Subtype.val ∘ blockMap (T.sign 1 v) i) :=
    (isOpen_blockInterior _).isOpenEmbedding_subtypeVal.comp h
  exact isOpenEmbedding_blockIn_comp T v h' (by rintro _ ⟨x, rfl⟩; exact (blockMap _ i x).2)

/-- Chart sources: the block chart sources, off the spine. -/
def wSrc (i : Option (Label (T.kinkCount 1 v))) : Set Ambient :=
  Subtype.val '' (gMap T v i ⁻¹' (lowSpine T)ᶜ)

theorem wSrc_sub (i : Option (Label (T.kinkCount 1 v))) : wSrc T v i ⊆ blockSrc i := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem mem_wSrc {i : Option (Label (T.kinkCount 1 v))} {p : Ambient} (hp : p ∈ wSrc T v i) :
    gMap T v i ⟨p, wSrc_sub T v i hp⟩ ∉ lowSpine T := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact hx

theorem isOpen_wSrc (i : Option (Label (T.kinkCount 1 v))) : IsOpen (wSrc T v i) :=
  ((blockFamily (T.sign 1 v)).isOpen_src i).isOpenMap_subtype_val _
    ((isClosed_lowSpine T).isOpen_compl.preimage (isOpenEmbedding_gMap T v i).continuous)

/-- The chart indices with nonempty source. -/
abbrev WIndex := {i : Option (Label (T.kinkCount 1 v)) // (wSrc T v i).Nonempty}

/-- Chart maps into `W`. -/
def wMap (i : WIndex T v) (p : wSrc T v i.1) : depthOneSet T v :=
  ⟨⟨gMap T v i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩,
      blockIn_mem_prefix T v _, mem_wSrc T v p.2⟩,
    (blockMap (T.sign 1 v) i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩).val,
      (blockMap (T.sign 1 v) i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩).2, rfl⟩

theorem continuous_wMap (i : WIndex T v) : Continuous (wMap T v i) :=
  (((isOpenEmbedding_gMap T v i.1).continuous.comp
    ((continuous_subtype_val).subtype_mk _)).subtype_mk _).subtype_mk _

theorem wFamily : SmoothFamily (fun i : WIndex T v => wSrc T v i.1) (wMap T v) where
  isOpen_src i := isOpen_wSrc T v i.1
  nonempty i := i.2.to_subtype
  emb i := by
    have hr : IsOpenEmbedding (fun p : wSrc T v i.1 => gMap T v i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩) := by
      have hin : IsOpenEmbedding (fun p : wSrc T v i.1 => (⟨p.1, wSrc_sub T v i.1 p.2⟩ : blockSrc i.1)) := by
        refine ⟨?_, ?_⟩
        · exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
            IsEmbedding.subtypeVal
        · have : range (fun p : wSrc T v i.1 => (⟨p.1, wSrc_sub T v i.1 p.2⟩ : blockSrc i.1)) =
              Subtype.val ⁻¹' wSrc T v i.1 := by
            ext x
            constructor
            · rintro ⟨p, rfl⟩; exact p.2
            · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
          rw [this]
          exact (isOpen_wSrc T v i.1).preimage continuous_subtype_val
      exact (isOpenEmbedding_gMap T v i.1).comp hin
    have hv : (fun w : depthOneSet T v => ((w : ThreeStageLowSpineComplement T) : BlockUnion T)) ∘ wMap T v i =
        fun p : wSrc T v i.1 => gMap T v i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩ := rfl
    refine ⟨IsEmbedding.of_comp (continuous_wMap T v i) (continuous_subtype_val.comp continuous_subtype_val)
      (hv ▸ hr.isEmbedding), ?_⟩
    have : range (wMap T v i) = (fun w : depthOneSet T v => ((w : ThreeStageLowSpineComplement T) : BlockUnion T)) ⁻¹'
        range (fun p : wSrc T v i.1 => gMap T v i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩) := by
      ext w
      constructor
      · rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩
      · rintro ⟨p, hp⟩
        exact ⟨p, Subtype.ext (Subtype.ext hp)⟩
    rw [this]
    exact hr.isOpen_range.preimage (continuous_subtype_val.comp continuous_subtype_val)
  cover w := by
    obtain ⟨x, hx, hxw⟩ := w.2
    obtain ⟨i, q, hq⟩ := (blockFamily (T.sign 1 v)).cover ⟨x, hx⟩
    have hsp : gMap T v i q ∉ lowSpine T := by
      change blockIn T 1 v (blockMap (T.sign 1 v) i q).val ∉ lowSpine T
      rw [hq]
      change blockIn T 1 v x ∉ lowSpine T
      rw [hxw]
      exact w.1.2.2
    have hm : q.1 ∈ wSrc T v i := ⟨q, hsp, rfl⟩
    refine ⟨⟨i, ⟨q.1, hm⟩⟩, ⟨q.1, hm⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change blockIn T 1 v (blockMap (T.sign 1 v) i ⟨q.1, _⟩).val = _
    have : (⟨q.1, wSrc_sub T v i hm⟩ : blockSrc i) = q := rfl
    rw [this, hq]
    exact hxw
  trans i j := by
    obtain ⟨τ, hτ, hτeq⟩ := (blockFamily (T.sign 1 v)).trans i.1 j.1
    refine ⟨τ, hτ, fun p q hpq => ?_⟩
    have h1 : gMap T v i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩ = gMap T v j.1 ⟨q.1, wSrc_sub T v j.1 q.2⟩ :=
      congrArg (fun w : depthOneSet T v => ((w : ThreeStageLowSpineComplement T) : BlockUnion T)) hpq
    have h2 := (DistinguishedTorus.isEmbedding_blockIn T 1 v).injective h1
    exact hτeq _ _ (Subtype.ext h2)

end depthOne

/-! ### The marked annular chart -/

/-- Shift the modulus of `z` by `a`, keeping its direction. -/
def rs (a : ℝ) (z : ℂ) : ℂ := ((a + ‖z‖) / ‖z‖) • z

theorem norm_rs {a : ℝ} {z : ℂ} (hz : z ≠ 0) (ha : 0 ≤ a + ‖z‖) : ‖rs a z‖ = a + ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [rs, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg ha, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']

theorem rs_ne_zero {a : ℝ} {z : ℂ} (hz : z ≠ 0) (ha : 0 < a + ‖z‖) : rs a z ≠ 0 := by
  intro h
  have := norm_rs hz ha.le
  rw [h, norm_zero] at this
  linarith

theorem rs_rs {a b : ℝ} {z : ℂ} (hz : z ≠ 0) (hb : 0 < b + ‖z‖) : rs a (rs b z) = rs (a + b) z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : ‖((b + ‖z‖) / ‖z‖) • z‖ = b + ‖z‖ := norm_rs hz hb.le
  unfold rs
  rw [h1, smul_smul]
  congr 1
  field_simp
  ring

theorem rs_zero {z : ℂ} (hz : z ≠ 0) : rs 0 z = z := by
  rw [rs, zero_add, div_self (norm_ne_zero_iff.mpr hz), one_smul]

theorem contDiffAt_rs (a : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (rs a) z := by
  unfold rs
  exact ((contDiffAt_const.add (contDiffAt_norm ℝ hz)).div (contDiffAt_norm ℝ hz)
    (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

theorem rs_eq_dir {a : ℝ} {z : ℂ} (hz : z ≠ 0) : rs a z = (a + ‖z‖) • (z / (‖z‖ : ℂ)) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [rs, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp

/-- The forward marking map into the right-port disk coordinates. -/
def markFwd (neg : Bool) (c : ℂ) (p : Ambient) : Ambient :=
  (c + KinkyPlumbing.planeTwist neg (rs (ThreeStageMeridian.faceRadius - 1) p.2),
    KinkyPlumbing.planeTwist neg (rs (TorusNeighborhood.innerRadius - 1) p.1))

/-- Its inverse. -/
def markInv (neg : Bool) (c : ℂ) (q : Ambient) : Ambient :=
  (rs (1 - TorusNeighborhood.innerRadius) (KinkyPlumbing.planeTwist neg q.2),
    rs (1 - ThreeStageMeridian.faceRadius) (KinkyPlumbing.planeTwist neg (q.1 - c)))

theorem radii_vals : normalRadius = 1 / 8 ∧ collarWidth = 1 / 32 ∧ TorusNeighborhood.innerRadius = 7 / 64 ∧
    ThreeStageMeridian.faceRadius = 3 / 16 ∧ portRadius = 1 / 4 := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · rw [TorusNeighborhood.innerRadius]; norm_num [normalRadius, collarWidth]
  · rw [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap]; norm_num [normalRadius, portRadius]

theorem annulus_facts {p : Ambient} (hp : p ∈ annulus (collarWidth / 2)) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 0 < TorusNeighborhood.innerRadius - 1 + ‖p.1‖ ∧
    TorusNeighborhood.innerRadius - 1 + ‖p.1‖ < normalRadius ∧ 0 < ThreeStageMeridian.faceRadius - 1 + ‖p.2‖ ∧
    ThreeStageMeridian.faceRadius - 1 + ‖p.2‖ < portRadius := by
  obtain ⟨hn, hc, hi, hf, hpr⟩ := radii_vals
  have h1 := abs_lt.mp hp.1
  have h2 := abs_lt.mp hp.2
  rw [hc] at h1 h2
  rw [hn, hi, hf, hpr]
  refine ⟨fun h => ?_, fun h => ?_, by linarith, by linarith, by linarith, by linarith⟩
  · rw [h, norm_zero] at h1; linarith
  · rw [h, norm_zero] at h2; linarith

theorem markInv_markFwd (neg : Bool) (c : ℂ) {p : Ambient} (hp : p ∈ annulus (collarWidth / 2)) :
    markInv neg c (markFwd neg c p) = p := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := annulus_facts hp
  unfold markInv markFwd
  simp only [add_sub_cancel_left, planeTwist_twist]
  rw [rs_rs h1 (by linarith), rs_rs h2 (by linarith)]
  have e1 : 1 - TorusNeighborhood.innerRadius + (TorusNeighborhood.innerRadius - 1) = 0 := by ring
  have e2 : 1 - ThreeStageMeridian.faceRadius + (ThreeStageMeridian.faceRadius - 1) = 0 := by ring
  rw [e1, e2, rs_zero h1, rs_zero h2]

/-- The target of the marking. -/
def markTarget (neg : Bool) (c : ℂ) : Set Ambient :=
  {q | q.2 ≠ 0 ∧ q.1 - c ≠ 0 ∧ markInv neg c q ∈ annulus (collarWidth / 2)}

theorem markFwd_markInv (neg : Bool) (c : ℂ) {q : Ambient} (hq : q ∈ markTarget neg c) :
    markFwd neg c (markInv neg c q) = q := by
  obtain ⟨-, -, hi, hf, -⟩ := radii_vals
  obtain ⟨hq2, hq1, -⟩ := hq
  have ht2 : KinkyPlumbing.planeTwist neg q.2 ≠ 0 := fun h => hq2 (by
    rw [← planeTwist_twist neg q.2, h, map_zero])
  have ht1 : KinkyPlumbing.planeTwist neg (q.1 - c) ≠ 0 := fun h => hq1 (by
    rw [← planeTwist_twist neg (q.1 - c), h, map_zero])
  unfold markInv markFwd
  rw [rs_rs ht2 (by rw [hi]; positivity), rs_rs ht1 (by rw [hf]; positivity)]
  have e1 : TorusNeighborhood.innerRadius - 1 + (1 - TorusNeighborhood.innerRadius) = 0 := by ring
  have e2 : ThreeStageMeridian.faceRadius - 1 + (1 - ThreeStageMeridian.faceRadius) = 0 := by ring
  rw [e1, e2, rs_zero ht2, rs_zero ht1, planeTwist_twist, planeTwist_twist, add_sub_cancel]

theorem contDiffOn_markFwd (neg : Bool) (c : ℂ) : ContDiffOn ℝ ∞ (markFwd neg c) (annulus (collarWidth / 2)) := by
  intro p hp
  obtain ⟨h1, h2, -⟩ := annulus_facts hp
  apply ContDiffAt.contDiffWithinAt
  unfold markFwd
  exact (contDiffAt_const.add ((KinkyPlumbing.planeTwist neg).contDiff.contDiffAt.comp p
    ((contDiffAt_rs _ h2).comp p contDiffAt_snd))).prodMk
    ((KinkyPlumbing.planeTwist neg).contDiff.contDiffAt.comp p ((contDiffAt_rs _ h1).comp p contDiffAt_fst))

theorem contDiffOn_markInv (neg : Bool) (c : ℂ) :
    ContDiffOn ℝ ∞ (markInv neg c) {q : Ambient | q.2 ≠ 0 ∧ q.1 - c ≠ 0} := by
  intro q hq
  have ht2 : KinkyPlumbing.planeTwist neg q.2 ≠ 0 := fun h => hq.1 (by
    rw [← planeTwist_twist neg q.2, h, map_zero])
  have ht1 : KinkyPlumbing.planeTwist neg (q.1 - c) ≠ 0 := fun h => hq.2 (by
    rw [← planeTwist_twist neg (q.1 - c), h, map_zero])
  apply ContDiffAt.contDiffWithinAt
  unfold markInv
  exact ((contDiffAt_rs _ ht2).comp q ((KinkyPlumbing.planeTwist neg).contDiff.contDiffAt.comp q contDiffAt_snd)).prodMk
    ((contDiffAt_rs _ ht1).comp q ((KinkyPlumbing.planeTwist neg).contDiff.contDiffAt.comp q
      (contDiffAt_fst.sub contDiffAt_const)))

theorem isOpen_annulus (ε : ℝ) : IsOpen (annulus ε) :=
  (isOpen_lt ((continuous_norm.comp continuous_fst).sub continuous_const).abs continuous_const).inter
    (isOpen_lt ((continuous_norm.comp continuous_snd).sub continuous_const).abs continuous_const)

theorem isOpen_markTarget (neg : Bool) (c : ℂ) : IsOpen (markTarget neg c) := by
  have hD : IsOpen {q : Ambient | q.2 ≠ 0 ∧ q.1 - c ≠ 0} :=
    (isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun (continuous_fst.sub continuous_const) continuous_const)
  have := (contDiffOn_markInv neg c).continuousOn.isOpen_inter_preimage hD (isOpen_annulus (collarWidth / 2))
  convert this using 1
  ext q
  simp only [markTarget, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, and_assoc]

theorem markFwd_mem (neg : Bool) (c : ℂ) {p : Ambient} (hp : p ∈ annulus (collarWidth / 2)) :
    markFwd neg c p ∈ markTarget neg c := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := annulus_facts hp
  refine ⟨fun h => rs_ne_zero h1 h3 ?_, fun h => rs_ne_zero h2 h5 ?_, ?_⟩
  · rw [← planeTwist_twist neg (rs _ p.1)]
    change KinkyPlumbing.planeTwist neg (markFwd neg c p).2 = 0
    rw [h, map_zero]
  · rw [← planeTwist_twist neg (rs _ p.2)]
    have : (markFwd neg c p).1 - c = KinkyPlumbing.planeTwist neg (rs (ThreeStageMeridian.faceRadius - 1) p.2) := by
      unfold markFwd; simp
    rw [← this, h, map_zero]
  · rw [markInv_markFwd neg c hp]; exact hp

/-- The marking as a partial equivalence of `Ambient`. -/
def markPE (neg : Bool) (c : ℂ) : PartialEquiv Ambient Ambient where
  toFun := markFwd neg c
  invFun := markInv neg c
  source := annulus (collarWidth / 2)
  target := markTarget neg c
  map_source' _ hp := markFwd_mem neg c hp
  map_target' _ hq := hq.2.2
  left_inv' _ hp := markInv_markFwd neg c hp
  right_inv' _ hq := markFwd_markInv neg c hq

section marked

variable (T : LevelTree) (v : Vertex T 1)

theorem dir_coe {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / (‖z‖ : ℂ) := by
  rw [dir, dite_eq_left hz]
  rfl

theorem markFwd_disk (j : Fin (T.kinkCount 1 v)) {p : Ambient} (hp : p ∈ annulus (collarWidth / 2)) :
    markFwd (T.sign 1 v j) (center ((j, true) : Label (T.kinkCount 1 v))) p ∈ diskSource ((j, true) : Label _) ∧
    dist (markFwd (T.sign 1 v j) (center ((j, true) : Label (T.kinkCount 1 v))) p).1
      (center ((j, true) : Label (T.kinkCount 1 v))) < portRadius := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := annulus_facts hp
  have hd : dist (markFwd (T.sign 1 v j) (center ((j, true) : Label (T.kinkCount 1 v))) p).1
      (center ((j, true) : Label (T.kinkCount 1 v))) = ThreeStageMeridian.faceRadius - 1 + ‖p.2‖ := by
    rw [dist_eq_norm]
    unfold markFwd
    simp only [add_sub_cancel_left]
    rw [norm_planeTwist, norm_rs h2 h5.le]
  have hpr : portRadius < 1 / 2 := by norm_num [portRadius]
  refine ⟨⟨by rw [hd]; exact h6.trans hpr, ?_⟩, by rw [hd]; exact h6⟩
  change ‖KinkyPlumbing.planeTwist _ (rs (TorusNeighborhood.innerRadius - 1) p.1)‖ < normalRadius
  rw [norm_planeTwist, norm_rs h1 h3.le]
  exact h4

/-- **The marked chart lands on the SAME `innerOpenPoint`.** -/
theorem gMap_markFwd (j : Fin (T.kinkCount 1 v)) {p : Ambient} (hp : p ∈ annulus (collarWidth / 2)) :
    gMap T v (some (j, true)) ⟨_, (markFwd_disk T v j hp).1⟩ = innerOpenPoint T v j (annulusMark p hp) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := annulus_facts hp
  change blockIn T 1 v (diskChart (T.sign 1 v) (j, true) ⟨_, (markFwd_disk T v j hp).1⟩) = _
  rw [diskChart_in _ _ _ (markFwd_disk T v j hp).2]
  change _ = blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
    ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)).symm _))
  congr 3
  apply Subtype.ext
  change patchCoord (T.sign 1 v) (j, true) (markFwd (T.sign 1 v j) (center ((j, true) : Label _)) p) =
    TorusNeighborhood.collarAmbient (dir p.1, dir p.2) (TorusNeighborhood.innerCentre + (‖p.1‖ - 1, ‖p.2‖ - 1))
  rw [patchCoord_true]
  unfold markFwd TorusNeighborhood.collarAmbient TorusNeighborhood.innerCentre
  simp only [add_sub_cancel_left, planeTwist_twist, Prod.fst_add, Prod.snd_add, zero_add]
  rw [dir_coe h1, dir_coe h2, rs_eq_dir h1, rs_eq_dir h2]
  congr 2
  · unfold TorusNeighborhood.innerRadius; ring
  · ring

theorem markFwd_wSrc (hT : CoreCassonTarget.NoTerminalVertices T) (j : Fin (T.kinkCount 1 v)) {p : Ambient}
    (hp : p ∈ annulus (collarWidth / 2)) :
    markFwd (T.sign 1 v j) (center ((j, true) : Label (T.kinkCount 1 v))) p ∈ wSrc T v (some (j, true)) := by
  refine ⟨⟨_, (markFwd_disk T v j hp).1⟩, ?_, rfl⟩
  change gMap T v (some (j, true)) ⟨_, (markFwd_disk T v j hp).1⟩ ∉ lowSpine T
  rw [gMap_markFwd T v j hp]
  exact ((TorusNeighborhood.innerChart_holds T hT v j).2.1 _).2

theorem one_mem_annulus : ((1, 1) : Ambient) ∈ annulus (collarWidth / 2) := by
  constructor <;> simp [collarWidth]

/-- The chart index of the right-port disk chart of kink `j`. -/
def markIndex (hT : CoreCassonTarget.NoTerminalVertices T) (j : Fin (T.kinkCount 1 v)) : WIndex T v :=
  ⟨some (j, true), ⟨_, markFwd_wSrc T v hT j one_mem_annulus⟩⟩

/-- **The marked chart**: the marking followed by the right-port disk chart of kink `j`. -/
def markedChart (hT : CoreCassonTarget.NoTerminalVertices T) (j : Fin (T.kinkCount 1 v)) :
    @PartialDiffeomorph ℝ _ Ambient _ _ InteriorHalfSpace.E4 _ _ Ambient _ (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient)
      (𝓡∂ 4) Ambient _ _ (depthOneSet T v) _ (chartedSpaceOf (wFamily T v)) ∞ :=
  letI := chartedSpaceOf (wFamily T v)
  haveI := isManifoldOf (wFamily T v)
  { toPartialEquiv := (markPE (T.sign 1 v j) (center ((j, true) : Label _))).trans
      (chartDiffeo (wFamily T v) (markIndex T v hT j)).toPartialEquiv
    open_source := by
      rw [PartialEquiv.trans_source]
      exact (contDiffOn_markFwd _ _).continuousOn.isOpen_inter_preimage (isOpen_annulus _)
        (chartDiffeo (wFamily T v) (markIndex T v hT j)).open_source
    open_target := by
      rw [PartialEquiv.trans_target]
      exact (chartDiffeo (wFamily T v) (markIndex T v hT j)).contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
        (chartDiffeo (wFamily T v) (markIndex T v hT j)).open_target (isOpen_markTarget _ _)
    contMDiffOn_toFun := by
      have hμ : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markFwd (T.sign 1 v j) (center ((j, true) : Label _)))
          (annulus (collarWidth / 2)) := (contDiffOn_markFwd _ _).contMDiffOn
      exact (chartDiffeo (wFamily T v) (markIndex T v hT j)).contMDiffOn_toFun.comp
        (hμ.mono inter_subset_left) (fun p hp => hp.2)
    contMDiffOn_invFun := by
      have hν : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markInv (T.sign 1 v j) (center ((j, true) : Label _)))
          (markTarget (T.sign 1 v j) (center ((j, true) : Label _))) :=
        ((contDiffOn_markInv _ _).mono (fun q hq => ⟨hq.1, hq.2.1⟩)).contMDiffOn
      exact hν.comp ((chartDiffeo (wFamily T v) (markIndex T v hT j)).contMDiffOn_invFun.mono inter_subset_left)
        (fun q hq => hq.2) }

end marked

/-- **CP4, proved at its exact frozen type.** -/
theorem depthOneMarkedAtlas_holds : depthOneMarkedAtlasTarget := by
  intro T hT v
  let := chartedSpaceOf (wFamily T v)
  refine ⟨depthOneSet T v, isOpen_depthOneSet T v, fun p hp h => ⟨p, hp, rfl⟩, chartedSpaceOf (wFamily T v),
    isManifoldOf (wFamily T v), isInteriorPointOf (wFamily T v), fun j => ⟨markedChart T v hT j, ?_, ?_⟩⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    change markFwd _ _ p ∈ (chartDiffeo (wFamily T v) (markIndex T v hT j)).toPartialEquiv.source
    rw [chartDiffeo_source]
    exact markFwd_wSrc T v hT j hp
  · intro p hp
    change (((chartDiffeo (wFamily T v) (markIndex T v hT j)).toPartialEquiv (markFwd _ _ p) : depthOneSet T v) :
      BlockUnion T) = _
    rw [chartDiffeo_apply (wFamily T v) (markIndex T v hT j) _ (markFwd_wSrc T v hT j hp)]
    exact gMap_markFwd T v j hp

end Poincare4D.ThreeStageSmoothAtlas

