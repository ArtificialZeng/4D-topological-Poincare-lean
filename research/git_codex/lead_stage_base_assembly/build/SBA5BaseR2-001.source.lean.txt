import SBA5AtlasTransport
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.BaseR2
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open PlacementContractR3 (Stage blockIn blockBoundary openSeams physicalBoundary)
open SmoothStageLead
open SSLeafCarrier
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index)
variable (T : LevelTree) (m : ℕ)

theorem seam_subset_boundary : seamLocus T m ⊆ blockBoundary T m := by
  rintro x hx
  obtain ⟨s,a,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨s.d+1,Nat.succ_lt_succ s.hd⟩,mem_iUnion.mpr
    ⟨s.w,FiniteCorrectedOuterMark.correctedMark (T.sign (s.d+1) s.w) a,
      correctedMark_mem_boundary _ a,rfl⟩⟩

theorem openSeams_subset_seams : openSeams T m ⊆ seamLocus T m := by
  intro x hx
  obtain ⟨d,hx⟩ := mem_iUnion.mp hx
  obtain ⟨a,b,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨w,rfl⟩ := (T.children d.val).surjective a
  let s : SeamIndex T m := ⟨d.val,d.isLt,w⟩
  have hb : childCount T d.val (T.children d.val w) = s.count := by
    simp [childCount,s,SeamIndex.count]
  let b' : PlacementContractR3.OpenTorus s.count := hb ▸ b
  have hs : s.parentMark (PlacementContractR3.fullParameter _ b') ∈ seamLocus T m := by
    rw [← childMark_eq_parentMark T m]
    exact mem_iUnion.mpr ⟨s,_,rfl⟩
  let F : (N : ℕ) → PlacementContractR3.OpenTorus N → Stage T m := fun N z =>
    blockIn T m d.val (le_of_lt d.isLt) (T.children d.val w).1
      (CoreFramedTubeBridge.explicitAttachMap (T.sign d.val (T.children d.val w).1)
        (fun _ => N) (T.children d.val w).2 (PlacementContractR3.fullParameter N z))
  have H : ∀ N (h : childCount T d.val (T.children d.val w) = N),
      F (childCount T d.val (T.children d.val w)) b = F N (h ▸ b) := by
    intro N h
    cases h
    rfl
  change F (childCount T d.val (T.children d.val w)) b ∈ seamLocus T m
  rw [H s.count hb]
  exact hs

def offBlock (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : Opens (SBase.Block (T.sign d v)) :=
  ⟨(blockIn T m d hd v) ⁻¹' (seamLocus T m)ᶜ,
    (isClosed_seamLocus T m).isOpen_compl.preimage (blockIn T m d hd v).continuous⟩

theorem offBlock_boundary (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (p : offBlock T m d hd v) :
    blockIn T m d hd v p.val ∈ physicalBoundary T m ↔ p.val ∈ FiniteKinkBoundary.boundarySet (T.sign d v) := by
  have hoff : blockIn T m d hd v p.val ∉ otherBlocks T m d v := by
    change blockIn T m d hd v p.val ∈ (otherBlocks T m d v)ᶜ
    rw [← offSeamImage_eq T m d hd v]
    exact ⟨⟨p.val,rfl⟩,p.property⟩
  constructor
  · intro hx
    obtain ⟨e,hx⟩ := mem_iUnion.mp hx.1
    obtain ⟨w,q,hq,heq⟩ := mem_iUnion.mp hx
    by_cases hi : (⟨e.val,w⟩ : Index T) = ⟨d,v⟩
    · cases hi
      exact (blockIn_injective T m _ _ _ heq) ▸ hq
    · exact False.elim (hoff (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨w,
        mem_iUnion.mpr ⟨hi,q,heq⟩⟩⟩))
  · intro hp
    exact ⟨mem_iUnion.mpr ⟨⟨d,by omega⟩,mem_iUnion.mpr ⟨v,p.val,hp,rfl⟩⟩,
      fun ho => p.property (openSeams_subset_seams T m ho)⟩

variable (A : ∀ d (v : Vertex T d), RawAtlas (T.sign d v))
structure BaseIndex where
  d : ℕ
  hd : d ≤ m
  v : Vertex T d
  i : (A d v).I
  nonempty : Nonempty (offBlock T m d hd v)

def baseChart (i : BaseIndex T m A) : OpenPartialHomeomorph (Stage T m) H4 :=
  transport (offBlock T m i.d i.hd i.v) i.nonempty
    (offSeamMap T m i.d i.hd i.v) (isOpenEmbedding_offSeamMap T m i.d i.hd i.v) ((A i.d i.v).chart i.i)

theorem baseChart_off (i : BaseIndex T m A) : Disjoint (baseChart T m A i).source (seamLocus T m) := by
  apply disjoint_left.mpr
  rintro x ⟨p,hp,rfl⟩ hx
  exact p.property hx

theorem baseChart_cover (x : Stage T m) (hx : x ∉ seamLocus T m) :
    ∃ i : BaseIndex T m A, x ∈ (baseChart T m A i).source := by
  obtain ⟨y,hy⟩ := x
  obtain ⟨d,hy⟩ := mem_iUnion.mp hy
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hy
  have heq : blockIn T m d.val (by omega) v p = (⟨y,by assumption⟩ : Stage T m) := Subtype.ext hp
  have hpoff : blockIn T m d.val (by omega) v p ∉ seamLocus T m := heq ▸ hx
  obtain ⟨i,hi⟩ := (A d.val v).cover p
  let q : offBlock T m d.val (by omega) v := ⟨p,hpoff⟩
  let idx : BaseIndex T m A := ⟨d.val,by omega,v,i,⟨q⟩⟩
  refine ⟨idx,?_⟩
  rw [baseChart,transport_source]
  exact ⟨q,hi,heq⟩

theorem baseChart_reads (i : BaseIndex T m A) : ReadsBoundary T m (baseChart T m A i) := by
  rintro x ⟨p,hp,rfl⟩
  change offSeamMap T m i.d i.hd i.v p ∈ physicalBoundary T m ↔ _
  rw [show baseChart T m A i (offSeamMap T m i.d i.hd i.v p) = (A i.d i.v).chart i.i p.val from
    transport_apply _ _ _ _ _ p]
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hp
  exact (offBlock_boundary T m i.d i.hd i.v p).trans (((A i.d i.v).good i.i).1 p.val hp)

theorem baseChart_compat (i j : BaseIndex T m A) : Compat (baseChart T m A i) (baseChart T m A j) := by
  rcases i with ⟨d,hd,v,i,hU⟩
  rcases j with ⟨e,he,w,j,hV⟩
  by_cases hi : (⟨d,v⟩ : Index T) = ⟨e,w⟩
  · cases hi
    exact transport_compat _ _ _ _ _ _ ((A d v).compat i j)
  · apply compat_of_disjoint
    apply disjoint_left.mpr
    rintro x ⟨p,hp,rfl⟩ ⟨q,hq,hx⟩
    exact p.property (block_meet_seam T m hd he v w p.val q.val hi hx.symm)

theorem interior_off_seams (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    {x : Stage T m} (hx : x ∈ interiorImage T m d hd v) : x ∉ seamLocus T m :=
  fun h => interiorImage_not_blockBoundary T m d hd v hx (seam_subset_boundary T m h)

/-- A canonical chart is precisely the transported raw canonical chart on its source. -/
theorem canon_transport (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount d v)))
    (hU : Nonempty (offBlock T m d hd v)) :
    canonChart T m d hd v b ≈ transport (offBlock T m d hd v) hU
      (offSeamMap T m d hd v) (isOpenEmbedding_offSeamMap T m d hd v) (SBase.blockPatch (T.sign d v) b).half := by
  constructor
  · rw [canonChart_source,transport_source]
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      have hq := interior_off_seams T m d hd v (stageBlockMap_mem T m d hd v b q)
      refine ⟨⟨_,hq⟩,?_,rfl⟩
      rw [AmbientPatch.half_source]
      exact ⟨q,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      rw [AmbientPatch.half_source] at hp
      obtain ⟨q,hq⟩ := hp
      exact ⟨q,congrArg (blockIn T m d hd v) hq⟩
  · intro x hx
    rw [canonChart_source] at hx
    obtain ⟨q,rfl⟩ := hx
    have hq := interior_off_seams T m d hd v (stageBlockMap_mem T m d hd v b q)
    rw [show stageBlockMap T m d hd v b q = offSeamMap T m d hd v ⟨_,hq⟩ from rfl,
      transport_apply]
    exact (canonChart_apply T m d hd v b q).trans ((SBase.blockPatch (T.sign d v) b).half_apply q).symm

theorem baseChart_canon (i : BaseIndex T m A) (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    Compat (baseChart T m A i) (canonChart T m d hd v b) := by
  rcases i with ⟨e,he,w,j,hU⟩
  by_cases hi : (⟨e,w⟩ : Index T) = ⟨d,v⟩
  · cases hi
    have h := transport_compat (offBlock T m d hd v) hU _ (isOpenEmbedding_offSeamMap T m d hd v)
      ((A d v).chart j) (SBase.blockPatch (T.sign d v) b).half (((A d v).good j).2 b)
    exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource h
      (OpenPartialHomeomorph.EqOnSource.trans' (refl _) (canon_transport T m d hd v b hU))
  · apply compat_of_disjoint
    apply disjoint_left.mpr
    rintro x ⟨p,hp,rfl⟩ hx
    rw [canonChart_source] at hx
    obtain ⟨q,hq⟩ := hx
    exact p.property (block_meet_seam T m he hd w v p.val _ hi hq.symm)

def baseOfRaw : StageBase T m where
  ι := BaseIndex T m A
  chart := baseChart T m A
  off_seams := baseChart_off T m A
  cover := baseChart_cover T m A
  reads := baseChart_reads T m A
  compat := baseChart_compat T m A
  canon := baseChart_canon T m A

def rawOfA1 (h : SBase.A1) (d : ℕ) (v : Vertex T d) : RawAtlas (T.sign d v) :=
  Classical.choice (rawAtlas_of_A1 h (T.sign d v))

def baseOfA1 (h : SBase.A1) : StageBase T m := baseOfRaw T m (rawOfA1 T h)
end Poincare4D.SBA5.BaseR2
