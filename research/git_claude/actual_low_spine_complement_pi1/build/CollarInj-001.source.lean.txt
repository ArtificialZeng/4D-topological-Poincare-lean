import ProductPieces
import LowSpinePi1

/-! **Leaf E and the injectivity assembly.**

1. Product pieces of a depth-1 block are transported into the collar-free part of `T₃ − C₁` (`childPiece_open`).
   They form a basis of flat pieces at the collar-free spine.
2. Each transported piece is `LoopDead` for the literal inclusion into `T₃ − C₁₋₂`.
   - Its normal slices are joint-pushoff normal families at non-centre source points.
   - These are null-homotopic in `T₃ − C₁₋₂` by Leaf B and the radial deformation, so path-rigid.
   - Convex slices are path-rigid trivially.
   - The product decomposition then gives `LoopDead` (`collarFreeGoodBasisTarget_holds`).
3. The grid pasting of Leaf A turns any collar-free null-homotopy in `T₃ − C₁` into one in `T₃ − C₁₋₂`
   (`collarInjObligation_holds`).
4. With the supplied surjectivity, the frozen main target follows (`lowSpineComplementPi1Target_holds`). -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open ActualLowSpinePi1Next
open GlobalSelfPlumbing (Plane Ambient normalRadius)
open FiniteKinkCore (SourceDisk sourceCenter)
open FiniteNormalPushOff (jointPush)

/-- A punctured normal slice that is a joint-pushoff normal family is path-rigid in `T₃ − C₁₋₂`. -/
theorem slice_pathRigid (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    {S : Set Plane} {ρ : ℝ} (hρ : 0 < ρ) (hρn : ρ ≤ normalRadius) (hS₁ : ∀ w ∈ S, w ≠ 0 ∧ ‖w‖ < ρ)
    (hS₂ : ∀ w : Plane, w ≠ 0 → ‖w‖ < ρ → w ∈ S) (h : C(↥S, ThreeStageLowSpineComplement T))
    (y : SourceDisk (T.kinkCount 1 v)) (hy : ∀ a, y ≠ sourceCenter a) (φ : Plane ≃L[ℝ] Plane)
    (hφ : ∀ w, ‖φ w‖ = ‖w‖)
    (he : ∀ (w : ↥S) (ν : GlobalPlumbingPushOff.NormalDisk), (ν : Plane) = φ w →
      (h w).val = blockIn T 1 v (jointPush (T.sign 1 v) (y, ν))) : PathRigid h := by
  have hr0 : 0 < ρ / 2 := half_pos hρ
  have hr : ρ / 2 ≤ normalRadius := (half_le_self hρ.le).trans hρn
  obtain ⟨m₀, hm₀, hnull⟩ := sourceMeridianNullTarget_holds T hT v y hy (ρ / 2) hr0 hr
  have hmemS : ∀ u : sphere (0 : ℂ) 1, φ u ∈ sphere (0 : ℂ) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, hφ]
    exact mem_sphere_zero_iff_norm.mp u.2
  let φS : C(sphere (0 : ℂ) 1, sphere (0 : ℂ) 1) :=
    ⟨fun u => ⟨φ u, hmemS u⟩, Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) hmemS⟩
  apply PathRigid.of_nullhomotopic
  refine nullhomotopic_punctured hr0 (half_lt_self hρ) hS₁ hS₂ h (m₀.comp φS) (hnull.comp_left φS) ?_
  intro u hu
  apply Subtype.ext
  rw [he ⟨_, hu⟩ (normalCirclePoint (ρ / 2) hr0.le hr (φS u)) (by
    change (ρ / 2) • φ u = φ ((ρ / 2) • (u : ℂ))
    rw [map_smul])]
  exact (hm₀ (φS u)).symm

/-- A convex slice is path-rigid. -/
theorem convex_pathRigid {Y : Type*} [TopologicalSpace Y] {S : Set Plane} (hS : Convex ℝ S) (h : C(↥S, Y)) :
    PathRigid h := by
  intro a b γ δ
  have : ContractibleSpace ↥S := hS.contractibleSpace ⟨a, a.2⟩
  exact (SimplyConnectedSpace.paths_homotopic γ δ).map h

/-- The child block map into the collar-free part. -/
def childToCollarFree (T : LevelTree) (w : Vertex T 1) : C(FiniteKinkPlumbing.Space (T.sign 1 w), CollarFree T) :=
  ⟨fun p => ⟨⟨blockIn T 1 w p, childBlock_mem_prefix T w p, childBlock_not_rootCore T w p⟩,
      childBlock_not_collar T w p⟩,
    (((blockIn T 1 w).continuous.subtype_mk _).subtype_mk _)⟩

theorem childToCollarFree_spine_iff (T : LevelTree) (w : Vertex T 1) (p : FiniteKinkPlumbing.Space (T.sign 1 w)) :
    childToCollarFree T w p ∈ collarFreeSpine T ↔ p ∈ FiniteKinkRetraction.coreSet (T.sign 1 w) := by
  constructor
  · intro h
    by_contra hn
    exact child_point_not_mem_lowSpine T w p hn h
  · intro h
    have h' : p ∈ range (FiniteKinkCore.coreDisk (T.sign 1 w)) := by
      rw [FiniteKinkRetraction.range_coreDisk]
      exact h
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨w, p, h', rfl⟩))

/-- **Leaf E, proved.** -/
theorem collarFreeGoodBasisTarget_holds : collarFreeGoodBasisTarget := by
  intro T hT x hx U hU hxU
  obtain ⟨w, hw⟩ := (collarFree_lowSpine_iff T x.val x.2).mp hx
  obtain ⟨c, hc, hce⟩ := hw
  have hcs : c ∈ FiniteKinkRetraction.coreSet (T.sign 1 w) := by
    rw [← FiniteKinkRetraction.range_coreDisk]
    exact hc
  have hcx : childToCollarFree T w c = x := Subtype.ext (Subtype.ext hce)
  obtain ⟨F, ⟨k₀, hk₀⟩, hFU⟩ := core_productPiece (T.sign 1 w) c hcs (childToCollarFree T w ⁻¹' U)
    (hU.preimage (childToCollarFree T w).continuous) (by rw [Set.mem_preimage, hcx]; exact hxU)
  obtain ⟨O, hO, hOiff⟩ := childPiece_open T w (range F.Φ) F.emb.isOpen_range F.PB F.neg
  let Φ' : ↥(F.B₁ ×ˢ F.B₂) → CollarFree T := fun k => childToCollarFree T w (F.Φ k)
  have hvv : IsEmbedding (fun y : CollarFree T => (y.val.val : BlockUnion T)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hbemb : IsEmbedding (blockIn T 1 w) :=
    ((blockIn T 1 w).continuous.isClosedEmbedding (blockIn_one_injective T w)).isEmbedding
  have hemb : IsEmbedding Φ' := (hvv.of_comp_iff).mp (hbemb.comp F.emb.isEmbedding)
  have hrange : range Φ' = (fun y : CollarFree T => (y.val.val : BlockUnion T)) ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact (hOiff _ (childBlock_not_collar T w _)).mpr ⟨_, ⟨k, rfl⟩, rfl⟩
    · intro hy
      obtain ⟨p, ⟨k, rfl⟩, hp⟩ := (hOiff y.val y.2).mp hy
      exact ⟨k, Subtype.ext (Subtype.ext hp)⟩
  have hopen : IsOpenEmbedding Φ' := ⟨hemb, by rw [hrange]; exact hO.preimage hvv.continuous⟩
  have hcore : ∀ k, Φ' k ∈ collarFreeSpine T ↔ (k : Ambient).1 ∈ F.Z₁ ∨ (k : Ambient).2 ∈ F.Z₂ := fun k =>
    (childToCollarFree_spine_iff T w (F.Φ k)).trans (F.core k)
  let Fl : FlatPiece (collarFreeSpine T) Ambient :=
    ⟨F.B₁ ×ˢ F.B₂, F.toFlat.convex, F.toFlat.P, Φ', hopen, hcore, F.toFlat.conn, F.toFlat.dense⟩
  refine ⟨Fl, ⟨k₀, by change childToCollarFree T w (F.Φ k₀) = x; rw [hk₀, hcx]⟩, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hFU ⟨k, rfl⟩
  · apply loopDead_of_productChart (collarFreeInclusion T) Φ' hopen.isEmbedding hcore
    apply PathRigid.prod
    · -- `z`-slices
      intro w'
      by_cases h0 : (0 : Plane) ∈ F.Z₁
      · obtain ⟨ρ, hρ, hρn, hB, hsl⟩ := F.slice₁ h0
        obtain ⟨y, φ, hy, hφ, he⟩ := hsl w'.val w'.2.1 w'.2.2
        have hZ : F.Z₁ = {0} := (zero_set_cases F.hZ₁).resolve_left fun h => by rw [h] at h0; exact h0
        refine slice_pathRigid T hT w hρ hρn (S := F.B₁ \ F.Z₁) (fun z hz => ?_) (fun z hz0 hzρ => ?_) _ y hy φ hφ
          (fun z ν hν => ?_)
        · rw [hB, hZ] at hz
          exact ⟨hz.2, mem_ball_zero_iff.mp hz.1⟩
        · rw [hB, hZ]
          exact ⟨mem_ball_zero_iff.mpr hzρ, hz0⟩
        · exact congrArg (blockIn T 1 w) (he z.val ⟨z.2.1, w'.2.1⟩ ν hν)
      · have hZ : F.Z₁ = ∅ := (zero_set_cases F.hZ₁).resolve_right fun h => h0 (by rw [h]; rfl)
        exact convex_pathRigid (by rw [hZ, sdiff_empty]; exact F.convex₁) _
    · -- `w`-slices
      intro z'
      by_cases h0 : (0 : Plane) ∈ F.Z₂
      · obtain ⟨ρ, hρ, hρn, hB, hsl⟩ := F.slice₂ h0
        obtain ⟨y, φ, hy, hφ, he⟩ := hsl z'.val z'.2.1 z'.2.2
        have hZ : F.Z₂ = {0} := (zero_set_cases F.hZ₂).resolve_left fun h => by rw [h] at h0; exact h0
        refine slice_pathRigid T hT w hρ hρn (S := F.B₂ \ F.Z₂) (fun w hw => ?_) (fun w hw0 hwρ => ?_) _ y hy φ hφ
          (fun w ν hν => ?_)
        · rw [hB, hZ] at hw
          exact ⟨hw.2, mem_ball_zero_iff.mp hw.1⟩
        · rw [hB, hZ]
          exact ⟨mem_ball_zero_iff.mpr hwρ, hw0⟩
        · exact congrArg (blockIn T 1 _) (he w.val ⟨z'.2.1, w.2.1⟩ ν hν)
      · have hZ : F.Z₂ = ∅ := (zero_set_cases F.hZ₂).resolve_right fun h => h0 (by rw [h]; rfl)
        exact convex_pathRigid (by rw [hZ, sdiff_empty]; exact F.convex₂) _

/-- **The collar-free injectivity obligation holds** (Leaf A on the basis of Leaf E). -/
theorem collarInjObligation_holds (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) :
    CollarInjObligation T := by
  intro y γ hγ F hF
  have hy0 : (lowSpineRootInclusion T y).val ∉ collarSet T := by
    have h := hγ 0
    rw [γ.source] at h
    exact h
  let y' : ↥(collarFreeSpine T)ᶜ := ⟨⟨lowSpineRootInclusion T y, hy0⟩, y.2.2⟩
  let γ' : Path y' y' :=
    { toFun := fun t => ⟨⟨lowSpineRootInclusion T (γ t), hγ t⟩, (γ t).2.2⟩
      continuous_toFun := (((lowSpineRootInclusion T).continuous.comp γ.continuous).subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext (congrArg (lowSpineRootInclusion T) γ.source))
      target' := Subtype.ext (Subtype.ext (congrArg (lowSpineRootInclusion T) γ.target)) }
  let F' : (γ'.map continuous_subtype_val).Homotopy ((Path.refl y').map continuous_subtype_val) :=
    { toFun := fun p => ⟨F p, hF p⟩
      continuous_toFun := F.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (F.apply_zero t)
      map_one_left := fun t => Subtype.ext (F.apply_one t)
      prop' := fun s t ht => Subtype.ext (F.prop' s t ht) }
  have hbasis := collarFreeGoodBasisTarget_holds T hT
  have hmain := gridPushoffTarget_holds (CollarFree T) (ThreeStageLowSpineComplement T) (collarFreeSpine T)
    (collarFreeInclusion T) (isClosed_collarFreeSpine T)
    (fun x hx => by
      obtain ⟨Fl, hx', -, hL⟩ := hbasis x hx univ isOpen_univ (mem_univ x)
      exact ⟨_, Fl.emb.isOpen_range, hx', hL⟩)
    (fun x hx U hU hxU => by
      obtain ⟨Fl, hx', hsub, -⟩ := hbasis x hx U hU hxU
      exact ⟨Fl, hx', hsub⟩)
    γ' (Path.refl y') ⟨F'⟩
  have h1 : γ'.map (collarFreeInclusion T).continuous = γ := by
    ext t
    rfl
  have h2 : (Path.refl y').map (collarFreeInclusion T).continuous = Path.refl y := by
    ext t
    rfl
  rw [h1, h2] at hmain
  exact hmain

/-- **The remaining milestone-2 obligation, proved.** -/
theorem collarInjTarget_holds : collarInjTarget := fun T hT => collarInjObligation_holds T hT

/-- **Injectivity of `π₁(T₃ − C₁₋₂) → π₁(T₃ − C₁)` at every basepoint.** -/
theorem lowSpineInjectivityTarget_holds : lowSpineInjectivityTarget :=
  injectivity_of_collarObligation collarInjTarget_holds

/-- **The frozen main target (Freedman 1982, Lemma 4.1, the actual low-spine π₁ isomorphism), proved.** -/
theorem lowSpineComplementPi1Target_holds : lowSpineComplementPi1Target :=
  main_of_injObligation collarInjTarget_holds

/-- The exact frozen raw consumers, applied to the real producers. -/
theorem exact_main_consumer : lowSpineComplementPi1Target := exactRaw lowSpineComplementPi1Target_holds

theorem exact_inj_consumer : lowSpineInjectivityTarget := exactInjRaw lowSpineInjectivityTarget_holds

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.collarFreeGoodBasisTarget_holds
#print axioms Poincare4D.ActualLowSpinePi1Proof.collarInjObligation_holds
#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineComplementPi1Target_holds
