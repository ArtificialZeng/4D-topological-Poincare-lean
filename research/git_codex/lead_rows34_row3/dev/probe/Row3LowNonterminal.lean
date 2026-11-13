import R34Transfer
import SourceMeridian
import R34LowSpinePi1

/-!
The proof of MeridianDisk.lemma41_meridian_filling discards its global nonterminal
argument. Reuse that construction, and the SourceMeridian circle-slide proof,
with their actual geometric inputs. The collar injectivity chain then uses
that source-circle nullity, and nonemptiness uses the root clause of
LowNonterminal. The final statements retain the frozen finite-tree hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteKinkCore (SourceDisk sourceCenter)
open ThreeStageMeridian ActualLowSpinePi1Proof

/-- The existing second-core meridian construction uses no nonterminal hypothesis. -/
theorem row3MeridianFilling (T : LevelTree) (v : Vertex T 1) :
    ∃ F : C(UnitDisk,ThreeStageLowSpineComplement T),
      ∀ z : S1, F (rim z) = secondCoreMeridian T v z := by
  let s : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hs0 : 0 < (s : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hs : (s : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨c, -, hdesc⟩ := tubeMeridian_holds T v (faceBPoint T v)
  obtain ⟨H₁, h₁0, h₁1⟩ := hdesc s hs
  obtain ⟨H₂, h₂0, h₂1⟩ := torusCommutator_holds T v c s hs0 hs
  let e₁ : C(sphere (0 : ℂ) 1, I × sphere (0 : ℂ) 1) := ⟨fun z => (1, z), by fun_prop⟩
  let A : ContinuousMap.Homotopy (secondCoreMeridian T v) (H₁.comp e₁) :=
    { toContinuousMap := H₁
      map_zero_left := fun z => Subtype.ext (h₁0 z)
      map_one_left := fun _ => rfl }
  let B : ContinuousMap.Homotopy (H₁.comp e₁) (H₂.comp e₁) :=
    { toContinuousMap := H₂
      map_zero_left := fun z => Subtype.ext ((h₂0 z).trans (h₁1 z).symm)
      map_one_left := fun _ => rfl }
  have hnull : (secondCoreMeridian T v).Nullhomotopic :=
    nullhomotopic_of_homotopic ⟨A.trans B⟩ (squareEnd_null T v s hs0 hs (H₂.comp e₁) h₂1)
  obtain ⟨u, hu⟩ := exists_continuous_closedBall_of_nullhomotopic hnull
  exact ⟨u, fun z => congrArg (fun g => g z) hu⟩

/-- The source-circle slide with its meridian filling supplied by the preceding construction. -/
theorem row3SourceMeridianNull (T : LevelTree) (v : Vertex T 1)
    (x : SourceDisk (T.kinkCount 1 v)) (hx : ∀ a, x ≠ sourceCenter a)
    (r : ℝ) (hr0 : 0 < r) (hr : r ≤ normalRadius) :
    (sourceCircle T v x hx r hr0 hr).Nullhomotopic := by
  obtain ⟨γ, hγ⟩ := exists_source_path x (meridianSource _) hx (meridianSource_ne _)
  let ρ : I → ℝ := fun s => (1 - (s : ℝ)) * r + (s : ℝ) * meridianRadius
  have hρ0 : ∀ s, 0 < ρ s := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    rcases eq_or_lt_of_le h1 with h | h
    · simp only [ρ, h, sub_self, zero_mul, zero_add, one_mul]; exact ActualLowSpinePi1Proof.meridianRadius_pos
    · have : 0 < 1 - (s : ℝ) := by linarith
      have := mul_pos this hr0
      have := mul_nonneg h0 ActualLowSpinePi1Proof.meridianRadius_pos.le
      simp only [ρ]; linarith
  have hρ1 : ∀ s, ρ s ≤ normalRadius := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    have hm := meridianRadius_le
    simp only [ρ]; nlinarith
  have hcont : Continuous fun p : I × sphere (0 : ℂ) 1 =>
      FiniteNormalPushOff.jointPush (T.sign 1 v)
        (γ p.1, normalCirclePoint (ρ p.1) (hρ0 p.1).le (hρ1 p.1) p.2) := by
    refine (FiniteNormalPushOff.jointPush _).continuous.comp ((γ.continuous.comp continuous_fst).prodMk ?_)
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const |>.add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
        (continuous_subtype_val.comp continuous_snd)
  let K : ContinuousMap.Homotopy (sourceCircle T v x hx r hr0 hr)
      (sourceCircle T v (meridianSource _) (meridianSource_ne _) meridianRadius ActualLowSpinePi1Proof.meridianRadius_pos
        meridianRadius_le) :=
    { toFun := fun p => ⟨_, jointPush_mem T v (γ p.1) (hγ p.1) _ (normalCirclePoint_ne_zero (hρ0 p.1) (hρ1 p.1) p.2)⟩
      continuous_toFun := ((blockIn T 1 v).continuous.comp hcont).subtype_mk _
      map_zero_left := fun u => by
        apply Subtype.ext
        exact congrArg (fun q => blockIn T 1 v (FiniteNormalPushOff.jointPush (T.sign 1 v) q))
          (Prod.ext γ.source (Subtype.ext (by
            change ρ 0 • (u : ℂ) = r • (u : ℂ)
            simp [ρ])))
      map_one_left := fun u => by
        apply Subtype.ext
        exact congrArg (fun q => blockIn T 1 v (FiniteNormalPushOff.jointPush (T.sign 1 v) q))
          (Prod.ext γ.target (Subtype.ext (by
            change ρ 1 • (u : ℂ) = meridianRadius • (u : ℂ)
            simp [ρ]))) }
  obtain ⟨u, hu⟩ := row3MeridianFilling T v
  have hnull : (secondCoreMeridian T v).Nullhomotopic :=
    DifferentialGeometry.Topology.nullhomotopic_of_exists_continuous_closedBall zero_le_one
      ⟨u, ContinuousMap.ext fun z => hu z⟩
  obtain ⟨c, hc⟩ := hnull
  rw [← sourceCircle_meridian T v] at hc
  have hK : ContinuousMap.Homotopic (sourceCircle T v x hx r hr0 hr)
      (sourceCircle T v (meridianSource _) (meridianSource_ne _) meridianRadius ActualLowSpinePi1Proof.meridianRadius_pos
        meridianRadius_le) := ⟨K⟩
  exact ⟨c, hK.trans hc⟩

/-- A3 for the corrected-carrier meridian filling. -/
theorem secondMeridianFilling_of_lowNonterminal (T : LevelTree) (_hT : LowNonterminal T 2)
    (v : Vertex T 1) :
    Nonempty (CircleFilling (carriedSpines T 2) 1 (linkingCircle T 2 1 one_le_two v)) := by
  obtain ⟨F,hF⟩ := row3MeridianFilling T v
  refine ⟨⟨(transferMap T).comp F,fun z => ?_⟩⟩
  apply Subtype.ext
  change compare T (F (rim z)).val = _
  rw [hF]
  exact compare_block T 1 v _

/-- The universal second-stage filling target with the prescribed finite-tree hypothesis. -/
theorem row3SecondMeridianNullTarget_holds : secondMeridianNullTarget :=
  secondMeridianFilling_of_lowNonterminal

/-! A3 for A2. Reuse the existing collar injectivity proof with the source-circle
nullity above. The only nonemptiness input is nonterminality at the root. -/
open ActualLowSpinePi1Next
open PlacementContractR3 (lowerSpine)
open FiniteBranchingPlumbingTower (rootVertex)
open GlobalSelfPlumbing (Ambient)
open FiniteNormalPushOff (jointPush)
open Function

theorem row3SlicePathRigid (T : LevelTree) (v : Vertex T 1)
    {S : Set Plane} {ρ : ℝ} (hρ : 0 < ρ) (hρn : ρ ≤ normalRadius) (hS₁ : ∀ w ∈ S, w ≠ 0 ∧ ‖w‖ < ρ)
    (hS₂ : ∀ w : Plane, w ≠ 0 → ‖w‖ < ρ → w ∈ S) (h : C(↥S, ThreeStageLowSpineComplement T))
    (y : SourceDisk (T.kinkCount 1 v)) (hy : ∀ a, y ≠ sourceCenter a) (φ : Plane ≃L[ℝ] Plane)
    (hφ : ∀ w, ‖φ w‖ = ‖w‖)
    (he : ∀ (w : ↥S) (ν : GlobalPlumbingPushOff.NormalDisk), (ν : Plane) = φ w →
      (h w).val = blockIn T 1 v (jointPush (T.sign 1 v) (y, ν))) : PathRigid h := by
  have hr0 : 0 < ρ / 2 := half_pos hρ
  have hr : ρ / 2 ≤ normalRadius := (half_le_self hρ.le).trans hρn
  let m₀ := sourceCircle T v y hy (ρ / 2) hr0 hr
  have hnull := row3SourceMeridianNull T v y hy (ρ / 2) hr0 hr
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
  rfl

theorem row3CollarFreeGoodBasis (T : LevelTree) :
    ∀ x ∈ collarFreeSpine T, ∀ U : Set (CollarFree T), IsOpen U → x ∈ U →
      ∃ F : FlatPiece (collarFreeSpine T) Ambient, x ∈ range F.Φ ∧ range F.Φ ⊆ U ∧
        LoopDead (collarFreeSpine T) (collarFreeInclusion T) (range F.Φ) := by
  intro x hx U hU hxU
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
        refine row3SlicePathRigid T w hρ hρn (S := F.B₁ \ F.Z₁) (fun z hz => ?_) (fun z hz0 hzρ => ?_) _ y hy φ hφ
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
        refine row3SlicePathRigid T w hρ hρn (S := F.B₂ \ F.Z₂) (fun w hw => ?_) (fun w hw0 hwρ => ?_) _ y hy φ hφ
          (fun w ν hν => ?_)
        · rw [hB, hZ] at hw
          exact ⟨hw.2, mem_ball_zero_iff.mp hw.1⟩
        · rw [hB, hZ]
          exact ⟨mem_ball_zero_iff.mpr hwρ, hw0⟩
        · exact congrArg (blockIn T 1 _) (he w.val ⟨z'.2.1, w.2.1⟩ ν hν)
      · have hZ : F.Z₂ = ∅ := (zero_set_cases F.hZ₂).resolve_right fun h => h0 (by rw [h]; rfl)
        exact convex_pathRigid (by rw [hZ, sdiff_empty]; exact F.convex₂) _

theorem row3CollarInjObligation (T : LevelTree) :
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
  have hbasis := row3CollarFreeGoodBasis T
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

/-- The old-carrier low-spine inclusion has bijective fundamental-group map. -/
theorem row3LowSpinePi1Source (T : LevelTree) (hT : LowNonterminal T 2) :
    (threeStagePrefix T \ lowSpine T).Nonempty ∧
      ∀ y : ThreeStageLowSpineComplement T,
        Function.Bijective (FundamentalGroup.map (lowSpineRootInclusion T) y) := by
  constructor
  · have hk := hT 0 (by omega) (rootVertex T)
    let w : Vertex T 1 := (T.children 0).symm ⟨rootVertex T, ⟨0,hk⟩⟩
    exact ⟨meridianPoint T w ⟨1,by simp⟩,meridianPoint_mem T w ⟨1,by simp⟩⟩
  · intro y
    exact ⟨injective_of_collar T (row3CollarInjObligation T) y,
      surjective_of_collar T (collarSurjObligation_holds T) y⟩

theorem lowSpinePi1_of_lowNonterminal (T : LevelTree) (hT : LowNonterminal T 2) :
    (lowerSpine (carriedSpines T 2) 1)ᶜ.Nonempty ∧
    ∀ x : SpineComplement (carriedSpines T 2) 1,
      Function.Bijective (FundamentalGroup.map
        (spineInclusion (carriedSpines T 2) (j := 0) (k := 1) (by decide)) x) := by
  let e := complementHomeomorph T (lowSpine T) 1 (spine_pushforward T)
  let f := complementHomeomorph T (coreImage T 0 (rootVertex T)) 0 (rootSpine_pushforward T)
  obtain ⟨hne,hbij⟩ := row3LowSpinePi1Source T hT
  constructor
  · obtain ⟨x,hx⟩ := hne
    exact ⟨(e ⟨x,hx⟩).val,(e ⟨x,hx⟩).property⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    let i := ActualLowSpinePi1Next.lowSpineRootInclusion T
    let k := spineInclusion (carriedSpines T 2) (j := 0) (k := 1) (by decide)
    have hmap : (FundamentalGroup.map k (e x)).comp (FundamentalGroup.map e.toHomotopyEquiv.toFun x) =
        (FundamentalGroup.map f.toHomotopyEquiv.toFun (i x)).comp (FundamentalGroup.map i x) := by
      ext z
      exact (Path.Homotopic.Quotient.map_comp (p := z.asHom) (f := e.toHomotopyEquiv.toFun) (g := k)).symm.trans
        (Path.Homotopic.Quotient.map_comp (p := z.asHom) (f := i) (g := f.toHomotopyEquiv.toFun))
    apply (Function.Bijective.of_comp_iff _ (pi1_homeomorph_bijective e x)).mp
    change Function.Bijective ((FundamentalGroup.map k (e x)).comp (FundamentalGroup.map e.toHomotopyEquiv.toFun x))
    rw [hmap]
    exact (pi1_homeomorph_bijective f (i x)).comp (hbij x)

/-- A3 for A2, with the exact frozen universal target type. -/
theorem row3LowSpinePi1Target_holds : lowSpinePi1Target := lowSpinePi1_of_lowNonterminal
end Poincare4D.Thm51Rows34
