import I5CPi1Transport

/-!
# §10 H1 Improvement 5 (`I5C`) — Unconditional Proof of L5 (`InteriorTwoHandlePi1Leaf`)

Proves `interiorTwoHandlePi1Leaf_holds : InteriorTwoHandlePi1Leaf U` with NO open hypotheses,
combining `DiskAttachment` for the 2-disk core (`Disk 2`) and 3-disk cocore (`CD 2`) with
`Res.retract_core` and `Res.retract_cocore`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Core disk attachment structure for an interior 2-handle site on `M ∪ D`. -/
def coreDiskAttachment {X M : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (hX : IsClosed X) (hM : IsClosed M) (hfr : frontier X ⊆ M)
    (hM_disj : Disjoint (coreSide X mode) M)
    (S : HandleSiteR2 X N mode) (hp : S.placement = .interior) (hk : S.k = 2) :
    DiskAttachment (Disk 2) (M ∪ S.disk : Set (W U)) (Subtype.val ⁻¹' M) where
  hM := hM.preimage continuous_subtype_val
  f := fun z => ⟨S.core (diskCast hk (retractBall z)), Or.inr ⟨diskCast hk (retractBall z), by
    have : ∀ {k : ℕ} (hk' : k = 2) {u : Disk 2}, u ∈ closedBall 0 1 →
        diskCast hk' u ∈ coreDom .interior k := by rintro _ rfl u hu; exact hu
    exact hp ▸ this hk (retractBall_mem z), rfl⟩⟩
  hf := (S.smooth.continuous.comp ((diskCast_continuous hk).comp retractBall_continuous)).subtype_mk _
  hinj := fun x hx y hy hEq => by
    have h1 : S.core (diskCast hk x) = S.core (diskCast hk y) := by
      simpa only [retractBall_eq_of_mem hx, retractBall_eq_of_mem hy] using congrArg Subtype.val hEq
    have hdom : ∀ {k : ℕ} (hk' : k = 2) {u : Disk 2}, u ∈ closedBall 0 1 →
        diskCast hk' u ∈ coreDom .interior k := by rintro _ rfl u hu; exact hu
    have h2 := S.injOn (hp ▸ hdom hk hx) (hp ▸ hdom hk hy) h1
    have hinj_c : ∀ {k : ℕ} (hk' : k = 2), Injective (diskCast hk') := by rintro _ rfl; exact injective_id
    exact hinj_c hk h2
  hbdry := by
    rintro _ ⟨z, hz, rfl⟩
    change S.core (diskCast hk (retractBall z)) ∈ M
    rw [retractBall_eq_of_mem (sphere_subset_closedBall hz)]
    exact hfr (S.attaching ⟨diskCast hk z, hp ▸ diskCast_mem_sphere hk hz, rfl⟩)
  hdisj := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hm
    change S.core (diskCast hk (retractBall z)) ∈ M at hm
    rw [retractBall_eq_of_mem (ball_subset_closedBall hz)] at hm
    have hside : S.core (diskCast hk z) ∈ coreSide X mode := by
      apply S.side
      refine ⟨diskCast hk z, ?_, rfl⟩
      have hb : ∀ {k : ℕ} (hk' : k = 2) {u : Disk 2}, u ∈ ball (0 : Disk 2) 1 →
          diskCast hk' u ∈ coreDom .interior k \ attachArc .interior k := by
        rintro _ rfl u hu; simp [coreDom, attachArc, hu]
      exact hp ▸ hb hk hz
    exact disjoint_left.mp hM_disj hside hm
  hcover := by
    ext ⟨w, hw⟩; simp only [mem_union, mem_preimage, mem_image, mem_univ, iff_true]
    rcases hw with hm | ⟨u, hu, rfl⟩
    · exact Or.inl hm
    · right
      have hinv : ∀ {k : ℕ} (hk' : k = 2) (v : Disk k), v ∈ coreDom .interior k →
          ∃ z ∈ closedBall (0 : Disk 2) 1, diskCast hk' z = v := by rintro _ rfl v hv; exact ⟨v, hv, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hinv hk u (hp ▸ hu)
      exact ⟨z, hz, Subtype.ext (by rw [retractBall_eq_of_mem hz])⟩

/-- Cocore disk attachment structure for an interior 2-handle on `M ∪ C`. -/
def cocoreDiskAttachment {Y T O M : Set (W U)} {p : Placement} {k : ℕ}
    (hM : IsClosed M) (hfr : frontier Y ⊆ M) (hM_disj : Disjoint (T \ frontier Y) M)
    (CC : CocoreR2 Y T O p k) (hp : p = .interior) (hk : k = 2) :
    DiskAttachment (CD 2) (M ∪ CC.set : Set (W U)) (Subtype.val ⁻¹' M) where
  hM := hM.preimage continuous_subtype_val
  f := fun q => ⟨CC.map (hk ▸ retractBall q), Or.inr ⟨hk ▸ retractBall q, by
    have : ∀ {m : ℕ} (hm : m = 2) {u : CD 2}, u ∈ closedBall 0 1 →
        (hm ▸ u : CD m) ∈ cocoreDom .interior m := by rintro _ rfl u hu; exact hu
    exact hp ▸ this hk (retractBall_mem q), rfl⟩⟩
  hf := by
    have hc : Continuous (fun q : CD 2 => (hk ▸ retractBall q : CD k)) := by
      have : ∀ {m : ℕ} (hm : m = 2), Continuous (fun q : CD 2 => (hm ▸ retractBall q : CD m)) := by
        rintro _ rfl; exact retractBall_continuous
      exact this hk
    exact (CC.continuous.comp hc).subtype_mk _
  hinj := fun x hx y hy hEq => by
    have h1 : CC.map (hk ▸ x) = CC.map (hk ▸ y) := by
      simpa only [retractBall_eq_of_mem hx, retractBall_eq_of_mem hy] using congrArg Subtype.val hEq
    have hdom : ∀ {m : ℕ} (hm : m = 2) {u : CD 2}, u ∈ closedBall 0 1 →
        (hm ▸ u : CD m) ∈ cocoreDom .interior m := by rintro _ rfl u hu; exact hu
    have h2 := CC.injOn (hp ▸ hdom hk hx) (hp ▸ hdom hk hy) h1
    have hinj_c : ∀ {m : ℕ} (hm : m = 2) {u v : CD 2}, (hm ▸ u : CD m) = (hm ▸ v : CD m) → u = v := by
      rintro _ rfl _ _ h; exact h
    exact hinj_c hk h2
  hbdry := by
    rintro _ ⟨q, hq, rfl⟩
    change CC.map (hk ▸ retractBall q) ∈ M
    rw [retractBall_eq_of_mem (sphere_subset_closedBall hq)]
    have hs : ∀ {m : ℕ} (hm : m = 2) {u : CD 2}, u ∈ sphere (0 : CD 2) 1 →
        (hm ▸ u : CD m) ∈ sphere 0 1 ∩ cocoreDom .interior m := by
      rintro _ rfl u hu; exact ⟨hu, sphere_subset_closedBall hu⟩
    exact hfr (CC.boundary ⟨hk ▸ q, hp ▸ hs hk hq, rfl⟩)
  hdisj := by
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hm
    change CC.map (hk ▸ retractBall q) ∈ M at hm
    rw [retractBall_eq_of_mem (ball_subset_closedBall hq)] at hm
    have hb : ∀ {m : ℕ} (hm : m = 2) {u : CD 2}, u ∈ ball (0 : CD 2) 1 →
        (hm ▸ u : CD m) ∈ ball 0 1 ∩ cocoreDom .interior m := by
      rintro _ rfl u hu; exact ⟨hu, ball_subset_closedBall hu⟩
    exact disjoint_left.mp hM_disj (CC.inside ⟨hk ▸ q, hp ▸ hb hk hq, rfl⟩) hm
  hcover := by
    ext ⟨w, hw⟩; simp only [mem_union, mem_preimage, mem_image, mem_univ, iff_true]
    rcases hw with hm | ⟨u, hu, rfl⟩
    · exact Or.inl hm
    · right
      have hinv : ∀ {m : ℕ} (hm : m = 2) (v : CD m), v ∈ cocoreDom .interior m →
          ∃ q ∈ closedBall (0 : CD 2) 1, (hm ▸ q : CD m) = v := by rintro _ rfl v hv; exact ⟨v, hv, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hinv hk u (hp ▸ hu)
      exact ⟨q, hq, Subtype.ext (by rw [retractBall_eq_of_mem hq])⟩

theorem interiorTwoHandlePi1Leaf_holds : InteriorTwoHandlePi1Leaf U := by
  intro mode X N hX S hp hk O hO hSO Res
  let Y := Res.tail
  let T := trace mode X Y
  let D := (S 0).disk
  let C := (Res.cocore 0).set
  have hD_eq : (⋃ i : Fin 1, (S i).disk) = D := by ext w; simp [D]
  have hC_eq : (⋃ i : Fin 1, (Res.cocore i).set) = C := by ext w; simp [C]
  have hret_core : StratRetract U T (frontier X ∪ D) := hD_eq ▸ Res.retract_core
  have hret_cocore : StratRetract U T (frontier Y ∪ C) := hC_eq ▸ Res.retract_cocore
  have hcs_disj : Disjoint (coreSide X mode) (frontier X) := by
    rw [disjoint_left]; intro w h1 h2
    cases mode with
    | attach => exact h1 (hX.frontier_subset h2)
    | subtract => exact h2.2 h1
  let A₁ := coreDiskAttachment hX isClosed_frontier Subset.rfl hcs_disj (S 0) hp hk
  let A₂ := cocoreDiskAttachment isClosed_frontier Subset.rfl disjoint_sdiff_self_left (Res.cocore 0) hp hk
  have hfrX_T : frontier X ⊆ T := subset_union_left.trans hret_core.1
  have hfrY_T : frontier Y ⊆ T := subset_union_left.trans hret_cocore.1
  let iX : C(frontier X, T) := ⟨fun x => ⟨x.val, hfrX_T x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let iY : C(frontier Y, T) := ⟨fun y => ⟨y.val, hfrY_T y.property⟩, continuous_subtype_val.subtype_mk _⟩
  let : PathConnectedSpace (sphere (0 : Disk 2) 1) := by
    have hrank : 1 < Module.rank ℝ (Disk 2) := by
      rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]; norm_num
    exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  obtain ⟨eCore, heCore⟩ := stratRetract_homotopyEquiv hret_core
  obtain ⟨eCocore, heCocore⟩ := stratRetract_homotopyEquiv hret_cocore
  have hiX_pi0 : ∀ z : T, ∃ x : frontier X, Joined z (iX x) := by
    intro z
    have hz1 : Joined z (eCore.toFun (eCore.invFun z)) := by
      obtain ⟨H⟩ := eCore.right_inv
      exact ⟨{ toFun := fun t => H (⟨1 - t.val, sub_nonneg.mpr t.property.2, by linarith [t.property.1]⟩, z)
               continuous_toFun := H.continuous.comp (((continuous_const.sub continuous_subtype_val).subtype_mk _).prodMk continuous_const)
               source' := by simpa using H.apply_one z
               target' := by simpa using H.apply_zero z }⟩
    let k := eCore.invFun z
    rcases k.property with hfr | ⟨u, hu, huw⟩
    · exact ⟨⟨k.val, hfr⟩, hz1⟩
    · have hinv : ∀ {m : ℕ} (hm : m = 2) (v : Disk m), v ∈ coreDom .interior m →
          ∃ v' ∈ closedBall (0 : Disk 2) 1, diskCast hm v' = v := by rintro _ rfl v hv; exact ⟨v, hv, rfl⟩
      obtain ⟨v', hv', rfl⟩ := hinv hk u (hp ▸ hu)
      obtain ⟨p⟩ := ((convex_closedBall (0 : Disk 2) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩).joinedIn
        _ hv' _ (sphere_subset_closedBall (circlePoint_mem_sphere 0))
      refine ⟨siteBoundaryBase (S 0) hp hk, hz1.trans ⟨{
        toFun := fun t => ⟨(S 0).core (diskCast hk (p t)), hret_core.1 (Or.inr ⟨diskCast hk (p t), by
          have : ∀ {m : ℕ} (hm : m = 2) {q : Disk 2}, q ∈ closedBall 0 1 → diskCast hm q ∈ coreDom .interior m := by
            rintro _ rfl q hq; exact hq
          exact hp ▸ this hk (p.property t), rfl⟩)⟩
        continuous_toFun := ((S 0).smooth.continuous.comp ((diskCast_continuous hk).comp p.continuous)).subtype_mk _
        source' := Subtype.ext (by rw [p.source, heCore]; exact huw)
        target' := Subtype.ext (by rw [p.target]; rfl) }⟩⟩
  have hiX_pi1 : ∀ x : frontier X, Surjective (FundamentalGroup.map iX x) := by
    intro x
    let eM : frontier X ≃ₜ (Subtype.val ⁻¹' frontier X : Set (frontier X ∪ D : Set (W U))) :=
      { toFun := fun a => ⟨⟨a.val, Or.inl a.property⟩, a.property⟩
        invFun := fun b => ⟨b.val.val, b.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have hcomp : iX = (eCore.toFun.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(_, _))).comp eM.toContinuousMap := by
      ext a; simp [iX, heCore, eM]
    rw [hcomp]
    have h1 := (fundamentalGroupMulEquivOfHomotopyEquiv eCore ⟨x.val, Or.inl x.property⟩ (iX x)
      (by simp [iX, heCore])).surjective
    have h2 := A₁.pi1_surjective (eM x)
    have h3 := (fundamentalGroupMulEquivOfHomotopyEquiv eM.toHomotopyEquiv x (eM x) rfl).surjective
    intro g
    obtain ⟨g1, rfl⟩ := h1 g; obtain ⟨g2, rfl⟩ := h2 g1; obtain ⟨g3, rfl⟩ := h3 g2
    exact ⟨g3, by
      apply CategoryTheory.End.ext
      simp only [FundamentalGroup.map, FundamentalGroup.mapOfEq_apply, fundamentalGroupMulEquivOfHomotopyEquiv]
      rfl⟩
  let eMY : frontier Y ≃ₜ (Subtype.val ⁻¹' frontier Y : Set (frontier Y ∪ C : Set (W U))) :=
    { toFun := fun a => ⟨⟨a.val, Or.inl a.property⟩, a.property⟩
      invFun := fun b => ⟨b.val.val, b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hiY_path : ∀ (a b : frontier Y) (β : Path (iY a) (iY b)),
      ∃ β' : Path a b, β.Homotopic (β'.map iY.continuous) := by
    intro a b β
    obtain ⟨δ₁, hδ₁⟩ := stratRetract_path_homotopic_into hret_cocore ⟨a.val, Or.inl a.property⟩ ⟨b.val, Or.inl b.property⟩ β
    obtain ⟨δ₂, hδ₂⟩ := A₂.path_homotopic_into (eMY a) (eMY b) δ₁
    let β' : Path a b := δ₂.map eMY.symm.continuous
    refine ⟨β', hδ₁.trans ?_⟩
    have hmap := hδ₂.map eCocore.toFun
    have hEq : (δ₂.map continuous_subtype_val).map eCocore.toFun.continuous = β'.map iY.continuous := by
      ext t; simp [β', iY, heCocore, eMY]
    rwa [hEq] at hmap
  have hiY_pi1 : ∀ y : frontier Y, Injective (FundamentalGroup.map iY y) := by
    intro y
    have hcomp : iY = (eCocore.toFun.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(_, _))).comp eMY.toContinuousMap := by
      ext a; simp [iY, heCocore, eMY]
    rw [hcomp]
    have h1 := (fundamentalGroupMulEquivOfHomotopyEquiv eCocore ⟨y.val, Or.inl y.property⟩ (iY y)
      (by simp [iY, heCocore])).injective
    have h2 := (A₂.pi1_bijective (eMY y)).1
    have h3 := (fundamentalGroupMulEquivOfHomotopyEquiv eMY.toHomotopyEquiv y (eMY y) rfl).injective
    intro a b hab
    exact h3 (h2 (h1 (by simpa [FundamentalGroup.map, FundamentalGroup.mapOfEq_apply,
      fundamentalGroupMulEquivOfHomotopyEquiv] using hab)))
  have hkill : ((siteBoundaryLoop (S 0) hp hk).map iX.continuous).Homotopic
      (Path.refl (iX (siteBoundaryBase (S 0) hp hk))) := by
    have hmem : ∀ (u t : unitInterval), (S 0).core (diskCast hk ((1 - (u : ℝ)) • circlePoint t + (u : ℝ) • circlePoint 0)) ∈ T := fun u t => by
      apply hret_core.1; right
      refine ⟨diskCast hk ((1 - (u : ℝ)) • circlePoint t + (u : ℝ) • circlePoint 0), ?_, rfl⟩
      have hcb : (1 - (u : ℝ)) • circlePoint t + (u : ℝ) • circlePoint 0 ∈ closedBall (0 : Disk 2) 1 :=
        (convex_closedBall (0 : Disk 2) 1) (sphere_subset_closedBall (circlePoint_mem_sphere t))
          (sphere_subset_closedBall (circlePoint_mem_sphere 0)) (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
      have : ∀ {m : ℕ} (hm : m = 2) {q : Disk 2}, q ∈ closedBall 0 1 → diskCast hm q ∈ coreDom .interior m := by
        rintro _ rfl q hq; exact hq
      exact hp ▸ this hk hcb
    exact ⟨{
      toFun := fun p => ⟨(S 0).core (diskCast hk ((1 - (p.1 : ℝ)) • circlePoint p.2 + (p.1 : ℝ) • circlePoint 0)), hmem p.1 p.2⟩
      continuous_toFun := ((S 0).smooth.continuous.comp ((diskCast_continuous hk).comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (circlePoint_continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)))).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp [siteBoundaryLoop, iX])
      map_one_left := fun t => Subtype.ext (by simp [siteBoundaryBase, iX])
      prop' := fun u t ht => Subtype.ext (by
        rcases ht with rfl | rfl
        · simp [siteBoundaryLoop, iX, ← add_smul]
        · simp [siteBoundaryLoop, iX, circlePoint_one, ← add_smul]) }⟩
  constructor
  · intro r base loop hdisj hgen
    exact generatesPi1Normal_pullback iY hiY_path hiY_pi1
      (generatesPi1Normal_pushforward iX hiX_pi0 hiX_pi1 hgen)
  · intro r base loop hdisj hgen
    have hT := generatesPi1Normal_pushforward iX hiX_pi0 hiX_pi1 hgen
    have hT_cons : GeneratesPi1Normal (Fin.cons (iX (siteBoundaryBase (S 0) hp hk)) (fun i => iY (liftUntouchedBase Res.outside hdisj i)))
        (Fin.cons ((siteBoundaryLoop (S 0) hp hk).map iX.continuous)
          (fun i => (liftUntouchedLoop Res.outside hdisj i).map iY.continuous)) := by
      intro z
      convert hT z using 2
      ext g
      constructor <;> (rintro ⟨i, β, rfl⟩; refine Fin.cases ?_ (fun j => ?_) i <;> exact ⟨_, β, rfl⟩)
    exact generatesPi1Normal_pullback iY hiY_path hiY_pi1 (generatesPi1Normal_drop_null hkill hT_cons)

end Poincare4D.H1.Handle.I5C
