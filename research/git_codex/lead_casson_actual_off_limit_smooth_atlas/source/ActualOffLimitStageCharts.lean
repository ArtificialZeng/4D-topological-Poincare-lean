import ActualOffLimitStageDomain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap blockIn)
open CorrectedPresentation
open SmoothStageLead ActualExplicitSeam
open SBA5 (transport_source transport_apply)
open SBA5.BaseR2
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet)

variable {T : LevelTree} {n m : ℕ} (hT : NoTerminalVertices T)

theorem stageMap_injective (h : n ≤ m) : Injective (stageMap T h) :=
  Set.inclusion_injective (PlacementContractR3.stageSet_mono T h)

theorem seamLocus_stageMap_iff (h : n ≤ m) {x : Stage T n}
    (hx : x ∈ offStageDomain hT n n) :
    stageMap T h x ∈ seamLocus T m ↔ x ∈ seamLocus T n := by
  constructor
  · intro hs
    obtain ⟨s,a,ha⟩ := mem_iUnion.mp hs
    by_cases hs : s.d < n
    · let t : SeamIndex T n := ⟨s.d,hs,s.w⟩
      have he : stageMap T h (t.childMark a) = stageMap T h x :=
        (stageMap_childMark h t a).trans ha
      exact mem_iUnion.mpr ⟨t,a,stageMap_injective h he⟩
    · exfalso
      have ha' : nodeBlock T (s.d+1) s.w
          (FiniteCorrectedOuterMark.correctedMark (T.sign (s.d+1) s.w) a) = x.val :=
        congrArg Subtype.val ha
      have hm : x.val ∈ levelSet T (s.d+1) :=
        mem_iUnion.mpr ⟨s.w,_,ha'⟩
      exact hx (antitone_levelSet T (Nat.succ_le_succ (Nat.le_of_not_lt hs)) hm)
  · intro hs
    obtain ⟨s,hs⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨liftIndex h s, (stageMap_closedSeam h s) ▸ mem_image_of_mem _ hs⟩

/-- The same original coordinates on the open finite-stage domains away from the collapsed ends. -/
structure MatchedCharts (h : n ≤ m) where
  old : OpenPartialHomeomorph (Stage T n) H4
  new : OpenPartialHomeomorph (Stage T m) H4
  old_mem : old ∈ (smoothStage T n).charts.atlas
  new_mem : new ∈ (smoothStage T m).charts.atlas
  source_iff : ∀ x ∈ offStageDomain hT n n, stageMap T h x ∈ new.source ↔ x ∈ old.source
  apply_eq : ∀ x ∈ offStageDomain hT n n, x ∈ old.source → new (stageMap T h x) = old x

namespace MatchedCharts
variable {hT} {h : n ≤ m} (c : MatchedCharts hT h)

theorem image_source :
    stageMap T h '' (c.old.source ∩ offStageDomain hT n n) =
      c.new.source ∩ offStageDomain hT n m := by
  ext y
  constructor
  · rintro ⟨x,⟨hc,hx⟩,rfl⟩
    exact ⟨(c.source_iff x hx).mpr hc, (mem_offStageDomain_stageMap hT h).mpr hx⟩
  · rintro ⟨hc,hy⟩
    obtain ⟨x,rfl⟩ := mem_range_stageMap_of_offStageDomain hT h hy
    have hx := (mem_offStageDomain_stageMap hT h).mp hy
    exact ⟨x,⟨(c.source_iff x hx).mp hc,hx⟩,rfl⟩

theorem inverse_eq {y : H4} (hy : y ∈ c.old.target)
    (hs : c.old.symm y ∈ offStageDomain hT n n) :
    stageMap T h (c.old.symm y) = c.new.symm y := by
  have ho := c.old.map_target hy
  have hn := (c.source_iff _ hs).mpr ho
  have hv := (c.apply_eq _ hs ho).trans (c.old.right_inv hy)
  exact (c.new.left_inv hn).symm.trans (congrArg c.new.symm hv)

theorem restricted_target_eq :
    c.old '' (c.old.source ∩ offStageDomain hT n n) =
      c.new '' (c.new.source ∩ offStageDomain hT n m) := by
  rw [← c.image_source]
  rw [image_image]
  exact image_congr fun x hx => (c.apply_eq x hx.2 hx.1).symm

end MatchedCharts

private abbrev raw (T : LevelTree) := SBA5.BaseR3.rawFamily T SBase.a1_holds

private theorem base_source_iff {k d : ℕ} {hd : d ≤ k} {v : Vertex T d}
    {i : (raw T d v).I} {hn : Nonempty (offBlock T k d hd v)} {x : Stage T k} :
    x ∈ (baseChart T k (raw T) ⟨d,hd,v,i,hn⟩).source ↔
      ∃ p ∈ ((raw T d v).chart i).source,
        blockIn T k d hd v p = x ∧ x ∉ seamLocus T k := by
  rw [baseChart, transport_source]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p.val,hp,rfl,p.property⟩
  · rintro ⟨p,hp,rfl,hs⟩
    exact ⟨⟨p,hs⟩,hp,rfl⟩

private theorem base_apply {k d : ℕ} {hd : d ≤ k} {v : Vertex T d}
    {i : (raw T d v).I} {hn : Nonempty (offBlock T k d hd v)}
    (p : offBlock T k d hd v) :
    baseChart T k (raw T) ⟨d,hd,v,i,hn⟩ (blockIn T k d hd v p.val) =
      (raw T d v).chart i p.val :=
  transport_apply _ _ _ _ _ p

theorem matchedCharts_cover (h : n ≤ m) (x : Stage T n) (hx : x ∈ offStageDomain hT n n) :
    ∃ c : MatchedCharts hT h, x ∈ c.old.source := by
  by_cases hs : x ∈ seamLocus T n
  · obtain ⟨s,hs⟩ := mem_iUnion.mp hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((rounded s).cover hs)
    exact ⟨⟨roundedChart s i, roundedChart (liftIndex h s) i,
      rounded_mem_atlas s i, rounded_mem_atlas (liftIndex h s) i,
      fun y _ => stageMap_mem_rounded_source_iff h s i y,
      fun _ _ hy => rounded_apply_lift h s i hy⟩,hi⟩
  · obtain ⟨⟨d,hd,v,i,hn⟩, hx₀⟩ := (base T n).cover x hs
    have hr := base_source_iff.mp hx₀
    obtain ⟨p,hp,rfl,-⟩ := hr
    have hn' : Nonempty (offBlock T m d (hd.trans h) v) := by
      refine ⟨⟨p,?_⟩⟩
      change blockIn T m d (hd.trans h) v p ∉ seamLocus T m
      rw [← stageMap_blockIn h d hd v p]
      exact fun hm => hs ((seamLocus_stageMap_iff hT h hx).mp hm)
    let c : OpenPartialHomeomorph (Stage T n) H4 := baseChart T n (raw T) ⟨d,hd,v,i,hn⟩
    let e : OpenPartialHomeomorph (Stage T m) H4 := baseChart T m (raw T) ⟨d,hd.trans h,v,i,hn'⟩
    refine ⟨⟨c,e,base_mem_atlas T n ⟨d,hd,v,i,hn⟩,
      base_mem_atlas T m ⟨d,hd.trans h,v,i,hn'⟩,?_,?_⟩,hx₀⟩
    · intro y hy
      change stageMap T h y ∈ (baseChart T m (raw T) ⟨d,hd.trans h,v,i,hn'⟩).source ↔
        y ∈ (baseChart T n (raw T) ⟨d,hd,v,i,hn⟩).source
      rw [base_source_iff, base_source_iff]
      constructor
      · rintro ⟨q,hq,he,ho⟩
        exact ⟨q,hq,stageMap_injective h ((stageMap_blockIn h d hd v q).trans he),
          fun hy' => ho ((seamLocus_stageMap_iff hT h hy).mpr hy')⟩
      · rintro ⟨q,hq,rfl,ho⟩
        exact ⟨q,hq,(stageMap_blockIn h d hd v q).symm,
          fun hy' => ho ((seamLocus_stageMap_iff hT h hy).mp hy')⟩
    · intro y hy hcy
      obtain ⟨q,hq,rfl,ho⟩ := base_source_iff.mp hcy
      have ho' : blockIn T m d (hd.trans h) v q ∉ seamLocus T m := by
        rw [← stageMap_blockIn h d hd v q]
        exact fun hy' => ho ((seamLocus_stageMap_iff hT h hy).mp hy')
      change baseChart T m (raw T) ⟨d,hd.trans h,v,i,hn'⟩ (stageMap T h (blockIn T n d hd v q)) =
        baseChart T n (raw T) ⟨d,hd,v,i,hn⟩ (blockIn T n d hd v q)
      rw [stageMap_blockIn h d hd v q, base_apply (p := ⟨q,ho'⟩), base_apply (p := ⟨q,ho⟩)]

end Poincare4D.ActualOffLimitStage
