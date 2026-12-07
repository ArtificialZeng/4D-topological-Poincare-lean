import Poincare4DModern.Core.OAI_P1C_PositiveStageInsert4D
import Poincare4DModern.Core.OAI_P1C_PreparedDomainNonVacuity4D

/-! Positive-depth corner-domain model. Extend one layer, and if the
chosen leaf has no sites insert an actual positive-genus stage in the
embedded disk, retaining one regular root meridian support. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff

private theorem nonempty_terminal_extend_P1C {x : Tower}
    {a : x.Terminal → Tower} (j : x.Terminal) (h : Nonempty (a j).Terminal) :
    Nonempty (x.extend a).Terminal := by
  induction x with
  | terminal g =>
    rcases j with ⟨⟩
    exact h
  | attach r k ih =>
    rcases j with ⟨i,j⟩
    obtain ⟨v⟩ := ih i (a := Tower.extensionAt a i) j h
    exact ⟨⟨i,v⟩⟩

private theorem nonempty_family_terminal_extend_P1C
    {V : Set complexTwoSpace} {G : TowerFamily Unit V}
    {z : G.Terminal → Tower} (c : G.CompatibleExtensions z)
    (j : G.Terminal) (hn : Nonempty (z j).Terminal) :
    Nonempty c.extend.Terminal := by
  obtain ⟨v⟩ := nonempty_terminal_extend_P1C
    (a := TowerFamily.extensionAt z j.1) j.2 hn
  exact ⟨⟨j.1,v⟩⟩

private theorem nonempty_terminal_of_positive_singleLevel_P1C
    {m : StageType} {r : TowerStage m} {k : r.Outlet → Tower}
    (h : ∀ i, (k i).HasLevels []) (hs : r.surface.sites.sites.Nonempty) :
    Nonempty (Tower.attach r k).Terminal := by
  obtain ⟨p,hp⟩ := hs
  let i : r.Outlet := ⟨(⟨p,hp⟩,.second),Or.inr rfl⟩
  have hn : Nonempty (k i).Terminal := by
    rw [Tower.eq_leaf_of_depth_nil (h i)]
    exact ⟨()⟩
  obtain ⟨v⟩ := hn
  exact ⟨⟨i,v⟩⟩

/-- With no handle sites the attaching chart is indeed the embedded
framed disk, including its zero-section and inward open disk. -/
private theorem emptyStage_framedDisk_P1C {m : StageType} (s : TowerStage m)
    (hs : s.surface.sites.sites = ∅) :
    DiffeoOn s.surface.attachingBoundary.chart (zeroSlice closedUnitDisk) ∧
      s.surface.attachingBoundary.chart '' zeroSlice (ball (0 : ℂ) 1) ⊆
        s.interiorSupport := by
  have hP := (surface_of_no_sites (C := s.surface.sites) hs).2.1
  let f := s.surface.attachingBoundary.chart
  have hf : DiffeoOn f (zeroSlice closedUnitDisk) := by
    change DiffeoOn (s.surface.chart ∘ s.surface.sites.thickenedBase) _
    rw [← hP]
    exact s.surface.sites.thickenedBase_diffeoOn.join s.surface.diffeoOn
      s.surface.sites.thickenedBase_maps
  refine ⟨hf, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hzD : z ∈ zeroSlice closedUnitDisk :=
    ⟨mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le,hz.2⟩
  have hzP : z ∈ zeroSlice s.surface.sites.puncturedDisk := hP.symm ▸ hzD
  refine Or.inl ⟨?_,?_⟩
  · rw [FramedSurface.image_eq]
    exact mem_image_of_mem _ (s.surface.sites.thickenedBase_maps hzP)
  · rintro ⟨y,hy,heq⟩
    have yD : y ∈ zeroSlice closedUnitDisk :=
      ⟨mem_closedUnitDisk_iff.mpr (attachingCircle_iff.mp hy).1.le,
        (attachingCircle_iff.mp hy).2⟩
    have hzy := hf.injOn yD hzD heq
    exact (mem_ball_zero_iff.mp hz.1).ne
      ((congrArg (fun w : complexTwoSpace => ‖w.1‖) hzy).symm.trans
          (attachingCircle_iff.mp hy).1)

/-- Take a further level while retaining a nonempty terminal branch.
For a chosen empty leaf, replace its embedded disk by an actual
positive-genus stage. The meridian support on the root collar is chosen
before that surgery and the discarded and inserted stages both miss it. -/
theorem exists_positive_nextTower_P1C
    {V : Set complexTwoSpace} {a : Unit → Collar V}
    (p : AmbientTowerDomain a)
    {G : TowerFamily Unit V} (u : G.HasCollars a) (g : G.ExteriorCondition ∅)
    (k : List StageType) (lev : ∀ i, (G i).tower.HasLevels k)
    (hne : Nonempty G.Terminal) (m : StageType) :
    ∃ R : TowerFamily Unit V, R.HasCollars a ∧ R.ExteriorCondition ∅ ∧
      (∀ i, (R i).tower.HasLevels (k++[m])) ∧ Nonempty R.Terminal := by
  classical
  obtain ⟨_, b, _⟩ := g.exists_diskFamily_disjoint p.openDomain
  obtain ⟨_, b, v⟩ := u.exists_terminalDisks_with_meridian_lifts p b
    (by simpa using g.liftsTransport)
  obtain ⟨Y,hY,z,c,levz,hR⟩ := b.exists_resolved_family g.inessential
    (b.supportConditions_cappedSupport p.openDomain) (u.finiteDisjointSupports p b v)
    (fun _ e => (mem_singleton_iff.mp e).symm ▸ by
      rw [sdiff_empty]; exact ⟨Subset.rfl,fun _ _ => id⟩) m
  have hR0 : c.extend.ExteriorCondition ∅ := mem_singleton_iff.mp hY ▸ hR
  let j := Classical.choice hne
  obtain ⟨s,h,hs,hlev⟩ := Tower.exists_attachment_of_depth_cons (levz j)
  by_cases hpos : s.surface.sites.sites.Nonempty
  · have hnz : Nonempty (z j).Terminal := hs.symm ▸
      nonempty_terminal_of_positive_singleLevel_P1C hlev hpos
    exact ⟨c.extend,u,hR0,fun i => c.grade i (lev i) levz,
      nonempty_family_terminal_extend_P1C c j hnz⟩
  have hse := Set.not_nonempty_iff_eq_empty.mp hpos
  have hsEmpty : IsEmpty s.Outlet := ⟨fun i => (s.surface.no_ports hse).false i.1⟩
  have hzj : z j = Tower.singleStage s := by
    rw [hs,Tower.singleStage]
    congr 1
    funext i
    exact (hsEmpty.false i).elim
  have cover : c.extend.HasCollars a := u
  obtain ⟨D,hD,hdx⟩ := p.admitsCornerTori c.extend.support
    cover.collarUnion_subset cover.covered_by_collar_and_compact
    (c.extend.proper p.openDomain) (by simpa using hR0.liftsTransport)
    (fun i => cover i ▸ c.fits.propagates.collar_subset_regularLocus i)
    isCompact_empty (empty_subset _) (id : Unit → Unit)
  obtain ⟨Kf,_,hKf⟩ := hD.exists_disjoint_meridianSupports
  let x := torusCenter (D ())
  let K := Kf ()
  have mk : MeridianSupport V c.extend.support x K := hKf ()
  have hx : x ∈ (c.extend ()).collar.interiorSupport := (cover ()).symm ▸ (hdx ()).1
  have hKj : Disjoint K (z j).support := by
    refine disjoint_left.mpr ?_
    intro y hyK hyj
    have hyR : y ∈ c.extend.support := c.all.symm ▸
      Or.inr (mem_iUnion.mpr ⟨j,hyj⟩)
    have hyx : y = x := mem_singleton_iff.mp (mk.intersectionSubset ⟨hyK,hyR⟩)
    have hyt : y ∈ (c.extend j.1).tower.support :=
      (c.pack j.1).compatible.next j.2 hyj
    have hycol : y ∈ (c.extend j.1).collar.interiorSupport := by
      rw [hyx,show j.1 = () from Subsingleton.elim _ _]
      exact hx
    exact disjoint_left.mp ((c.extend j.1).collarEnd_disjoint) hycol hyt
  let Oth := ⋃ i : {i : G.Terminal // i ≠ j}, (z i.1).support
  let U := ((V\G.support) \ Oth) \ K
  have ho : IsOpen U := ((G.proper p.openDomain).sdiff
    (isCompact_iUnion (fun i : {i : G.Terminal // i ≠ j} =>
      (z i.1).compact_support)).isClosed).sdiff mk.compact.isClosed
  have hOldU : (z j).interiorSupport ⊆ U := by
    intro y hy
    refine ⟨⟨c.avoidsBase j hy,?_⟩,?_⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact (c.avoidsBase j hy).2
        (c.meet i.2.symm ⟨(z j).nostrict hy,hi⟩)
    · exact fun h => disjoint_left.mp hKj h ((z j).nostrict hy)
  obtain ⟨hf,hfU⟩ := emptyStage_framedDisk_P1C s hse
  have hfi : s.surface.attachingBoundary.chart '' zeroSlice (ball (0 : ℂ) 1) ⊆ U := by
    apply hfU.trans
    rw [← Tower.singleStage_interiorSupport, ← hzj]
    exact hOldU
  obtain ⟨r,hr,hrU,hrpos⟩ := exists_positiveStage_inserted_P1C hf
    s.surface.attachingBoundary.nullFrameLoop ho hfi m
  let t := Tower.singleStage r
  have hti : t.interiorSupport ⊆ U :=
    (Tower.singleStage_interiorSupport r).symm ▸ hrU
  have htold : SameBoundaryGerm t.attachingBoundary.chart (z j).attachingBoundary.chart := by
    rw [hzj]
    exact hr
  let z' := Function.update z j t
  have hdj : z' j = t := Function.update_self ..
  have hdo (i : G.Terminal) (n : i ≠ j) : z' i = z i := Function.update_of_ne n ..
  have c' : G.CompatibleExtensions z' := by
    refine ⟨c.disjoint,?_,?_,?_,?_⟩
    · intro i
      by_cases hi : i = j
      · subst i; rw [hdj]; exact Tower.singleStage_ok _
      · rw [hdo i hi]; exact c.admissible _
    · intro i
      by_cases hi : i = j
      · subst i; rw [hdj]; exact htold.trans (c.compatible _)
      · rw [hdo i hi]; exact c.compatible _
    · intro i
      by_cases hi : i = j
      · subst i; rw [hdj]; exact hti.trans (sdiff_subset.trans sdiff_subset)
      · rw [hdo i hi]; exact c.avoidsBase _
    · intro i l n
      by_cases hi : i = j
      · subst i
        rw [hdj,hdo l n.symm]
        refine disjoint_left.mpr ?_
        intro y hy hl
        exact (hti hy).1.2 (mem_iUnion.mpr ⟨⟨l,n.symm⟩,(z l).nostrict hl⟩)
      by_cases hl : l = j
      · subst l
        rw [hdo i hi,hdj]
        refine disjoint_left.mpr ?_
        intro y hy hl
        exact (hti hl).1.2 (mem_iUnion.mpr ⟨⟨i,hi⟩,(z i).nostrict hy⟩)
      rw [hdo i hi,hdo l hl]
      exact c.pairwiseDisjoint n
  have hKnew : Disjoint K t.support := by
    rw [t.support_eq_union]
    refine disjoint_union_right.mpr ⟨disjoint_left.mpr (fun _ hK ht => (hti ht).2 hK),?_⟩
    rw [htold.framedCircle_image_eq]
    exact hKj.mono_right (z j).inlet_subset
  have agree : AgreeNear K c.extend.support c'.extend.support := by
    intro y hy
    filter_upwards [(z j).compact_support.isClosed.isOpen_compl.eventually_mem
        (fun q => disjoint_left.mp hKj hy q),
      t.compact_support.isClosed.isOpen_compl.eventually_mem
        (fun q => disjoint_left.mp hKnew hy q)] with w wo wn
    rw [c.all,c'.all]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      obtain ⟨l,hl⟩ := mem_iUnion.mp h
      by_cases e : l = j
      · subst l; exact (wn (hdj ▸ hl)).elim
      exact Or.inr (mem_iUnion.mpr ⟨l,hdo l e ▸ hl⟩)
    · rintro (h|h)
      · exact Or.inl h
      obtain ⟨l,hl⟩ := mem_iUnion.mp h
      by_cases e : l = j
      · subst l; exact (wo hl).elim
      exact Or.inr (mem_iUnion.mpr ⟨l,(hdo l e).symm ▸ hl⟩)
  have mk' : MeridianSupport V c'.extend.support x K := mk.transfer agree
  have lifts : LiftsMeridians (V\c'.extend.support) V := by
    apply c'.fits.propagates.pulls p.openDomain (c'.extend.proper p.openDomain)
      c'.extend.support_subset_ambient
    intro i
    cases i
    exact ⟨x,mk'.trivialMeridian p.openDomain mk'.inessentialNeighborhood.subset_ambient,hx⟩
  have hext : c'.extend.ExteriorCondition ∅ := ⟨c'.fits,by simpa using p.openDomain,
    disjoint_empty _,fun _ hy _ => ⟨_,p.openDomain,hy.trans c'.extend.support_subset_ambient,
      Subset.rfl,p.inessential⟩,by simpa using lifts⟩
  have levz' : ∀ i, (z' i).HasLevels [m] := by
    intro i
    by_cases e : i = j
    · subst i; rw [hdj]; exact Tower.singleStage_hasLevels _
    · rw [hdo i e]; exact levz _
  have hn : Nonempty t.Terminal := nonempty_terminal_of_positive_singleLevel_P1C
    (fun _ => by simp) hrpos
  refine ⟨c'.extend,u,hext,fun i => c'.grade i (lev i) levz',?_⟩
  exact nonempty_family_terminal_extend_P1C c' j (hdj.symm ▸ hn)

/-- Concrete selected input with a genuine terminal branch that passes all
three levels. This strengthens the earlier root/torus non-vacuity witness
by ruling out empty terminal index. -/
theorem p1c_preparedRootTorusGeometry_positiveBranch_nonvacuous :
    ∃ G : TowerFamily Unit p1cCornerRegion,
      G.HasCollars p1cCornerCollarFamily ∧
      Nonempty G.Terminal ∧
      ∃ P : P1CPreparedRootTorusGeometry G,
      ∃ D : Fin 2 → twoTorus → complexTwoSpace,
        TorusFillings p1cCornerRegion (G.cappedSupport P.d) D ∧
        (∀ j, torusCenter (D j) ∈ (G ()).collar.interiorSupport) ∧
        torusCenter (D 0) ≠ torusCenter (D 1) := by
  let a := p1cCornerCollarFamily
  have p : AmbientTowerDomain a := p1cCornerCollar_ambientTowerDomain
  let G : TowerFamily Unit p1cCornerRegion := fun i => (a i).terminalTower
  have m i : (G i).tower.HasLevels [] := by simp [G, Collar.terminalTower]
  have b : G.PairwiseDisjoint := fun i j n => (n (Subsingleton.elim i j)).elim
  have g : G.ExteriorCondition ∅ :=
    ⟨b, by simpa using p.openDomain, disjoint_empty _,
      fun _ y _ => ⟨_, p.openDomain, y.trans G.support_subset_ambient, Subset.rfl,
        p.inessential⟩, by
        simpa using b.loose p.openDomain (G.proper p.openDomain) G.support_subset_ambient m⟩
  have hn : Nonempty G.Terminal := ⟨⟨(),()⟩⟩
  obtain ⟨R₁,u₁,g₁,m₁,n₁⟩ :=
    exists_positive_nextTower_P1C p (fun _ => rfl) g [] m hn .uncapped
  obtain ⟨R₂,u₂,g₂,m₂,n₂⟩ :=
    exists_positive_nextTower_P1C p u₁ g₁ [.uncapped] (by simpa using m₁) n₁ .uncapped
  obtain ⟨R₃,u₃,g₃,m₃,n₃⟩ :=
    exists_positive_nextTower_P1C p u₂ g₂ [.uncapped,.uncapped]
      (by simpa using m₂) n₂ .partiallyCapped
  obtain ⟨P⟩ := exists_preparedRootTorusGeometry_of_exterior_P1C p u₃ g₃
    (by simpa using m₃)
  obtain ⟨D,hD,hc⟩ := P.rootTori (fun _ : Fin 2 => ())
  refine ⟨R₃,u₃,n₃,P,D,hD,hc, ?_⟩
  have hcim (j : Fin 2) : torusCenter (D j) ∈ torusImage (D j) :=
    mem_image_of_mem _ zero_mem_square
  intro eq
  exact disjoint_left.mp (hD.disjoint (show (0 : Fin 2) ≠ 1 by decide))
    (hcim 0) (eq.symm ▸ hcim 1)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_positive_nextTower_P1C

#print axioms Poincare4DModern.Core.p1c_preparedRootTorusGeometry_positiveBranch_nonvacuous
