import Poincare4DModern.Core.OAI_P1C_SecondLayerProof4D

/-! Last-level crossing resolution without requiring the new regions
to be inessential in the ambient open set. Such inessentiality and
retained collar supports are needed by the *next* extension in OAI's
general induction, not by the final level. We use the genuine local
meridian-killing theorem and the same embedded-surface assembly. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open OAI.DifferentialTopology.Handles.TowerFamily.CrossingResolution

/-- Direct local support version for the final level: at each actual
crossing choose one transverse axis to retain and a compact set
which kills its shifted local meridian. The open regions of these
supports (and the short axis segments) must be disjoint. They need
not themselves be inessential in V. No support is required at a
root collar, and the condition is imposed only on actual crossings
of the selected generic family. -/
theorem exists_separated_lastLevel_of_crossingSupports_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d) (o : IsOpen V)
    (C : ∀ b : G.Crossing d, G.CrossingChart d b.val)
    (s : G.Crossing d → ℝ)
    (adm : ∀ b, (C b).AdmissibleShift (s b))
    (K O : G.Crossing d → Set complexTwoSpace)
    (compact : ∀ b, IsCompact (K b))
    (contact : ∀ b, K b ∩ G.cappedSupport d ⊆
      {(C b).chart (transversePoint (s b))})
    (kill : ∀ b, KillsLocalMeridian (G.cappedSupport d)
      (K b) ((C b).chart (transversePoint (s b))))
    (seg : ∀ b, (C b).segment (s b) ⊆ O b)
    (subK : ∀ b, K b ⊆ O b)
    (openO : ∀ b, IsOpen (O b))
    (subO : ∀ b, O b ⊆ V)
    (pwO : Pairwise (Disjoint on O)) :
    ∃ z : G.Terminal → Tower,
      G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped]) := by
  have instFiniteCrossing_OAI_P1C_LastCrossingSupports4D :
      Finite (G.Crossing d) := m.fin.to_subtype
  let inc (j : G.Terminal) : Set (G.Crossing d) := {b | (C b).firstParam.1 = j}
  let center (b : G.Crossing d) := (C b).firstParam.2
  have inj (j : G.Terminal) : InjOn center (inc j) := by
    intro b hb a ha h
    have eq : (C b).firstParam = (C a).firstParam :=
      Prod.ext ((show (C b).firstParam.1 = j from hb).trans
        (show (C a).firstParam.1 = j from ha).symm) h
    exact Subtype.ext ((C b).surjectiveDifferential.symm.trans
      (eq.symm ▸ (C a).surjectiveDifferential))
  have cuts (b : G.Crossing d) :=
    kills_local_meridian .partiallyCapped (W := G.cappedSupport d)
      (C b).diffeoOn (C b).isOpen ((C b).thickening m)
      (fun _ => (C b).outside_diskUnion) (adm b).pos (openO b)
      (fun z hz => ⟨(adm b).staysIn _ hz, seg b (mem_image_of_mem _ hz)⟩)
      (compact b) (subK b) (fun h =>
        (adm b).ne ((mem_singleton_iff.mp
          (contact b ⟨(C b).imageCenter ▸ h, (C b).mem_diskUnion⟩)).symm))
      (kill b)
  have domain (b : G.Crossing d) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ z : ℂ, ‖z‖ < r → (z, 0) ∈ (C b).domain := by
    obtain ⟨a, p, t⟩ := Metric.mem_nhds_iff.mp
      ((immersionAt_column _).smoothAt.continuousAt
        ((C b).isOpen.mem_nhds (C b).containsOrigin))
    filter_upwards [(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with _ h
    exact fun _ hz => t (mem_ball_zero_iff.mpr (hz.trans h))
  have sites (j : G.Terminal) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e : 0 < r,
        ∃ T : HandleSites, T.sites = (fun b => (⟨center b, r, e⟩ : ScaledDisk)) '' inc j := by
    have w : MapsTo center (inc j) (ball 0 1) := by
      intro b hb
      exact mem_ball_zero_iff.mpr (m.edges _ (C b).first_mem
        (by rw [(C b).surjectiveDifferential]; exact b.property.2))
    exact ((exists_handleSites_with_small_radii (toFinite _) (inj j) w).filter_mono
      nhdsWithin_le_nhds).mono fun r a e => a _ (fun _ _ => ⟨rfl, le_rfl⟩)
  obtain ⟨r, ⟨⟨hc, hd⟩, ht⟩, hr⟩ :=
    ((((eventually_all.mpr cuts).and (eventually_all.mpr domain)).and
      (eventually_all.mpr sites)).and self_mem_nhdsWithin).exists
  choose T hT using fun j => ht j hr
  let aperture (b : G.Crossing d) : ScaledDisk := ⟨center b, r, hr⟩
  have hsites (j : G.Terminal) : (T j).sites = aperture '' inc j := hT j
  have att (b : G.Crossing d) : aperture b ∈ (T (C b).firstParam.1).sites :=
    (hsites _).symm ▸ mem_image_of_mem _ rfl
  have deleted (b : G.Crossing d) (u : ℂ) (hu : ‖u‖ < r) :
      (C b).firstParam.2 + u ∉ (T (C b).firstParam.1).puncturedDisk := by
    set v := r⁻¹ • u
    have w : ‖v‖ < 1 := by
      unfold v
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
      exact hu
    have eq : (aperture b).parametrize v = (C b).firstParam.2 + u :=
      congr_arg ((C b).firstParam.2 + ·) (smul_inv_smul₀ hr.ne' u)
    rw [← eq]
    intro n
    exact w.not_ge (((T _).mem_puncturedPlane_iff_of_disk (att b)
      (w.le.trans one_le_two)).mp n.2)
  have absent (b : G.Crossing d) :
      (C b).firstParam.2 ∉ (T (C b).firstParam.1).puncturedDisk := by
    simpa using deleted b 0 (by simpa using hr)
  have outside (b : G.Crossing d) (u : ℂ) (hu : u ≠ 0) (hru : ‖u‖ < r) :
      (C b).chart (u, 0) ∉ resolvedSupport d T := by
    have a := (C b).incidence _ (hd b _ hru)
    rintro (h | h)
    · exact a.1.2 h
    obtain ⟨j, ⟨x, y⟩, ⟨w, rfl⟩, e⟩ := mem_iUnion.mp h
    rcases a.2.2 (j,x) ⟨trivial,w.1⟩ e with ⟨_, h⟩ | ⟨n, _⟩
    · cases h
      exact deleted b _ hru w
    exact hu n
  have injDisk {p q : G.Terminal × ℂ}
      (hp : p.2 ∈ (T p.1).puncturedDisk) (hq : q.2 ∈ (T q.1).puncturedDisk)
      (hi : ‖p.2‖ < 1) (eq : evaluateDiskFamily d p = evaluateDiskFamily d q) :
      p = q := by
    by_contra n
    have a : p ∈ diskParameters (univ : Set G.Terminal) := ⟨trivial, hp.1⟩
    have b : q ∈ diskParameters (univ : Set G.Terminal) := ⟨trivial, hq.1⟩
    have h := (m.iff a).mpr hi
    let z : G.Crossing d := ⟨_, ⟨_, a, _, b, n, rfl, eq.symm⟩, h⟩
    apply absent z
    rcases (m.genericDisks.doublePoints a b n h eq).2 _
      (C z).first_mem (C z).surjectiveDifferential with t | t
    · rw [t]; exact hp
    rw [t]; exact hq
  have emb (j : G.Terminal) : DiffeoOn (d j) (zeroSlice (T j).puncturedDisk) := by
    constructor
    · rintro ⟨x,y⟩ ⟨w,rfl⟩
      exact m.genericDisks.localDiffeoAt (j,x) ⟨trivial,w.1⟩
    rintro ⟨x,u⟩ ⟨a,rfl⟩ ⟨y,v⟩ ⟨b,rfl⟩ e
    rcases (mem_closedUnitDisk_iff.mp a.1).eq_or_lt with w | w
    · rcases (mem_closedUnitDisk_iff.mp b.1).eq_or_lt with t | t
      · have c := boundary_subset_attachingCircle (mem_unitCircleSet.mpr w)
        have l := boundary_subset_attachingCircle (mem_unitCircleSet.mpr t)
        exact (G.terminalBoundary j).diffeoOn.injOn c l
          (Eq.trans ((m.boundaryMatches j).eqOn_attachingCircle c).symm
            (Eq.trans e ((m.boundaryMatches j).eqOn_attachingCircle l)))
      exact Prod.ext (congr_arg Prod.snd
        (injDisk (p := (j,y)) (q := (j,x)) b a t e.symm)).symm rfl
    exact Prod.ext (Prod.mk.inj (injDisk (p := (j,x)) (q := (j,y)) a b w e)).2 rfl
  have pairBase : Pairwise (Disjoint on baseInteriors d T) := by
    intro j k n
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨x,_⟩,⟨w,rfl⟩,rfl⟩ ⟨⟨y,_⟩,⟨z,rfl⟩,h⟩
    exact n (Prod.mk.inj (injDisk (p := (j,x)) (q := (k,y))
      w.1 z.1 (norm_lt_one w) h.symm)).1
  choose q bdy sup using fun b =>
    hc b _ resolvedSupport_sub
      (small_proper (proper m o) (openO b) (subO b)) (outside b)
  let region (j : G.Terminal) :=
    baseInteriors d T j ∪ ⋃ b ∈ inc j, O b \ resolvedSupport d T
  have regSub (j : G.Terminal) : region j ⊆ V \ G.support :=
    union_subset (remainder_subset_complement m j)
      (iUnion₂_subset fun _ _ => sdiff_subset_sdiff (subO _) subset_union_left)
  have regDis : Pairwise (Disjoint on region) := by
    intro j k n
    have dis (b : G.Crossing d) (l : G.Terminal) :
        Disjoint (O b \ resolvedSupport d T) (baseInteriors d T l) :=
      disjoint_left.mpr fun _ h v => h.2 (remainder_subset _ v)
    change Disjoint (region j) (region k)
    change Disjoint (baseInteriors d T j ∪ ⋃ b ∈ inc j, O b \ resolvedSupport d T)
      (baseInteriors d T k ∪ ⋃ b ∈ inc k, O b \ resolvedSupport d T)
    rw [disjoint_union_left, disjoint_union_right]
    refine ⟨⟨pairBase n, disjoint_iUnion₂_right.mpr fun _ _ => (dis _ _).symm⟩,
      disjoint_iUnion₂_left.mpr fun a ha => disjoint_union_right.mpr
        ⟨dis _ _,disjoint_iUnion₂_right.mpr fun b hb => ?_⟩⟩
    cases eq_or_ne a b with
    | inl e =>
      subst b
      exact (n ((show (C a).firstParam.1 = j from ha).symm.trans hb)).elim
    | inr e => exact (pwO e).mono sdiff_subset sdiff_subset
  have each (j : G.Terminal) : ∃ t : TowerStage .partiallyCapped,
      SameBoundaryGerm t.surface.attachingBoundary.chart (G.terminalBoundary j).chart ∧
      t.interiorSupport ⊆ region j := by
    classical
    have apinj : InjOn aperture (inc j) := fun a ha b hb e =>
      inj j ha hb (congrArg ScaledDisk.center e)
    obtain ⟨Q, hQ⟩ : ∃ Q : ScaledDisk → TowerStage .partiallyCapped,
        ∀ b ∈ inc j, Q (aperture b) = q b := by
      let Q (p : ScaledDisk) := if h : p ∈ aperture '' inc j then
        q (Classical.choose h) else Classical.arbitrary _
      refine ⟨Q, fun b hb => ?_⟩
      have h := mem_image_of_mem aperture hb
      obtain ⟨u,e⟩ := Classical.choose_spec h
      unfold Q
      rw [dite_eq_left h, apinj u hb e]
    have imgs {p : ScaledDisk} (hp : p ∈ (T j).sites) : p ∈ aperture '' inc j :=
      hsites j ▸ hp
    have fa : TowerStage.FramedAttachments (T j) Q (d j) := by
      refine ⟨emb j, (m.boundaryMatches j).left_nullFrameLoop, ?_, ?_, ?_⟩
      · intro _ t
        obtain ⟨b,hb,rfl⟩ := imgs t
        rw [hQ _ hb, ← (show (C b).firstParam.1 = j from hb)]
        exact (bdy b).symm
      · intro _ t
        obtain ⟨b,hb,rfl⟩ := imgs t
        rw [hQ _ hb]
        exact disjoint_right.mpr fun _ k u => (sup _ k).2
          (puncturedImage_subset _ u)
      intro u t v k n
      obtain ⟨b,hb,rfl⟩ := imgs t
      obtain ⟨a,ha,rfl⟩ := imgs k
      change Disjoint (Q _).interiorSupport (Q _).interiorSupport
      rw [hQ _ hb, hQ _ ha]
      exact (pwO (mt (congrArg _) n)).mono ((sup _).trans sdiff_subset)
        ((sup _).trans sdiff_subset)
    obtain ⟨w, x, t, _⟩ := fa.exists_assembled_stage
    refine ⟨w, x.trans (m.boundaryMatches j), ?_⟩
    rw [t]
    refine union_subset subset_union_left (iUnion₂_subset fun z hz => ?_)
    obtain ⟨b,hb,rfl⟩ := imgs hz
    rw [hQ _ hb]
    exact fun _ hv => Or.inr (mem_iUnion₂.mpr ⟨_,hb,sup b hv⟩)
  choose t w h using each
  let z j := Tower.singleStage (t j)
  have zSub j : (z j).interiorSupport ⊆ region j :=
    (Tower.singleStage_interiorSupport (t j)).symm ▸ h j
  exact ⟨z, ⟨m.disjoint, fun _ => Tower.singleStage_ok _, w,
    fun j => (zSub j).trans (regSub j),
    fun _ _ n => (regDis n).mono (zSub _) (zSub _)⟩,
    fun _ => Tower.singleStage_hasLevels _⟩

/-- The local support only needs to carry a filling of the actual
transverse-square perimeter. Unlike MeridianSupport, this does not
require an ambient inessential neighborhood of the entire support. -/
theorem killsLocalMeridian_of_squareFill_P1C
    {V W K : Set complexTwoSpace} {x : complexTwoSpace}
    {f : coordinatePlane → complexTwoSpace}
    (sq : TransverseSquare W x f)
    (regular : RegularSheetPoint W x)
    (o : IsOpen V) (extOpen : IsOpen (V \ W)) (sub : K ⊆ V)
    (maps : MapsTo f centeredSquare K)
    (loop : TrivialForAllTransports (K \ W)
      (f ∘ rectangleLoop halfInterval halfInterval)) :
    KillsLocalMeridian W K x := by
  apply KillsLocalMeridian.of_inter _ sub o
  intro T hT hK hTV
  have q : TransverseSquare.KillsMeridianAt (K \ W) f := sq.finiteDisjointSupports_trivialTransport maps loop
  exact (sq.trivialMeridian
    (hT.mem_nhds (hK (sq.center_eq ▸ maps zero_mem_square)))
    (maps.mono_right hK) regular
    (fun h => q (h.restrict (sdiff_subset_sdiff_left hK)))).exists_inessential_neighborhood
    hT (small_proper extOpen hT hTV)

/-- Compact disjoint meridian supports at the selected crossing shifts
suffice: the short crossing segments and the supports can be enclosed
in disjoint actual open regions inside V. No inessentiality of these
regions is used. -/
theorem exists_separated_lastLevel_of_compactCrossingFills_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d) (o : IsOpen V)
    (C : ∀ b : G.Crossing d, G.CrossingChart d b.val)
    (s : G.Crossing d → ℝ)
    (adm : ∀ b, (C b).AdmissibleShift (s b))
    (K : G.Crossing d → Set complexTwoSpace)
    (hcompact : ∀ b, IsCompact (K b))
    (hKV : ∀ b, K b ⊆ V)
    (hcontact : ∀ b, K b ∩ G.cappedSupport d ⊆
      {(C b).chart (transversePoint (s b))})
    (hkill : ∀ b, KillsLocalMeridian (G.cappedSupport d)
      (K b) ((C b).chart (transversePoint (s b))))
    (hKpw : Pairwise (Disjoint on K))
    (hSegPw : Pairwise (Disjoint on fun b => (C b).segment (s b))) :
    ∃ z : G.Terminal → Tower, G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped]) := by
  have instFiniteCrossing_OAI_P1C_CompactCrossingFills4D :
      Finite (G.Crossing d) := m.fin.to_subtype
  let L (b : G.Crossing d) := (C b).segment (s b)
  let F (b : G.Crossing d) := L b ∪ K b
  have hL (b : G.Crossing d) : L b ⊆ G.cappedSupport d := (adm b).segment_subset
  have hcross : Pairwise (fun b c => Disjoint (K b) (L c)) := by
    intro b c n
    refine disjoint_left.mpr ?_
    intro y hyK hyL
    have eq : y = (C b).chart (transversePoint (s b)) :=
      mem_singleton_iff.mp (hcontact b ⟨hyK,hL c hyL⟩)
    exact disjoint_left.mp (hSegPw n) ((C b).endpoint_mem_segment (s b))
      (eq ▸ hyL)
  have compF (b : G.Crossing d) : IsCompact (F b) :=
    (adm b).compact_segment.union (hcompact b)
  have subF (b : G.Crossing d) : F b ⊆ V :=
    union_subset ((hL b).trans m.support_subset_ambient) (hKV b)
  have pwF : Pairwise (Disjoint on F) := by
    intro b c n
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hSegPw n, (hcross n.symm).symm⟩,
       disjoint_union_right.mpr ⟨hcross n, hKpw n⟩⟩
  obtain ⟨U,hU,hUpw⟩ := exists_disjoint_neighborhoods compF pwF
  let O (b : G.Crossing d) := U b ∩ V
  exact exists_separated_lastLevel_of_crossingSupports_P1C m o C s adm K O
    hcompact hcontact hkill
    (fun b => subset_inter (subset_union_left.trans (hU b).2)
      (subset_union_left.trans (subF b)))
    (fun b => subset_inter (subset_union_right.trans (hU b).2)
      (subset_union_right.trans (subF b)))
    (fun b => (hU b).1.inter o)
    (fun _ => inter_subset_right)
    (fun _ _ n => (hUpw n).mono inter_subset_left inter_subset_left)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_separated_lastLevel_of_crossingSupports_P1C

#print axioms Poincare4DModern.Core.killsLocalMeridian_of_squareFill_P1C
#print axioms Poincare4DModern.Core.exists_separated_lastLevel_of_compactCrossingFills_P1C
