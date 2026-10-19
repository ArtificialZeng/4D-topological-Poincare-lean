import Poincare4D.TwoKinkCore

/-! Exact fibers of the actual two-kink disk: precisely two unordered pairs
of distinct interior source points, with no extra quotient-seam collisions. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkCore
open Set Metric Topology Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open TwoKinkPorts (Label)

def sourceCenter (a : Label) : SourceDisk := ⟨TwoKinkPorts.center a,by
  exact mem_closedBall_zero_iff.mpr ((TwoKinkPorts.norm_center_le a).trans (by norm_num))⟩

theorem sourceCenter_mem_hole (a : Label) : sourceCenter a∈holePiece a := by
  change dist (TwoKinkPorts.center a) (TwoKinkPorts.center a)≤portRadius
  norm_num [portRadius]

theorem injective_sourceCenter : Injective sourceCenter := by
  intro a b h
  by_contra hab
  have hd := TwoKinkPorts.center_separation a b hab
  have hc : TwoKinkPorts.center a=TwoKinkPorts.center b := congrArg Subtype.val h
  rw [hc,dist_self] at hd
  norm_num at hd

theorem sourceCenter_interior (a : Label) : ‖(sourceCenter a:Plane)‖<3 :=
  (TwoKinkPorts.norm_center_le a).trans_lt (by norm_num)

theorem holeCoordinate_eq_zero_iff (a : Label) (x : holePiece a) :
    (holeCoordinate a x:Plane)=0 ↔ x.1=sourceCenter a := by
  change (x.1:Plane)-TwoKinkPorts.center a=0 ↔ _
  rw [sub_eq_zero]
  change (x.1:Plane)=(sourceCenter a:Plane) ↔ x.1=sourceCenter a
  exact Subtype.ext_iff.symm

theorem injective_outsideCore (sign : Bool→Bool) : Injective (outsideCore sign) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun p : TwoKinkPorts.Outside=>(p.1:Plane))
    ((TwoKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h)

theorem injective_holeCore (sign : Bool→Bool) (a : Label) : Injective (holeCore sign a) := by
  intro x y h
  have hz := GlobalPlumbingCore.injective_localAxis (sign a.1) a.2
    ((TwoKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective h)
  have hv := congrArg (fun z : SmallDisk=>(z:Plane)) hz
  change (x.1:Plane)-TwoKinkPorts.center a=(y.1:Plane)-TwoKinkPorts.center a at hv
  apply Subtype.ext
  apply Subtype.ext
  simpa using congrArg (fun z : Plane=>z+TwoKinkPorts.center a) hv

theorem outsideCore_eq_holeCore_imp (sign : Bool→Bool) (b : Label)
    (x : outerPiece) (y : holePiece b) (h : outsideCore sign x=holeCore sign b y) :
    x.1=y.1 := by
  obtain ⟨a,ha,hx⟩ := (adjunction_cell_eq_lower_iff (TwoKinkPlumbing.localPorts sign)
    TwoKinkPorts.outsidePort TwoKinkPorts.injective_outsidePort
    (⟨b.1,GlobalPlumbingCore.localAxis (sign b.1) b.2 (holeCoordinate b y)⟩ : TwoKinkPlumbing.LocalPatches sign)
    (⟨(x.1:Plane),x.2⟩,GlobalPlumbingCore.normalZero)).mp h.symm
  rcases b with ⟨j,d⟩
  rcases a with ⟨⟨k,c⟩,q⟩
  have hkj : k=j := congrArg Sigma.fst ha
  subst k
  have haxis : GlobalPlumbingCore.localAxis (sign j) d (holeCoordinate (j,d) y)=
      GlobalSelfPlumbing.localPorts (sign j) (c,q) := (eq_of_heq (Sigma.mk.inj ha).2).symm
  obtain ⟨hb,hz⟩ := GlobalPlumbingCore.localAxis_eq_port (sign j) d (holeCoordinate (j,d) y) (c,q) haxis
  change c=d at hb
  change (holeCoordinate (j,d) y:Plane)=(q.1:Plane) at hz
  have he : TwoKinkPorts.center (j,c)+(q.1:Plane)=(x.1:Plane) :=
    congrArg (fun p : TwoKinkPorts.Outside=>(p.1:Plane)) hx
  apply Subtype.ext
  rw [←he,hb,←hz]
  change TwoKinkPorts.center (j,d)+((y.1:Plane)-TwoKinkPorts.center (j,d))=(y.1:Plane)
  abel

theorem core_centers_eq (sign : Bool→Bool) (k : Bool) :
    coreDisk sign (sourceCenter (k,false))=coreDisk sign (sourceCenter (k,true)) := by
  rw [core_on_holePiece sign (k,false) ⟨_,sourceCenter_mem_hole (k,false)⟩,
    core_on_holePiece sign (k,true) ⟨_,sourceCenter_mem_hole (k,true)⟩]
  apply congrArg (TwoKinkPlumbing.localInclusion sign k)
  apply (GlobalPlumbingCore.localAxis_cross_iff (sign k) _ _).mpr
  exact ⟨by simp [holeCoordinate,sourceCenter],by simp [holeCoordinate,sourceCenter]⟩

theorem holeCore_fiber_imp (sign : Bool→Bool) (a b : Label)
    (x : holePiece a) (y : holePiece b) (h : holeCore sign a x=holeCore sign b y) :
    x.1=y.1 ∨ ∃k s,x.1=sourceCenter (k,s) ∧ y.1=sourceCenter (k,!s) := by
  have he : (⟨a.1,GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a x)⟩ : TwoKinkPlumbing.LocalPatches sign)=
      ⟨b.1,GlobalPlumbingCore.localAxis (sign b.1) b.2 (holeCoordinate b y)⟩ :=
    (TwoKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective h
  rcases a with ⟨k,s⟩
  rcases b with ⟨j,t⟩
  have hkj : k=j := congrArg Sigma.fst he
  subst j
  have haxis := eq_of_heq (Sigma.mk.inj he).2
  cases s <;> cases t
  · exact Or.inl (congrArg Subtype.val (injective_holeCore sign (k,false) h))
  · obtain ⟨hx,hy⟩ := (GlobalPlumbingCore.localAxis_cross_iff (sign k) _ _).mp haxis
    exact Or.inr ⟨k,false,(holeCoordinate_eq_zero_iff (k,false) x).mp hx,
      (holeCoordinate_eq_zero_iff (k,true) y).mp hy⟩
  · obtain ⟨hy,hx⟩ := (GlobalPlumbingCore.localAxis_cross_iff (sign k) _ _).mp haxis.symm
    exact Or.inr ⟨k,true,(holeCoordinate_eq_zero_iff (k,true) x).mp hx,
      (holeCoordinate_eq_zero_iff (k,false) y).mp hy⟩
  · exact Or.inl (congrArg Subtype.val (injective_holeCore sign (k,true) h))

/-- Precisely the two prescribed unordered double fibers occur. -/
theorem core_eq_iff (sign : Bool→Bool) (x y : SourceDisk) :
    coreDisk sign x=coreDisk sign y ↔
      x=y ∨ ∃k s,x=sourceCenter (k,s) ∧ y=sourceCenter (k,!s) := by
  constructor
  · intro h
    rcases source_cases x with hx|⟨a,hx⟩ <;> rcases source_cases y with hy|⟨b,hy⟩
    · rw [core_on_outerPiece sign ⟨x,hx⟩,core_on_outerPiece sign ⟨y,hy⟩] at h
      exact Or.inl (congrArg Subtype.val (injective_outsideCore sign h))
    · rw [core_on_outerPiece sign ⟨x,hx⟩,core_on_holePiece sign b ⟨y,hy⟩] at h
      exact Or.inl (outsideCore_eq_holeCore_imp sign b ⟨x,hx⟩ ⟨y,hy⟩ h)
    · rw [core_on_holePiece sign a ⟨x,hx⟩,core_on_outerPiece sign ⟨y,hy⟩] at h
      exact Or.inl (outsideCore_eq_holeCore_imp sign a ⟨y,hy⟩ ⟨x,hx⟩ h.symm).symm
    · rw [core_on_holePiece sign a ⟨x,hx⟩,core_on_holePiece sign b ⟨y,hy⟩] at h
      exact holeCore_fiber_imp sign a b ⟨x,hx⟩ ⟨y,hy⟩ h
  · rintro (rfl|⟨k,s,rfl,rfl⟩)
    · rfl
    · cases s
      · exact core_centers_eq sign k
      · exact (core_centers_eq sign k).symm

theorem injective_away_centers (sign : Bool→Bool) :
    InjOn (coreDisk sign) (range sourceCenter)ᶜ := by
  intro x hx y _ h
  rcases (core_eq_iff sign x y).mp h with hxy|⟨k,s,hx',_⟩
  · exact hxy
  · exact (hx ⟨(k,s),hx'.symm⟩).elim

def doublePoint (sign : Bool→Bool) (k : Bool) : TwoKinkPlumbing.Space sign :=
  coreDisk sign (sourceCenter (k,false))

theorem injective_doublePoint (sign : Bool→Bool) : Injective (doublePoint sign) := by
  intro k j h
  rcases (core_eq_iff sign (sourceCenter (k,false)) (sourceCenter (j,false))).mp h with he|⟨l,s,hk,hj⟩
  · exact congrArg Prod.fst (injective_sourceCenter he)
  · exact (congrArg Prod.fst (injective_sourceCenter hk)).trans
      (congrArg Prod.fst (injective_sourceCenter hj)).symm

/-- Each of the two distinct double values has exactly its prescribed
pair as the entire preimage, rather than merely containing that pair. -/
theorem core_eq_doublePoint_iff (sign : Bool→Bool) (k : Bool) (x : SourceDisk) :
    coreDisk sign x=doublePoint sign k ↔
      x=sourceCenter (k,false) ∨ x=sourceCenter (k,true) := by
  constructor
  · intro h
    rcases (core_eq_iff sign x (sourceCenter (k,false))).mp h with hx|⟨j,s,hx,hy⟩
    · exact Or.inl hx
    · have he := injective_sourceCenter hy
      have hkj : k=j := congrArg Prod.fst he
      have hs : false= !s := congrArg Prod.snd he
      subst j
      cases s
      · cases hs
      · exact Or.inr hx
  · rintro (rfl|rfl)
    · rfl
    · exact (core_centers_eq sign k).symm

end Poincare4D.TwoKinkCore
