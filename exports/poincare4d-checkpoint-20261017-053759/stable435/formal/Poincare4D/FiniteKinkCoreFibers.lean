import Poincare4D.FiniteKinkCore
import Mathlib.Data.Set.Card

/-! Exact fibers of the actual finite-kink disk: precisely n unordered pairs
of distinct interior source points, with no additional quotient-seam collisions.
The zero-kink specialization is included without a separate input hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkCore
open Set Metric Topology Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open FiniteKinkPorts (Label)
variable {n:ℕ}

def sourceCenter (a : Label n) : SourceDisk n := ⟨FiniteKinkPorts.center a,by
  exact mem_closedBall_zero_iff.mpr (by
    have h:=FiniteKinkPorts.norm_center_le a
    dsimp [FiniteKinkPorts.outerRadius]
    linarith)⟩

theorem sourceCenter_mem_hole (a : Label n) : sourceCenter a∈holePiece a := by
  change dist (FiniteKinkPorts.center a) (FiniteKinkPorts.center a)≤portRadius
  norm_num [portRadius]

theorem injective_sourceCenter : Injective (sourceCenter (n:=n)) := by
  intro a b h
  by_contra hab
  have hd := FiniteKinkPorts.center_separation a b hab
  have hc : FiniteKinkPorts.center a=FiniteKinkPorts.center b := congrArg Subtype.val h
  rw [hc,dist_self] at hd
  norm_num at hd

theorem sourceCenter_interior (a : Label n) : ‖(sourceCenter a:Plane)‖<FiniteKinkPorts.outerRadius n := by
  have h:=FiniteKinkPorts.norm_center_le a
  change ‖FiniteKinkPorts.center a‖<FiniteKinkPorts.outerRadius n
  dsimp [FiniteKinkPorts.outerRadius]
  linarith

theorem holeCoordinate_eq_zero_iff (a : Label n) (x : holePiece a) :
    (holeCoordinate a x:Plane)=0 ↔ x.1=sourceCenter a := by
  change (x.1:Plane)-FiniteKinkPorts.center a=0 ↔ _
  rw [sub_eq_zero]
  change (x.1:Plane)=(sourceCenter a:Plane) ↔ x.1=sourceCenter a
  exact Subtype.ext_iff.symm

theorem injective_outsideCore (sign : Fin n→Bool) : Injective (outsideCore sign) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun p : FiniteKinkPorts.Outside n=>(p.1:Plane))
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h)

theorem injective_holeCore (sign : Fin n→Bool) (a : Label n) : Injective (holeCore sign a) := by
  intro x y h
  have hz := GlobalPlumbingCore.injective_localAxis (sign a.1) a.2
    ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective h)
  have hv := congrArg (fun z : SmallDisk=>(z:Plane)) hz
  change (x.1:Plane)-FiniteKinkPorts.center a=(y.1:Plane)-FiniteKinkPorts.center a at hv
  apply Subtype.ext
  apply Subtype.ext
  simpa using congrArg (fun z : Plane=>z+FiniteKinkPorts.center a) hv

theorem outsideCore_eq_holeCore_imp (sign : Fin n→Bool) (b : Label n)
    (x : outerPiece n) (y : holePiece b) (h : outsideCore sign x=holeCore sign b y) :
    x.1=y.1 := by
  obtain ⟨a,ha,hx⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
    (⟨b.1,GlobalPlumbingCore.localAxis (sign b.1) b.2 (holeCoordinate b y)⟩ : FiniteKinkPlumbing.LocalPatches sign)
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
  have he : FiniteKinkPorts.center (j,c)+(q.1:Plane)=(x.1:Plane) :=
    congrArg (fun p : FiniteKinkPorts.Outside n=>(p.1:Plane)) hx
  apply Subtype.ext
  rw [←he,hb,←hz]
  change FiniteKinkPorts.center (j,d)+((y.1:Plane)-FiniteKinkPorts.center (j,d))=(y.1:Plane)
  abel

theorem core_centers_eq (sign : Fin n→Bool) (k : Fin n) :
    coreDisk sign (sourceCenter (k,false))=coreDisk sign (sourceCenter (k,true)) := by
  rw [core_on_holePiece sign (k,false) ⟨_,sourceCenter_mem_hole (k,false)⟩,
    core_on_holePiece sign (k,true) ⟨_,sourceCenter_mem_hole (k,true)⟩]
  apply congrArg (FiniteKinkPlumbing.localInclusion sign k)
  apply (GlobalPlumbingCore.localAxis_cross_iff (sign k) _ _).mpr
  exact ⟨by simp [holeCoordinate,sourceCenter],by simp [holeCoordinate,sourceCenter]⟩

theorem holeCore_fiber_imp (sign : Fin n→Bool) (a b : Label n)
    (x : holePiece a) (y : holePiece b) (h : holeCore sign a x=holeCore sign b y) :
    x.1=y.1 ∨ ∃k s,x.1=sourceCenter (k,s) ∧ y.1=sourceCenter (k,!s) := by
  have he : (⟨a.1,GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a x)⟩ : FiniteKinkPlumbing.LocalPatches sign)=
      ⟨b.1,GlobalPlumbingCore.localAxis (sign b.1) b.2 (holeCoordinate b y)⟩ :=
    (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective h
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

/-- Precisely the n prescribed unordered double fibers occur. -/
theorem core_eq_iff (sign : Fin n→Bool) (x y : SourceDisk n) :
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

theorem injective_away_centers (sign : Fin n→Bool) :
    InjOn (coreDisk sign) (range sourceCenter)ᶜ := by
  intro x hx y _ h
  rcases (core_eq_iff sign x y).mp h with hxy|⟨k,s,hx',_⟩
  · exact hxy
  · exact (hx ⟨(k,s),hx'.symm⟩).elim

def doublePoint (sign : Fin n→Bool) (k : Fin n) : FiniteKinkPlumbing.Space sign :=
  coreDisk sign (sourceCenter (k,false))

theorem injective_doublePoint (sign : Fin n→Bool) : Injective (doublePoint sign) := by
  intro k j h
  rcases (core_eq_iff sign (sourceCenter (k,false)) (sourceCenter (j,false))).mp h with he|⟨l,s,hk,hj⟩
  · exact congrArg Prod.fst (injective_sourceCenter he)
  · exact (congrArg Prod.fst (injective_sourceCenter hk)).trans
      (congrArg Prod.fst (injective_sourceCenter hj)).symm

/-- Each of the n distinct double values has exactly its prescribed
pair as the entire preimage, rather than merely containing that pair. -/
theorem core_eq_doublePoint_iff (sign : Fin n→Bool) (k : Fin n) (x : SourceDisk n) :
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



theorem sourceCenter_pair_ne (k:Fin n):sourceCenter (k,false)≠sourceCenter (k,true):=by
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd (injective_sourceCenter h))

theorem sourceCenter_range_ncard:(range (sourceCenter (n:=n))).ncard=2*n:=by
  rw [Set.ncard_range_of_injective injective_sourceCenter]
  simp [FiniteKinkPorts.Label,Nat.mul_comm]

theorem preimage_doublePoint (sign:Fin n→Bool) (k:Fin n):
    coreDisk sign ⁻¹' {doublePoint sign k}={sourceCenter (k,false),sourceCenter (k,true)}:=by
  ext x
  change coreDisk sign x=doublePoint sign k ↔ x=sourceCenter (k,false) ∨ x=sourceCenter (k,true)
  exact core_eq_doublePoint_iff sign k x

theorem doublePoint_range_ncard (sign:Fin n→Bool):(range (doublePoint sign)).ncard=n:=by
  rw [Set.ncard_range_of_injective (injective_doublePoint sign)]
  simp

theorem injective_coreDisk_zero (sign:Fin 0→Bool):Injective (coreDisk sign):=by
  intro x y h
  rcases (core_eq_iff sign x y).mp h with he|⟨k,s,hx,hy⟩
  · exact he
  · exact Fin.elim0 k
end Poincare4D.FiniteKinkCore
