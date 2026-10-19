import Poincare4D.CollapsedIntervalQuotient
import DifferentialGeometry.Topology.ClosedCover
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy

/-! Simultaneous endpoint-fixed contraction on every actual circle segment,
with the entire intervening bridge and both outer tails retained. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FinitePinchedNullity
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology FiniteKinkCoreGraph FiniteKinkFundamentalGroup
variable {n:ℕ} {Y:Type*} [TopologicalSpace Y]

def loopParameter (k:Fin n) (s:AxisInterval n):I:=
  ⟨max 0 (min 1 (((s:ℝ)-loopLeft k.val)/2)),
    le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_loopParameter (k:Fin n):Continuous (loopParameter k):=by
  apply Continuous.subtype_mk
  fun_prop

theorem loopParameter_of_mem (k:Fin n) (s:AxisInterval n) (hs:(s:ℝ)∈loopSegment k):
    (loopParameter k s:ℝ)=((s:ℝ)-loopLeft k.val)/2:=by
  change max 0 (min 1 (((s:ℝ)-loopLeft k.val)/2))=_
  rw [min_eq_right (by dsimp [loopSegment,loopLeft,loopRight] at hs;dsimp [loopLeft];linarith [hs.2]),
    max_eq_right (by linarith [hs.1])]

theorem parameterPoint_mem_segment (k:Fin n) (t:I):
    (parameterPoint n k t:ℝ)∈loopSegment k:=by
  change 4*(k:ℝ)-1≤4*(k:ℝ)-1+2*(t:ℝ) ∧ 4*(k:ℝ)-1+2*(t:ℝ)≤4*(k:ℝ)+1
  constructor <;> linarith [t.2.1,t.2.2]

theorem loopParameter_parameterPoint (k:Fin n) (t:I):loopParameter k (parameterPoint n k t)=t:=by
  apply Subtype.ext
  rw [loopParameter_of_mem k _ (parameterPoint_mem_segment k t)]
  change (4*(k:ℝ)-1+2*(t:ℝ)-(4*(k:ℝ)-1))/2=(t:ℝ)
  ring

theorem parameterPoint_loopParameter (k:Fin n) (s:AxisInterval n) (hs:(s:ℝ)∈loopSegment k):
    parameterPoint n k (loopParameter k s)=s:=by
  apply Subtype.ext
  change 4*(k:ℝ)-1+2*(loopParameter k s:ℝ)=(s:ℝ)
  rw [loopParameter_of_mem k s hs]
  dsimp [loopLeft]
  ring

def bridgePiece (n:ℕ):Set (AxisInterval n):=
  {s|∀k:Fin n,(s:ℝ)≤loopLeft k.val ∨ loopRight k.val≤s}

theorem isClosed_bridgePiece (n:ℕ):IsClosed (bridgePiece n):=by
  have he:bridgePiece n=⋂k:Fin n,{s:AxisInterval n|(s:ℝ)≤loopLeft k.val ∨ loopRight k.val≤s}:=by
    ext s
    simp only [bridgePiece,mem_ofPred_eq,mem_iInter]
  rw [he]
  apply isClosed_iInter
  intro k
  exact (isClosed_le continuous_subtype_val continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val)

theorem disjoint_loopSegments (n:ℕ):Pairwise (fun k j:Fin n=>Disjoint (loopSegment k) (loopSegment j)):=by
  intro k j hkj
  rw [disjoint_left]
  intro s hs ht
  have hv:k.val≠j.val:=fun h=>hkj (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h|h
  · have hg:(k:ℝ)+1≤(j:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    dsimp [loopSegment,loopLeft,loopRight] at hs ht
    linarith [hs.2,ht.1]
  · have hg:(j:ℝ)+1≤(k:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    dsimp [loopSegment,loopLeft,loopRight] at hs ht
    linarith [hs.1,ht.2]

def motionPiece (n:ℕ):Option (Fin n)→Set (I×AxisInterval n)
  | none => {p|p.2∈bridgePiece n}
  | some k => {p|(p.2:ℝ)∈loopSegment k}

theorem isClosed_motionPiece (n:ℕ) (i:Option (Fin n)):IsClosed (motionPiece n i):=by
  cases i with
  | none => exact (isClosed_bridgePiece n).preimage continuous_snd
  | some k => exact isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)

theorem source_cases (s:AxisInterval n):s∈bridgePiece n ∨ ∃k:Fin n,(s:ℝ)∈loopSegment k:=by
  classical
  by_cases hb:s∈bridgePiece n
  · exact Or.inl hb
  · right
    obtain ⟨k,hk⟩:=not_forall.mp hb
    have hk':=not_or.mp hk
    exact ⟨k,(lt_of_not_ge hk'.1).le,(lt_of_not_ge hk'.2).le⟩

theorem motionPiece_cover (n:ℕ):⋃i,motionPiece n i=univ:=by
  apply eq_univ_of_forall
  rintro ⟨t,s⟩
  rcases source_cases s with hs|⟨k,hs⟩
  · exact mem_iUnion.mpr ⟨none,hs⟩
  · exact mem_iUnion.mpr ⟨some k,hs⟩

def loopContraction (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (k:Fin n):
    ((circlePath n k).map f.continuous).Homotopy
      (Path.refl (f (quotientMap n (centerParameter (k,true))))) :=by
  apply Classical.choice
  apply (pathToCircle_nullhomotopic_iff _).mp
  rw [pathToCircle_natural]
  exact hnull k

theorem contraction_eq_bridge (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (k:Fin n)
    (t:I) (s:AxisInterval n) (hb:s∈bridgePiece n) (hs:(s:ℝ)∈loopSegment k):
    loopContraction f hnull k (t,loopParameter k s)=f (quotientMap n s):=by
  rcases hb k with hl|hr
  · have he:s=parameterPoint n k 0:=by
      apply Subtype.ext
      change (s:ℝ)=4*(k:ℝ)-1+2*(0:ℝ)
      dsimp [loopSegment,loopLeft] at hs hl
      linarith [hs.1]
    subst s
    rw [loopParameter_parameterPoint,parameterPoint_zero]
    exact Path.Homotopy.source _ _
  · have he:s=parameterPoint n k 1:=by
      apply Subtype.ext
      change (s:ℝ)=4*(k:ℝ)-1+2*(1:ℝ)
      dsimp [loopSegment,loopRight] at hs hr
      linarith [hs.2]
    subst s
    rw [loopParameter_parameterPoint,parameterPoint_one]
    rw [Path.Homotopy.target]
    exact congrArg f (Quotient.sound (Or.inr ⟨k,true,rfl,rfl⟩))

def pieceMotion (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):∀i,C(motionPiece n i,Y)
  | none => ⟨fun p=>f (quotientMap n p.1.2),f.continuous.comp
    ((quotientMap n).continuous.comp (continuous_snd.comp continuous_subtype_val))⟩
  | some k => ⟨fun p=>loopContraction f hnull k (p.1.1,loopParameter k p.1.2),
    (loopContraction f hnull k).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_loopParameter k).comp (continuous_snd.comp continuous_subtype_val)))⟩

theorem pieceMotion_compatible (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic)
    (i j:Option (Fin n)) (p:I×AxisInterval n)
    (hi:p∈motionPiece n i) (hj:p∈motionPiece n j):
    pieceMotion f hnull i ⟨p,hi⟩=pieceMotion f hnull j ⟨p,hj⟩:=by
  cases i with
  | none => 
    cases j with
    | none => rfl
    | some k => exact (contraction_eq_bridge f hnull k p.1 p.2 hi hj).symm
  | some k => 
    cases j with
    | none => exact contraction_eq_bridge f hnull k p.1 p.2 hj hi
    |some j=>
      by_cases h:k=j
      · subst j;rfl
      · exact (disjoint_left.mp (disjoint_loopSegments n h) hi hj).elim

def rawMotion (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):C(I×AxisInterval n,Y):=
  ContinuousMap.liftClosedCover (motionPiece n) (pieceMotion f hnull) (pieceMotion_compatible f hnull)
    (motionPiece_cover n) (isClosed_motionPiece n) (locallyFinite_of_finite _)

theorem rawMotion_loop (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (k:Fin n)
    (t:I) (s:AxisInterval n) (hs:(s:ℝ)∈loopSegment k):
    rawMotion f hnull (t,s)=loopContraction f hnull k (t,loopParameter k s):=
  ContinuousMap.liftClosedCover_coe (i:=some k) ⟨(t,s),hs⟩

theorem rawMotion_bridge (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic)
    (t:I) (s:AxisInterval n) (hs:s∈bridgePiece n):rawMotion f hnull (t,s)=f (quotientMap n s):=
  ContinuousMap.liftClosedCover_coe (i:=none) ⟨(t,s),hs⟩

theorem rawMotion_centers (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (t:I) (k:Fin n) (b:Bool):
    rawMotion f hnull (t,centerParameter (k,b))=f (quotientMap n (centerParameter (k,true))):=by
  rw [rawMotion_loop f hnull k t _ (center_mem_loopSegment k b)]
  cases b
  · have hp:loopParameter k (centerParameter (k,false))=1:=by
      simpa only [parameterPoint_one] using loopParameter_parameterPoint k 1
    rw [hp]
    exact Path.Homotopy.target _ _
  · have hp:loopParameter k (centerParameter (k,true))=0:=by
      simpa only [parameterPoint_zero] using loopParameter_parameterPoint k 0
    rw [hp]
    exact Path.Homotopy.source _ _

theorem rawMotion_preserves_fibers (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (t:I) (s u:AxisInterval n)
    (he:quotientMap n s=quotientMap n u):rawMotion f hnull (t,s)=rawMotion f hnull (t,u):=by
  rcases Quotient.exact he with rfl|⟨k,b,rfl,rfl⟩
  · rfl
  · rw [rawMotion_centers,rawMotion_centers]

theorem rawMotion_zero (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (s:AxisInterval n):
    rawMotion f hnull (0,s)=f (quotientMap n s):=by
  rcases source_cases s with hs|⟨k,hs⟩
  · exact rawMotion_bridge f hnull 0 s hs
  · rw [rawMotion_loop f hnull k 0 s hs,(loopContraction f hnull k).apply_zero]
    change f (quotientMap n (parameterPoint n k (loopParameter k s)))=_
    rw [parameterPoint_loopParameter k s hs]

theorem rawMotion_one_on_loop (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (k:Fin n)
    (s:AxisInterval n) (hs:(s:ℝ)∈loopSegment k):
    rawMotion f hnull (1,s)=f (quotientMap n (centerParameter (k,true))):=by
  rw [rawMotion_loop f hnull k 1 s hs,(loopContraction f hnull k).apply_one]
  rfl
end Poincare4D.FinitePinchedNullity
