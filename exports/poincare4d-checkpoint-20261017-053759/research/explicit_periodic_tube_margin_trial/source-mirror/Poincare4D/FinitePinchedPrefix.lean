import Poincare4D.FinitePinchedCover
import Mathlib.Topology.CompactOpen

/-! Explicit clamp maps and homotopies identify the prefix side of the actual
(n+1)-pair quotient with the actual n-pair quotient, including all changed tails. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open FiniteKinkCoreGraph

section Descent
variable {A B Z:Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
variable (q:C(A,B)) (hq:IsQuotientMap q) (H:C(I×A,Z))
  (hH:∀t a b,q a=q b→ H (t,a)= H (t,b))

def descendMotion (p:I×B) : Z := H (p.1,surjInv hq.surjective p.2)

include hH in
 theorem descendMotion_apply (t:I) (a:A) :
    descendMotion q hq H (t,q a)= H (t,a) :=
  hH t _ a (surjInv_eq hq.surjective (q a))

include hH in
 theorem continuous_descendMotion : Continuous (descendMotion q hq H) := by
  apply hq.continuous_lift_prod_right
  have he:(fun p:I×A=>descendMotion q hq H (p.1,q p.2))=H :=
    funext fun p=>descendMotion_apply q hq H hH p.1 p.2
  rw [he]
  exact H.continuous
end Descent

def prefixClamp (n:ℕ) (s:ℝ) : ℝ := max (-FiniteKinkPorts.outerRadius n) (min (cut n) s)

theorem prefix_bounds (n:ℕ) : -FiniteKinkPorts.outerRadius n≤cut n ∧ cut n≤FiniteKinkPorts.outerRadius n := by
  dsimp [cut,FiniteKinkPorts.outerRadius]
  constructor <;> linarith [show (0:ℝ)≤n by positivity]

theorem continuous_prefixClamp (n:ℕ) : Continuous (prefixClamp n) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem prefixClamp_bounds (n:ℕ) (s:ℝ) :
    prefixClamp n s∈Icc (-FiniteKinkPorts.outerRadius n) (cut n) :=
  ⟨le_max_left _ _,max_le (prefix_bounds n).1 (min_le_left _ _)⟩

theorem prefixClamp_of_mem (n:ℕ) {s:ℝ}
    (hs:s∈Icc (-FiniteKinkPorts.outerRadius n) (cut n)) : prefixClamp n s=s := by
  rw [prefixClamp,min_eq_right hs.2,max_eq_right hs.1]

theorem prefixClamp_idem (n:ℕ) (s:ℝ) : prefixClamp n (prefixClamp n s)=prefixClamp n s :=
  prefixClamp_of_mem n (prefixClamp_bounds n s)

theorem prefixClamp_center (n:ℕ) (k:Fin n) (b:Bool) :
    prefixClamp n (centerParameter (k,b):ℝ)=(centerParameter (k,b):ℝ) := by
  apply prefixClamp_of_mem
  constructor
  · exact (centerParameter (k,b)).2.1
  · rw [centerParameter_value]
    have h:(k:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show k.val+1≤n from k.2)
    cases b <;> dsimp [FiniteKinkPorts.centerReal,cut] <;> linarith

def prefixPoint (n:ℕ) (s:ℝ) : AxisInterval n :=
  ⟨prefixClamp n s,(prefixClamp_bounds n s).1,((prefixClamp_bounds n s).2.trans (prefix_bounds n).2)⟩

def prefixForwardPoint (n:ℕ) (s:ℝ) : AxisInterval (n+1) :=
  ⟨prefixClamp n s,by
    have h:=prefixClamp_bounds n s
    have h':=prefix_bounds n
    change -(4*(((n+1:ℕ):ℝ)+1))≤prefixClamp n s ∧ prefixClamp n s≤4*(((n+1:ℕ):ℝ)+1)
    dsimp [FiniteKinkPorts.outerRadius,cut] at h h'
    push_cast
    constructor <;> linarith [h.1,h.2]⟩

theorem prefixForwardPoint_mem (n:ℕ) (s:ℝ) : quotientMap (n+1) (prefixForwardPoint n s)∈leftOpen n := by
  apply (quotientMap_mem_left n _).mpr
  change prefixClamp n s<cut n+1/4
  linarith [(prefixClamp_bounds n s).2]

theorem prefixPoint_center (n:ℕ) (k:Fin n) (b:Bool) :
    prefixPoint n (centerParameter (k,b):ℝ)=centerParameter (k,b) := by
  apply Subtype.ext
  exact prefixClamp_center n k b

theorem prefixForwardPoint_center (n:ℕ) (k:Fin n) (b:Bool) :
    prefixForwardPoint n (centerParameter (k,b):ℝ)=centerParameter (k.castSucc,b) := by
  apply Subtype.ext
  exact prefixClamp_center n k b

def prefixForward (n:ℕ) : C(PinchedInterval n,leftOpen n) :=
  ⟨Quotient.lift
    (fun s:AxisInterval n=>⟨quotientMap (n+1) (prefixForwardPoint n s),prefixForwardPoint_mem n s⟩)
    (by
      intro s t h
      apply Subtype.ext
      rcases h with rfl|⟨k,b,rfl,rfl⟩
      · rfl
      · change quotientMap (n+1) (prefixForwardPoint n (centerParameter (k,b):ℝ))=quotientMap (n+1) (prefixForwardPoint n (centerParameter (k,!b):ℝ))
        rw [prefixForwardPoint_center,prefixForwardPoint_center]
        exact Quotient.sound (Or.inr ⟨k.castSucc,b,rfl,rfl⟩)),
   (((quotientMap (n+1)).continuous.comp
     (((continuous_prefixClamp n).comp continuous_subtype_val).subtype_mk _)).subtype_mk _).quotient_lift _⟩

abbrev LeftRaw (n:ℕ) := (quotientMap (n+1)) ⁻¹' leftOpen n

def leftQuotient (n:ℕ) : C(LeftRaw n,leftOpen n) :=
  ⟨(leftOpen n).restrictPreimage (quotientMap (n+1)),(quotientMap (n+1)).continuous.restrictPreimage⟩

theorem isQuotientMap_leftQuotient (n:ℕ) : IsQuotientMap (leftQuotient n) :=
  isQuotientMap_quotient_mk'.restrictPreimage_isOpen (isOpen_leftOpen n)

theorem center_mem_left_iff (n:ℕ) (k:Fin (n+1)) (b:Bool) :
    quotientMap (n+1) (centerParameter (k,b))∈leftOpen n ↔ k.val<n := by
  rw [quotientMap_mem_left,centerParameter_value]
  constructor
  · intro h
    have hk:k.val≤n := Nat.le_of_lt_succ k.2
    by_contra hn
    have he:k=Fin.last n := Fin.ext (by change k.val=n;omega)
    subst k
    cases b <;> dsimp [FiniteKinkPorts.centerReal,cut] at h <;> linarith
  · intro h
    have h':(k:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show k.val+1≤n by omega)
    cases b <;> dsimp [FiniteKinkPorts.centerReal,cut] <;> linarith

def prefixRetractionRaw (n:ℕ) : C(LeftRaw n,PinchedInterval n) :=
  ⟨fun s=>quotientMap n (prefixPoint n (s.1:ℝ)),
    (quotientMap n).continuous.comp
      (((continuous_prefixClamp n).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)⟩

theorem prefixRetractionRaw_fibers (n:ℕ) :
    FactorsThrough (prefixRetractionRaw n) (leftQuotient n) := by
  intro s t h
  have he:Quotient.mk (intervalSetoid (n+1)) s.1=Quotient.mk (intervalSetoid (n+1)) t.1 := congrArg Subtype.val h
  rcases Quotient.exact he with he|⟨k,b,hs,ht⟩
  · have hst:s=t := Subtype.ext he
    subst t
    rfl
  · have hk:k.val<n := (center_mem_left_iff n k b).mp (hs ▸ s.2)
    let j:Fin n:=⟨k.val,hk⟩
    change quotientMap n (prefixPoint n (s.1:ℝ))=quotientMap n (prefixPoint n (t.1:ℝ))
    rw [hs,ht]
    change quotientMap n (prefixPoint n (centerParameter (j,b):ℝ))=
      quotientMap n (prefixPoint n (centerParameter (j,!b):ℝ))
    rw [prefixPoint_center,prefixPoint_center]
    exact Quotient.sound (Or.inr ⟨j,b,rfl,rfl⟩)

def prefixRetraction (n:ℕ) : C(leftOpen n,PinchedInterval n) :=
  (isQuotientMap_leftQuotient n).lift (prefixRetractionRaw n) (prefixRetractionRaw_fibers n)

theorem prefixRetraction_quotient (n:ℕ) (s:LeftRaw n) :
    prefixRetraction n (leftQuotient n s)=quotientMap n (prefixPoint n (s.1:ℝ)) :=
  DFunLike.congr_fun ((isQuotientMap_leftQuotient n).lift_comp
    (prefixRetractionRaw n) (prefixRetractionRaw_fibers n)) s

/-- Straight interpolation to the common prefix clamp in either source interval. -/
def prefixMotionPoint (n m:ℕ) (s:AxisInterval m)
    (h:prefixClamp n s∈AxisInterval m) (t:I) : AxisInterval m :=
  ⟨(1-(t:ℝ))*(s:ℝ)+(t:ℝ)*prefixClamp n s,by
    constructor <;> nlinarith [s.2.1,s.2.2,h.1,h.2,t.2.1,t.2.2]⟩

def prefixOldMotion (n:ℕ) : C(I×AxisInterval n,PinchedInterval n) :=
  ⟨fun p=>quotientMap n (prefixMotionPoint n n p.2 (prefixPoint n p.2).2 p.1),by
    apply (quotientMap n).continuous.comp
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_prefixClamp n).comp (continuous_subtype_val.comp continuous_snd)))⟩

theorem prefixOldMotion_fibers (n:ℕ) (t:I) (s u:AxisInterval n)
    (h:quotientMap n s=quotientMap n u) : prefixOldMotion n (t,s)=prefixOldMotion n (t,u) := by
  rcases Quotient.exact h with rfl|⟨k,b,rfl,rfl⟩
  · rfl
  · have he (b:Bool) : prefixMotionPoint n n (centerParameter (k,b))
        (prefixPoint n (centerParameter (k,b))).2 t=centerParameter (k,b) := by
      apply Subtype.ext
      change (1-(t:ℝ))*(centerParameter (k,b):ℝ)+(t:ℝ)*prefixClamp n (centerParameter (k,b):ℝ)=_
      rw [prefixClamp_center];ring
    change quotientMap n (prefixMotionPoint _ _ _ _ _)=quotientMap n (prefixMotionPoint _ _ _ _ _)
    rw [he,he]
    exact Quotient.sound (Or.inr ⟨k,b,rfl,rfl⟩)

def prefixOldHomotopy (n:ℕ) :
    (ContinuousMap.id (PinchedInterval n)).Homotopy ((prefixRetraction n).comp (prefixForward n)) where
  toFun:=descendMotion (quotientMap n) (isQuotientMap_quotientMap n) (prefixOldMotion n)
  continuous_toFun:=continuous_descendMotion _ _ _ (prefixOldMotion_fibers n)
  map_zero_left:=by
    intro q
    induction q using Quotient.inductionOn with
    | _ s=>
      change descendMotion (quotientMap n) (isQuotientMap_quotientMap n) (prefixOldMotion n)
        (_,quotientMap n s)=_
      rw [descendMotion_apply _ _ _ (prefixOldMotion_fibers n)]
      change quotientMap n (prefixMotionPoint _ _ _ _ _)=quotientMap n s
      congr 1;apply Subtype.ext;change (1-(0:ℝ))*_+(0:ℝ)*_=_;ring
  map_one_left:=by
    intro q
    induction q using Quotient.inductionOn with
    | _ s=>
      change descendMotion (quotientMap n) (isQuotientMap_quotientMap n) (prefixOldMotion n)
        (_,quotientMap n s)=_
      rw [descendMotion_apply _ _ _ (prefixOldMotion_fibers n)]
      change prefixOldMotion n (1,s)=prefixRetraction n
        (leftQuotient n ⟨prefixForwardPoint n s,prefixForwardPoint_mem n s⟩)
      rw [prefixRetraction_quotient]
      change quotientMap n (prefixMotionPoint _ _ _ _ _)=quotientMap n (prefixPoint n _)
      congr 1;apply Subtype.ext
      change (1-(1:ℝ))*(s:ℝ)+(1:ℝ)*prefixClamp n s=prefixClamp n (prefixClamp n s)
      rw [prefixClamp_idem];ring

def prefixNewMotionRaw (n:ℕ) : C(I×LeftRaw n,leftOpen n) :=
  ⟨fun p=>⟨quotientMap (n+1) (prefixMotionPoint n (n+1) p.2.1
      (prefixForwardPoint n p.2.1).2 p.1),by
      apply (quotientMap_mem_left n _).mpr
      have hs:=(quotientMap_mem_left n p.2.1).mp p.2.2
      change (1-(p.1:ℝ))*(p.2.1:ℝ)+(p.1:ℝ)*prefixClamp n p.2.1<cut n+1/4
      have hp:prefixClamp n (p.2.1:ℝ)<cut n+1/4 := by linarith [(prefixClamp_bounds n (p.2.1:ℝ)).2]
      simpa [AffineMap.lineMap_apply_module,smul_eq_mul] using
        (convex_Iio (𝕜:=ℝ) (cut n+1/4)).lineMap_mem hs hp p.1.2⟩,by
    apply Continuous.subtype_mk
    apply (quotientMap (n+1)).continuous.comp
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_prefixClamp n).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))⟩

theorem prefixNewMotion_fibers (n:ℕ) (t:I) (s u:LeftRaw n)
    (h:leftQuotient n s=leftQuotient n u) : prefixNewMotionRaw n (t,s)=prefixNewMotionRaw n (t,u) := by
  apply Subtype.ext
  have he:Quotient.mk (intervalSetoid (n+1)) s.1=Quotient.mk (intervalSetoid (n+1)) u.1 := congrArg Subtype.val h
  rcases Quotient.exact he with he|⟨k,b,hs,hu⟩
  · have hsu:s=u := Subtype.ext he
    subst u
    rfl
  · have hk:k.val<n := (center_mem_left_iff n k b).mp (hs ▸ s.2)
    let j:Fin n:=⟨k.val,hk⟩
    have he (b:Bool) (h:prefixClamp n (centerParameter (k,b):ℝ)∈AxisInterval (n+1)) :
        prefixMotionPoint n (n+1) (centerParameter (k,b)) h t=centerParameter (k,b) := by
      apply Subtype.ext
      change (1-(t:ℝ))*(centerParameter (j,b):ℝ)+(t:ℝ)*prefixClamp n (centerParameter (j,b):ℝ)=_
      rw [prefixClamp_center]
      simp only [centerParameter_value,FiniteKinkPorts.centerReal]
      dsimp [j]
      ring
    change quotientMap (n+1) (prefixMotionPoint _ _ _ _ _)=quotientMap (n+1) (prefixMotionPoint _ _ _ _ _)
    simp only [hs,hu,he]
    exact Quotient.sound (Or.inr ⟨k,b,rfl,rfl⟩)

def prefixNewHomotopy (n:ℕ) :
    (ContinuousMap.id (leftOpen n)).Homotopy ((prefixForward n).comp (prefixRetraction n)) where
  toFun:=descendMotion (leftQuotient n) (isQuotientMap_leftQuotient n) (prefixNewMotionRaw n)
  continuous_toFun:=continuous_descendMotion _ _ _ (prefixNewMotion_fibers n)
  map_zero_left:=by
    intro q
    obtain ⟨s,rfl⟩:=(isQuotientMap_leftQuotient n).surjective q
    rw [descendMotion_apply _ _ _ (prefixNewMotion_fibers n)]
    apply Subtype.ext
    change quotientMap (n+1) (prefixMotionPoint _ _ _ _ _)=quotientMap (n+1) s.1
    congr 1;apply Subtype.ext;change (1-(0:ℝ))*_+(0:ℝ)*_=_;ring
  map_one_left:=by
    intro q
    obtain ⟨s,rfl⟩:=(isQuotientMap_leftQuotient n).surjective q
    rw [descendMotion_apply _ _ _ (prefixNewMotion_fibers n)]
    change prefixNewMotionRaw n (1,s)=prefixForward n (prefixRetraction n (leftQuotient n s))
    rw [prefixRetraction_quotient]
    apply Subtype.ext
    change quotientMap (n+1) (prefixMotionPoint _ _ _ _ _)=quotientMap (n+1) (prefixForwardPoint n _)
    congr 1;apply Subtype.ext
    change (1-(1:ℝ))*(s.1:ℝ)+(1:ℝ)*prefixClamp n s.1=prefixClamp n (prefixClamp n s.1)
    rw [prefixClamp_idem];ring

def prefixEquiv (n:ℕ) : PinchedInterval n≃ₕleftOpen n where
  toFun:=prefixForward n
  invFun:=prefixRetraction n
  left_inv:=⟨(prefixOldHomotopy n).symm⟩
  right_inv:=⟨(prefixNewHomotopy n).symm⟩
end Poincare4D.FiniteKinkFundamentalGroup
