import ClaspSpanningDisk

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Poincare4D.ClaspSpanning
open Set Metric Topology IndependentSignedClasp

theorem intersection_coordinates (negative : Bool) (p : UnitDisk) (q : Circle)
    (he : (spanningDisk negative p).val=(parallel negative q).val) :
    ((q:ℂ).re=1 ∧ (q:ℂ).im=0 ∧ (p:ℂ).re= -197/600 ∧ (p:ℂ).im=0) ∨
    ((q:ℂ).re= -1 ∧ (q:ℂ).im=0 ∧ (p:ℂ).re=197/600 ∧ (p:ℂ).im=0) ∨
    ((q:ℂ).re=0 ∧ (q:ℂ).im=1 ∧ (p:ℂ).re=0 ∧ (p:ℂ).im=199/200) ∨
    ((q:ℂ).re=0 ∧ (q:ℂ).im= -1 ∧ (p:ℂ).re=0 ∧ (p:ℂ).im= -199/200) := by
  obtain ⟨hy,hh,hphase⟩ := (intersection_iff negative p q).mp he
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hphase
  have hpi : ((3/2:ℝ)*((p:ℂ).re-px q)-2*m)*Real.pi=0 := by nlinarith [hm]
  have hd : (p:ℂ).re-px q=(4/3:ℝ)*m := by
    have h := (mul_eq_zero.mp hpi).resolve_right Real.pi_pos.ne'
    linarith
  have hq := circle_equation q
  have hp := abs_le.mp (disk_coord_bounds p).1
  by_cases hy0 : (q:ℂ).im=0
  · have hx : (q:ℂ).re=1 ∨ (q:ℂ).re= -1 := sq_eq_one_iff.mp (by nlinarith)
    rcases hx with hx|hx
    · have hpx : px q=201/200 := by norm_num [px,rho,hx,hy0]
      have hpy : py q=0 := by simp [py,hy0]
      rw [hpx] at hd
      have hml : (-2:ℤ)<m := by exact_mod_cast (show (-2:ℝ)<m by linarith)
      have hmu : m<(0:ℤ) := by exact_mod_cast (show (m:ℝ)<0 by linarith)
      have hm0 : m= -1 := by omega
      rw [hm0] at hd
      norm_num at hd
      exact Or.inl ⟨hx,hy0,by linarith,hy.trans hpy⟩
    · have hpx : px q= -201/200 := by norm_num [px,rho,hx,hy0]
      have hpy : py q=0 := by simp [py,hy0]
      rw [hpx] at hd
      have hml : (0:ℤ)<m := by exact_mod_cast (show (0:ℝ)<m by linarith)
      have hmu : m<(2:ℤ) := by exact_mod_cast (show (m:ℝ)<2 by linarith)
      have hm0 : m=1 := by omega
      rw [hm0] at hd
      norm_num at hd
      exact Or.inr (Or.inl ⟨hx,hy0,by linarith,hy.trans hpy⟩)
  · have hcancel : ((p:ℂ).re-px q)*rho q=(q:ℂ).re/100 := by
      apply mul_right_cancel₀ hy0
      dsimp [py,extra] at hh
      nlinarith [hh]
    have hbound : |(p:ℂ).re-px q|≤1/50 := by
      have ha := congrArg abs hcancel
      rw [abs_mul,abs_of_pos (rho_pos q),abs_div,abs_of_pos (by norm_num : (0:ℝ)<100)] at ha
      have hb := re_bound q
      have hr := (rho_bounds q).1
      nlinarith [mul_nonneg (abs_nonneg ((p:ℂ).re-px q)) (sub_nonneg.mpr hr)]
    have hbd := abs_le.mp hbound
    have hml : (-1:ℤ)<m := by exact_mod_cast (show (-1:ℝ)<m by linarith)
    have hmu : m<(1:ℤ) := by exact_mod_cast (show (m:ℝ)<1 by linarith)
    have hm0 : m=0 := by omega
    rw [hm0] at hd
    norm_num at hd
    have hx : (q:ℂ).re=0 := by rw [hd] at hcancel; nlinarith
    have hs : (p:ℂ).re=0 := by simpa [px,hx] using sub_eq_zero.mp hd
    have hys : (q:ℂ).im=1 ∨ (q:ℂ).im= -1 := sq_eq_one_iff.mp (by nlinarith)
    rcases hys with hyq|hyq
    · exact Or.inr (Or.inr (Or.inl ⟨hx,hyq,hs,by norm_num [py,rho,hx,hyq] at hy ⊢; exact hy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx,hyq,hs,by norm_num [py,rho,hx,hyq] at hy ⊢; exact hy⟩))

def axisQ (k : Fin 4) : Circle :=
  ![1,-1,⟨Complex.I,by
      change Complex.I∈sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm]; norm_num⟩,
    ⟨-Complex.I,by
      change -Complex.I∈sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm]; norm_num⟩] k

def axisP (k : Fin 4) : UnitDisk :=
  ![⟨(-197/600:ℂ),by rw [mem_closedBall_zero_iff]; norm_num⟩,
    ⟨(197/600:ℂ),by rw [mem_closedBall_zero_iff]; norm_num⟩,
    ⟨(199/200:ℂ)*Complex.I,by rw [mem_closedBall_zero_iff,norm_mul]; norm_num⟩,
    ⟨(-199/200:ℂ)*Complex.I,by rw [mem_closedBall_zero_iff,norm_mul]; norm_num⟩] k

theorem axisP_interior (k : Fin 4) : (axisP k:ℂ)∈ball (0:ℂ) 1 := by
  fin_cases k <;> norm_num [axisP,mem_ball_zero_iff,norm_mul]

theorem axis_intersection (negative : Bool) (k : Fin 4) :
    (spanningDisk negative (axisP k)).val=(parallel negative (axisQ k)).val := by
  rw [intersection_iff]
  fin_cases k
  · refine ⟨by norm_num [axisP,axisQ,py,rho],by norm_num [axisP,axisQ,py,px,extra,rho],?_⟩
    apply Circle.exp_eq_exp.mpr
    refine ⟨-1,?_⟩
    norm_num [axisP,axisQ,px,rho]
    ring
  · refine ⟨by norm_num [axisP,axisQ,py,rho],by norm_num [axisP,axisQ,py,px,extra,rho],?_⟩
    apply Circle.exp_eq_exp.mpr
    refine ⟨1,?_⟩
    norm_num [axisP,axisQ,px,rho]
    ring
  · norm_num [axisP,axisQ,py,px,extra,rho]
  · norm_num [axisP,axisQ,py,px,extra,rho]

abbrev Intersections (negative : Bool) :=
  {a : UnitDisk × Circle // (spanningDisk negative a.1).val=(parallel negative a.2).val}

def intersectionPoint (negative : Bool) (k : Fin 4) : Intersections negative :=
  ⟨(axisP k,axisQ k),axis_intersection negative k⟩

theorem intersectionPoint_bijective (negative : Bool) : Function.Bijective (intersectionPoint negative) := by
  constructor
  · intro i j he
    have hr := congrArg (fun a : Intersections negative => (a.val.2:ℂ).re) he
    have hi := congrArg (fun a : Intersections negative => (a.val.2:ℂ).im) he
    fin_cases i <;> fin_cases j
    all_goals norm_num [intersectionPoint,axisQ] at hr
    all_goals norm_num [intersectionPoint,axisQ] at hi
    all_goals rfl
  · intro a
    obtain h|h|h|h := intersection_coordinates negative a.val.1 a.val.2 a.property
    · rcases h with ⟨hx,hy,hs,ht⟩
      refine ⟨0,Subtype.ext (Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Subtype.ext (Complex.ext ?_ ?_)))⟩
      · simpa [intersectionPoint,axisP] using hs.symm
      · simpa [intersectionPoint,axisP] using ht.symm
      · simpa [intersectionPoint,axisQ] using hx.symm
      · simpa [intersectionPoint,axisQ] using hy.symm
    · rcases h with ⟨hx,hy,hs,ht⟩
      refine ⟨1,Subtype.ext (Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Subtype.ext (Complex.ext ?_ ?_)))⟩
      · simpa [intersectionPoint,axisP] using hs.symm
      · simpa [intersectionPoint,axisP] using ht.symm
      · simpa [intersectionPoint,axisQ] using hx.symm
      · simpa [intersectionPoint,axisQ] using hy.symm
    · rcases h with ⟨hx,hy,hs,ht⟩
      refine ⟨2,Subtype.ext (Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Subtype.ext (Complex.ext ?_ ?_)))⟩
      · simpa [intersectionPoint,axisP] using hs.symm
      · simpa [intersectionPoint,axisP] using ht.symm
      · simpa [intersectionPoint,axisQ] using hx.symm
      · simpa [intersectionPoint,axisQ] using hy.symm
    · rcases h with ⟨hx,hy,hs,ht⟩
      refine ⟨3,Subtype.ext (Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Subtype.ext (Complex.ext ?_ ?_)))⟩
      · simpa [intersectionPoint,axisP] using hs.symm
      · simpa [intersectionPoint,axisP] using ht.symm
      · simpa [intersectionPoint,axisQ] using hx.symm
      · simpa [intersectionPoint,axisQ] using hy.symm

def intersectionEquiv (negative : Bool) : Fin 4 ≃ Intersections negative :=
  Equiv.ofBijective (intersectionPoint negative) (intersectionPoint_bijective negative)

instance intersectionsFintype (negative : Bool) : Fintype (Intersections negative) :=
  Fintype.ofEquiv (Fin 4) (intersectionEquiv negative)

theorem all_intersections_interior (negative : Bool) (a : Intersections negative) :
    (a.val.1:ℂ)∈ball (0:ℂ) 1 := by
  obtain ⟨k,rfl⟩ := (intersectionEquiv negative).surjective a
  exact axisP_interior k

/-- The spanning object really is a disk MAP, and cannot be silently used
as an embedded Seifert surface. -/
theorem spanningDisk_not_injective (negative : Bool) :
    ¬Function.Injective (spanningDisk negative) := by
  let p : UnitDisk := ⟨(2/3:ℂ),by rw [mem_closedBall_zero_iff]; norm_num⟩
  let p' : UnitDisk := ⟨(-2/3:ℂ),by rw [mem_closedBall_zero_iff]; norm_num⟩
  have hn : diskNormal negative p=diskNormal negative p' := by
    apply Complex.ext <;> norm_num [diskNormal,p,p']
  have hp : diskLongitude p=diskLongitude p' := by
    apply Circle.exp_eq_exp.mpr
    refine ⟨1,?_⟩
    norm_num [p,p']
    ring
  have he : spanningDisk negative p=spanningDisk negative p' := by
    apply Subtype.ext
    change diskValue negative p=diskValue negative p'
    simp only [diskValue,hn,hp]
  intro hinj
  have h := congrArg (fun p : UnitDisk => (p:ℂ).re) (hinj he)
  norm_num [p,p'] at h

end Poincare4D.ClaspSpanning
