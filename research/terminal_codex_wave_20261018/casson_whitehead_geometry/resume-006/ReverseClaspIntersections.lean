import ReverseClaspDisk

/-! Complete actual intersections of the reverse disk with the frozen core.
The four algebraic roots are defined by proved existence and uniqueness. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Poincare4D.ReverseClasp
open Set Metric Topology
open IndependentSignedClasp ClaspSpanning

def cubic (s : ℝ) : ℝ := s+s^3/200

theorem cubic_strictMono : StrictMono cubic := by
  intro a b hab
  have hp : 0≤a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b),sq_nonneg (a-b)]
  have hm := mul_nonneg (sub_nonneg.mpr hab.le) hp
  dsimp [cubic]
  nlinarith

theorem cubic_continuous : Continuous cubic := by unfold cubic; fun_prop

def level (k : Fin 4) : ℝ := ![1,-1,-1/3,1/3] k

theorem level_bounds (k : Fin 4) : -1≤level k ∧ level k≤1 := by
  fin_cases k <;> norm_num [level]

theorem root_exists (k : Fin 4) : ∃ s : ℝ, s∈Ioo (-1) 1 ∧ cubic s=level k := by
  have hlev : level k∈Icc (cubic (-1)) (cubic 1) := by
    have h := level_bounds k
    norm_num [cubic]
    constructor <;> linarith
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ)≤1)
    cubic_continuous.continuousOn hlev
  refine ⟨s,⟨?_,?_⟩,he⟩
  · apply cubic_strictMono.lt_iff_lt.mp
    rw [he]
    have h := (level_bounds k).1
    norm_num [cubic]
    linarith
  · apply cubic_strictMono.lt_iff_lt.mp
    rw [he]
    have h := (level_bounds k).2
    norm_num [cubic]
    linarith

def root (k : Fin 4) : ℝ := Classical.choose (root_exists k)

theorem root_interior (k : Fin 4) : -1<root k ∧ root k<1 :=
  (Classical.choose_spec (root_exists k)).1

theorem cubic_root (k : Fin 4) : cubic (root k)=level k :=
  (Classical.choose_spec (root_exists k)).2

theorem root_unique {s : ℝ} {k : Fin 4} (hs : cubic s=level k) : s=root k :=
  cubic_strictMono.injective (hs.trans (cubic_root k).symm)

theorem root_injective : Function.Injective root := by
  intro i j he
  have h := congrArg cubic he
  rw [cubic_root,cubic_root] at h
  fin_cases i <;> fin_cases j
  all_goals norm_num [level] at h
  all_goals rfl

def puncture (k : Fin 4) : UnitDisk :=
  ⟨(root k:ℂ),by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨(root_interior k).1.le,(root_interior k).2.le⟩⟩

def corePoint (k : Fin 4) : Circle := ![1,-1,1,-1] k

theorem puncture_interior (k : Fin 4) : (puncture k:ℂ)∈ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff]
  change ‖(root k:ℂ)‖<1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
  exact root_interior k

theorem puncture_injective : Function.Injective puncture := by
  intro i j he
  apply root_injective
  exact congrArg (fun p : UnitDisk => (p:ℂ).re) he

/-- Core intersection forces the real diameter. No transverse-intersection
or linking interpretation is used in this original-coordinate argument. -/
theorem intersection_on_diameter (negative : Bool) (p : UnitDisk) (q : Circle)
    (he : reverseDisk negative p=sphereCurve negative q) : (p:ℂ).im=0 := by
  obtain ⟨hy,hh,hphase⟩ := (core_intersection_iff negative p q).mp he
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hphase
  have hpi : ((3/2:ℝ)*((q:ℂ).re-xD (p:ℂ).re (p:ℂ).im)-2*m)*Real.pi=0 := by
    nlinarith [hm]
  have hd : (q:ℂ).re-xD (p:ℂ).re (p:ℂ).im=(4/3:ℝ)*m := by
    have h := (mul_eq_zero.mp hpi).resolve_right Real.pi_pos.ne'
    linarith
  by_contra ht
  have hc : ((q:ℂ).re-xD (p:ℂ).re (p:ℂ).im)*rhoD (p:ℂ).re (p:ℂ).im=(p:ℂ).re/100 := by
    apply mul_right_cancel₀ ht
    rw [hy] at hh
    dsimp [yD] at hh
    nlinarith [hh]
  have ha := congrArg abs hc
  rw [abs_mul,abs_of_pos (rhoD_pos p),abs_div,abs_of_pos (by norm_num : (0:ℝ)<100)] at ha
  have hb : |(q:ℂ).re-xD (p:ℂ).re (p:ℂ).im|≤1/50 := by
    have hs := (disk_coord_bounds p).1
    have hr := (rhoD_bounds p).1
    nlinarith [mul_nonneg (abs_nonneg ((q:ℂ).re-xD (p:ℂ).re (p:ℂ).im)) (sub_nonneg.mpr hr)]
  have hb' := abs_le.mp hb
  have hl : (-1:ℤ)<m := by exact_mod_cast (show (-1:ℝ)<m by linarith)
  have hu : m<(1:ℤ) := by exact_mod_cast (show (m:ℝ)<1 by linarith)
  have hm0 : m=0 := by omega
  rw [hm0] at hd
  norm_num at hd
  have hs : (p:ℂ).re=0 := by rw [hd] at hc; nlinarith
  have hx : (q:ℂ).re=0 := by simpa [xD,hs] using sub_eq_zero.mp hd
  have hr1 : rhoD (p:ℂ).re (p:ℂ).im<1 := by
    rw [hs]
    dsimp [rhoD]
    nlinarith [sq_pos_of_ne_zero ht]
  have habsy : |(q:ℂ).im|<1 := by
    rw [hy,yD,abs_mul,abs_of_pos (rhoD_pos p)]
    exact (mul_le_mul_of_nonneg_left (disk_coord_bounds p).2 (rhoD_pos p).le).trans_lt (by simpa using hr1)
  have hq := circle_equation q
  have hycases : (q:ℂ).im=1 ∨ (q:ℂ).im= -1 := sq_eq_one_iff.mp (by rw [hx] at hq; nlinarith)
  rcases hycases with h|h <;> rw [h] at habsy <;> norm_num at habsy

/-- Exact four branches, with their actual core point and cubic level. -/
theorem intersection_coordinates (negative : Bool) (p : UnitDisk) (q : Circle)
    (he : reverseDisk negative p=sphereCurve negative q) :
    (p:ℂ).im=0 ∧ (q:ℂ).im=0 ∧
      (((q:ℂ).re=1 ∧ cubic (p:ℂ).re=1) ∨
       ((q:ℂ).re= -1 ∧ cubic (p:ℂ).re= -1) ∨
       ((q:ℂ).re=1 ∧ cubic (p:ℂ).re= -1/3) ∨
       ((q:ℂ).re= -1 ∧ cubic (p:ℂ).re=1/3)) := by
  have ht := intersection_on_diameter negative p q he
  obtain ⟨hy,hh,hphase⟩ := (core_intersection_iff negative p q).mp he
  have hy0 : (q:ℂ).im=0 := by simpa [yD,ht] using hy
  have hxD : xD (p:ℂ).re (p:ℂ).im=cubic (p:ℂ).re := by rw [ht]; simp [xD,rhoD,cubic]; ring
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hphase
  have hpi : ((3/2:ℝ)*((q:ℂ).re-cubic (p:ℂ).re)-2*m)*Real.pi=0 := by
    rw [hxD] at hm
    nlinarith [hm]
  have hd : (q:ℂ).re-cubic (p:ℂ).re=(4/3:ℝ)*m := by
    have h := (mul_eq_zero.mp hpi).resolve_right Real.pi_pos.ne'
    linarith
  have hb := abs_le.mp (xyD_bounds p).1
  rw [hxD] at hb
  have hq := circle_equation q
  have hxs : (q:ℂ).re=1 ∨ (q:ℂ).re= -1 := sq_eq_one_iff.mp (by rw [hy0] at hq; nlinarith)
  refine ⟨ht,hy0,?_⟩
  rcases hxs with hx|hx
  · rw [hx] at hd
    have hl : (-1:ℤ)<m := by exact_mod_cast (show (-1:ℝ)<m by linarith)
    have hu : m<(2:ℤ) := by exact_mod_cast (show (m:ℝ)<2 by linarith)
    have hc : m=0 ∨ m=1 := by omega
    rcases hc with hm0|hm1
    · rw [hm0] at hd; norm_num at hd
      exact Or.inl ⟨hx,by linarith⟩
    · rw [hm1] at hd; norm_num at hd
      exact Or.inr (Or.inr (Or.inl ⟨hx,by linarith⟩))
  · rw [hx] at hd
    have hl : (-2:ℤ)<m := by exact_mod_cast (show (-2:ℝ)<m by linarith)
    have hu : m<(1:ℤ) := by exact_mod_cast (show (m:ℝ)<1 by linarith)
    have hc : m=0 ∨ m= -1 := by omega
    rcases hc with hm0|hm1
    · rw [hm0] at hd; norm_num at hd
      exact Or.inr (Or.inl ⟨hx,by linarith⟩)
    · rw [hm1] at hd; norm_num at hd
      exact Or.inr (Or.inr (Or.inr ⟨hx,by linarith⟩))

theorem puncture_intersection (negative : Bool) (k : Fin 4) :
    reverseDisk negative (puncture k)=sphereCurve negative (corePoint k) := by
  rw [core_intersection_iff]
  have hxD : xD (root k) 0=level k := by
    calc
      _ = cubic (root k) := by simp [xD,rhoD,cubic]; ring
      _ = _ := cubic_root k
  change (corePoint k:ℂ).im=yD (root k) 0 ∧
    (corePoint k:ℂ).re*(corePoint k:ℂ).im=xD (root k) 0*yD (root k) 0+root k*0/100 ∧
      Circle.exp (3*Real.pi/2*(corePoint k:ℂ).re)=Circle.exp (3*Real.pi/2*xD (root k) 0)
  rw [hxD]
  fin_cases k
  · norm_num [corePoint,level,yD]
  · norm_num [corePoint,level,yD]
  · refine ⟨by norm_num [corePoint,yD],by norm_num [corePoint,yD],?_⟩
    apply Circle.exp_eq_exp.mpr
    refine ⟨1,?_⟩
    norm_num [corePoint,level]
    ring
  · refine ⟨by norm_num [corePoint,yD],by norm_num [corePoint,yD],?_⟩
    apply Circle.exp_eq_exp.mpr
    refine ⟨-1,?_⟩
    norm_num [corePoint,level]
    ring

/-- Exact preimage of the unchanged core. This is the pair-map premise needed
by excision in the actual ZeroFraming target complement. -/
theorem disk_hits_core_iff (negative : Bool) (p : UnitDisk) :
    reverseDisk negative p∈range (sphereCurve negative) ↔ p∈range puncture := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨ht,_,h|h|h|h⟩ := intersection_coordinates negative p q hq.symm
    · have hs : (p:ℂ).re=root 0 := root_unique (by simpa [level] using h.2)
      exact ⟨0,Subtype.ext (Complex.ext (by simpa [puncture] using hs.symm) (by simpa [puncture] using ht.symm))⟩
    · have hs : (p:ℂ).re=root 1 := root_unique (by simpa [level] using h.2)
      exact ⟨1,Subtype.ext (Complex.ext (by simpa [puncture] using hs.symm) (by simpa [puncture] using ht.symm))⟩
    · have hs : (p:ℂ).re=root 2 := root_unique (by simpa [level] using h.2)
      exact ⟨2,Subtype.ext (Complex.ext (by simpa [puncture] using hs.symm) (by simpa [puncture] using ht.symm))⟩
    · have hs : (p:ℂ).re=root 3 := root_unique (by simpa [level] using h.2)
      exact ⟨3,Subtype.ext (Complex.ext (by simpa [puncture] using hs.symm) (by simpa [puncture] using ht.symm))⟩
  · rintro ⟨k,rfl⟩
    exact ⟨corePoint k,(puncture_intersection negative k).symm⟩

end Poincare4D.ReverseClasp
