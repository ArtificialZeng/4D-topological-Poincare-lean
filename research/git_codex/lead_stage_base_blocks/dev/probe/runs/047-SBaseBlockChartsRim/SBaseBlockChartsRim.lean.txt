import SBaseBlockChartsOuter

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open SmoothStageLead (H4 Compat argNear)
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteKinkPorts (outerRadius bandRadius)
open PlumbingCorner (Deficit radialWindow)
open BoundaryPhaseCoordinates (AngleWindow)
open InteriorHalfSpace (E4)
variable {n : ℕ}

theorem rimDepths_inverse (u : H4) :
    2*(rimDepths u).1*(rimDepths u).2 = u.val 0 ∧
      (rimDepths u).1^2-(rimDepths u).2^2 = u.val 1 := by
  let Q := Real.sqrt ((u.val 1)^2+(u.val 0)^2)
  have hQ : Q^2 = (u.val 1)^2+(u.val 0)^2 := Real.sq_sqrt (by positivity)
  have hab : |u.val 1| ≤ Q := (ThreeStageSmoothAtlas.sqrt_sum_bounds (u.val 1) (u.val 0)).1
  have hp : 0 ≤ (Q+u.val 1)/2 := by linarith [neg_abs_le (u.val 1)]
  have hm : 0 ≤ (Q-u.val 1)/2 := by linarith [le_abs_self (u.val 1)]
  have ha : (rimDepths u).1^2 = (Q+u.val 1)/2 := Real.sq_sqrt hp
  have hb : (rimDepths u).2^2 = (Q-u.val 1)/2 := Real.sq_sqrt hm
  have hmul : (2*(rimDepths u).1*(rimDepths u).2)^2 = (u.val 0)^2 := by
    calc (2*(rimDepths u).1*(rimDepths u).2)^2 = 4*((rimDepths u).1^2*(rimDepths u).2^2) := by ring
      _ = 4*((Q+u.val 1)/2*((Q-u.val 1)/2)) := by rw [ha,hb]
      _ = Q^2-(u.val 1)^2 := by ring
      _ = (u.val 0)^2 := by linarith
  have hn : 0 ≤ 2*(rimDepths u).1*(rimDepths u).2 := by unfold rimDepths; positivity
  exact ⟨by nlinarith [u.property],by linarith⟩

theorem rimDepths_square (a b α β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rimDepths (⟨!₂[2*a*b,a^2-b^2,α,β],by simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) ha) hb⟩ : H4) = (a,b) := by
  change (Real.sqrt ((Real.sqrt ((a^2-b^2)^2+(2*a*b)^2)+(a^2-b^2))/2),
    Real.sqrt ((Real.sqrt ((a^2-b^2)^2+(2*a*b)^2)-(a^2-b^2))/2)) = _
  rw [show (a^2-b^2)^2+(2*a*b)^2 = (a^2+b^2)^2 by ring,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a^2+b^2),
    show (a^2+b^2+(a^2-b^2))/2 = a^2 by ring,
    show (a^2+b^2-(a^2-b^2))/2 = b^2 by ring,
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]

def rimParams (η : ℝ) : rimDomain η ≃ₜ (Deficit η × AngleWindow) × (Deficit η × AngleWindow) where
  toFun u := ((⟨(rimDepths u).1,Real.sqrt_nonneg _,u.property.1⟩,⟨u.val.val 2,abs_lt.mp u.property.2.2.1⟩),
    ⟨(rimDepths u).2,Real.sqrt_nonneg _,u.property.2.1⟩,⟨u.val.val 3,abs_lt.mp u.property.2.2.2⟩)
  invFun p := ⟨⟨!₂[2*(p.1.1:ℝ)*(p.2.1:ℝ),(p.1.1:ℝ)^2-(p.2.1:ℝ)^2,p.1.2,p.2.2],
    by simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) p.1.1.property.1) p.2.1.property.1⟩,
    by
      change (rimDepths (⟨!₂[2*(p.1.1:ℝ)*(p.2.1:ℝ),(p.1.1:ℝ)^2-(p.2.1:ℝ)^2,p.1.2,p.2.2],_⟩ : H4)).1<η ∧
        (rimDepths (⟨!₂[2*(p.1.1:ℝ)*(p.2.1:ℝ),(p.1.1:ℝ)^2-(p.2.1:ℝ)^2,p.1.2,p.2.2],_⟩ : H4)).2<η ∧
        |(p.1.2:ℝ)|<Real.pi ∧ |(p.2.2:ℝ)|<Real.pi
      rw [rimDepths_square _ _ _ _ p.1.1.property.1 p.2.1.property.1]
      exact ⟨p.1.1.property.2,p.2.1.property.2,abs_lt.mpr p.1.2.property,abs_lt.mpr p.2.2.property⟩⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · exact (rimDepths_inverse u).1
    · exact (rimDepths_inverse u).2
    · rfl
    · rfl
  right_inv p := by
    apply Prod.ext <;> apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (rimDepths_square _ _ _ _ p.1.1.property.1 p.2.1.property.1)
    · rfl
    · apply Subtype.ext
      exact congrArg Prod.snd (rimDepths_square _ _ _ _ p.1.1.property.1 p.2.1.property.1)
    · rfl
  continuous_toFun := by dsimp only [rimDepths]; fun_prop
  continuous_invFun := by fun_prop

theorem rimDomain_open (η : ℝ) : IsOpen (rimDomain η) := by
  have h1 : Continuous (fun u : H4 => (rimDepths u).1) := by unfold rimDepths; fun_prop
  have h2 : Continuous (fun u : H4 => (rimDepths u).2) := by unfold rimDepths; fun_prop
  have h3 : Continuous (fun u : H4 => |u.val 2|) := by fun_prop
  have h4 : Continuous (fun u : H4 => |u.val 3|) := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter ((isOpen_lt h2 continuous_const).inter
    ((isOpen_lt h3 continuous_const).inter (isOpen_lt h4 continuous_const)))

theorem rimDomain_nonempty {η : ℝ} (hη : 0 < η) : Nonempty (rimDomain η) := by
  refine ⟨⟨⟨!₂[(0:ℝ),0,0,0],by simp⟩,?_⟩⟩
  simp [rimDomain,rimDepths,hη,Real.pi_pos]

def rimOutside (n : ℕ) (η α β : ℝ) (hη : η < 1/16) : rimDomain η → FiniteKinkPorts.Outside n :=
  Prod.map (outerBase n η α hη) (radialWindow normalRadius η (by norm_num [normalRadius] at *; linarith) β) ∘ rimParams η

theorem rimOutside_open (n : ℕ) (η α β : ℝ) (hη : η < 1/16) : IsOpenEmbedding (rimOutside n η α β hη) :=
  ((outerBase_open n η α hη).prodMap (PlumbingCorner.isOpenEmbedding_radialWindow _ _ _ β)).comp
    (rimParams η).isOpenEmbedding

theorem rimOutside_band (η α β : ℝ) (hη : η < 1/16) (u : rimDomain η) :
    rimOutside n η α β hη u ∈ FiniteKinkPlumbing.outerOpen n := by
  change bandRadius n < ‖(radialWindow (outerRadius n) η (by linarith [radius_ge_four n]) α (rimParams η u).1 : ℂ)‖
  rw [PlumbingCorner.norm_radialWindow]
  unfold bandRadius
  change outerRadius n-1 < outerRadius n-(rimDepths u).1
  linarith [u.property.1]

def rimMap (sign : Fin n → Bool) (η α β : ℝ) (hη : η < 1/16) : rimDomain η → Block sign :=
  FiniteKinkPlumbing.outsideInclusion sign ∘ rimOutside n η α β hη

theorem rimMap_open (sign : Fin n → Bool) (η α β : ℝ) (hη : η < 1/16) : IsOpenEmbedding (rimMap sign η α β hη) :=
  (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).comp
    (open_codRestrict _ (rimOutside_open n η α β hη) _ (rimOutside_band η α β hη))

def rootRimChart (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16) : Chart sign :=
  chartFrom (rimDomain η) (rimDomain_open η) (rimDomain_nonempty hη0)
    (rimMap sign η α β hη) (rimMap_open sign η α β hη)

theorem rootRimChart_topology (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16) :
    (rootRimChart sign η α β hη0 hη).target = rimDomain η ∧
    ∀ u ∈ rimDomain η, OutsideRep sign (rimCoord n α β u) ((rootRimChart sign η α β hη0 hη).symm u) := by
  refine ⟨chartFrom_target _ _ _ _ _, ?_⟩
  intro u hu
  exact ⟨rimOutside n η α β hη ⟨u,hu⟩,rfl,chartFrom_symm _ _ _ _ _ ⟨u,hu⟩⟩

theorem rootRimChart_reads (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16)
    (x : Block sign) (hx : x ∈ (rootRimChart sign η α β hη0 hη).source) :
    x ∈ FiniteKinkBoundary.boundarySet sign ↔ (rootRimChart sign η α β hη0 hη x).val 0 = 0 := by
  rw [rootRimChart,chartFrom_source] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [rootRimChart,chartFrom_apply]
  change FiniteKinkPlumbing.outsideInclusion sign (rimOutside n η α β hη u) ∈ _ ↔ u.val.val 0 = 0
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
  have ha : ‖((rimOutside n η α β hη u).1 : ℂ)‖ = outerRadius n-(rimDepths u).1 :=
    PlumbingCorner.norm_radialWindow (outerRadius n) η (by linarith [radius_ge_four n]) α (rimParams η u).1
  have hb : ‖((rimOutside n η α β hη u).2 : ℂ)‖ = normalRadius-(rimDepths u).2 :=
    PlumbingCorner.norm_radialWindow normalRadius η (by norm_num [normalRadius] at *; linarith) β (rimParams η u).2
  rw [ha,hb]
  have hprod := (rimDepths_inverse u).1
  constructor
  · rintro (h|h)
    · have hz : (rimDepths u).1=0 := by linarith
      rw [hz] at hprod
      simpa using hprod.symm
    · have hz : (rimDepths u).2=0 := by linarith
      rw [hz] at hprod
      simpa using hprod.symm
  · intro h
    have hm : 2*(rimDepths u).1*(rimDepths u).2=0 := hprod.trans h
    rcases mul_eq_zero.mp hm with h|h
    · have hz : (rimDepths u).1=0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact Or.inl (by rw [hz];ring)
    · exact Or.inr (by rw [h];ring)

def rimDepthsE (y : E4) : ℝ × ℝ :=
  (Real.sqrt ((Real.sqrt ((y 1)^2+(y 0)^2)+y 1)/2),
   Real.sqrt ((Real.sqrt ((y 1)^2+(y 0)^2)-y 1)/2))
def rimF (n : ℕ) (α β : ℝ) (y : E4) : Ambient :=
  ((outerRadius n-(rimDepthsE y).1) • ThreeStageSmoothAtlas.expI (α+y 2),
   (normalRadius-(rimDepthsE y).2) • ThreeStageSmoothAtlas.expI (β+y 3))
def rimG (n : ℕ) (α β : ℝ) (z : Ambient) : E4 :=
  let a := outerRadius n-‖z.1‖
  let b := normalRadius-‖z.2‖
  !₂[2*a*b,a^2-b^2,argNear α z.1-α,argNear β z.2-β]

theorem rimF_interior_smooth (n : ℕ) (α β : ℝ) (y : E4) (hy : 0 < y 0) : ContDiffAt ℝ ∞ (rimF n α β) y := by
  have h0 : ContDiffAt ℝ ∞ (fun y : E4 => y 0) y := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun y : E4 => y 1) y := by fun_prop
  have hQ := ThreeStageSmoothAtlas.cda_sqrt_sum h0 h1 hy.ne'
  let Q := Real.sqrt ((y 1)^2+(y 0)^2)
  have hsq : Q^2 = (y 1)^2+(y 0)^2 := Real.sq_sqrt (by positivity)
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hab : |y 1| < Q := by
    have ha : |y 1|^2 = (y 1)^2 := sq_abs _
    have hh : 0 < (y 0)^2 := sq_pos_of_pos hy
    nlinarith [abs_nonneg (y 1)]
  have hp : 0 < (Q+y 1)/2 := by linarith [neg_abs_le (y 1)]
  have hm : 0 < (Q-y 1)/2 := by linarith [le_abs_self (y 1)]
  have ha : ContDiffAt ℝ ∞ (fun y : E4 => (rimDepthsE y).1) y := ((hQ.add h1).div_const 2).sqrt hp.ne'
  have hb : ContDiffAt ℝ ∞ (fun y : E4 => (rimDepthsE y).2) y := ((hQ.sub h1).div_const 2).sqrt hm.ne'
  have hc := ThreeStageSmoothAtlas.contDiff_expI
  unfold rimF
  fun_prop

theorem rimG_F (η α β : ℝ) (hη : η < 1/16) (u : rimDomain η) : rimG n α β (rimF n α β u.val.val) = u.val.val := by
  have hr1 : 0 < outerRadius n-(rimDepths u).1 := by linarith [u.property.1,radius_ge_four n]
  have hr2 : 0 < normalRadius-(rimDepths u).2 := by norm_num [normalRadius] at *; linarith [u.property.2.1]
  have hn1 : ‖(rimF n α β u.val.val).1‖ = outerRadius n-(rimDepths u).1 := by
    rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    change ‖outerRadius n-(rimDepths u).1‖ = _
    exact Real.norm_of_nonneg hr1.le
  have hn2 : ‖(rimF n α β u.val.val).2‖ = normalRadius-(rimDepths u).2 := by
    rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    change ‖normalRadius-(rimDepths u).2‖ = _
    exact Real.norm_of_nonneg hr2.le
  have ha : argNear α (rimF n α β u.val.val).1 = α+u.val.val 2 :=
    ThreeStageSmoothAtlas.argAt_polar hr1 (by simpa using u.property.2.2.1)
  have hb : argNear β (rimF n α β u.val.val).2 = β+u.val.val 3 :=
    ThreeStageSmoothAtlas.argAt_polar hr2 (by simpa using u.property.2.2.2)
  ext i
  fin_cases i
  · change 2*(outerRadius n-‖(rimF n α β u.val.val).1‖)*(normalRadius-‖(rimF n α β u.val.val).2‖) = u.val.val 0
    rw [hn1,hn2,sub_sub_cancel,sub_sub_cancel]
    exact (rimDepths_inverse u).1
  · change (outerRadius n-‖(rimF n α β u.val.val).1‖)^2-(normalRadius-‖(rimF n α β u.val.val).2‖)^2 = u.val.val 1
    rw [hn1,hn2,sub_sub_cancel,sub_sub_cancel]
    exact (rimDepths_inverse u).2
  · change argNear α (rimF n α β u.val.val).1-α = u.val.val 2
    rw [ha];ring
  · change argNear β (rimF n α β u.val.val).2-β = u.val.val 3
    rw [hb];ring

theorem rim_inverse (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16)
    (u : H4) (hu : u ∈ (rootRimChart sign η α β hη0 hη).target) :
    OutsideRep sign (rimF n α β u.val) ((rootRimChart sign η α β hη0 hη).symm u) :=
  (rootRimChart_topology sign η α β hη0 hη).2 u (by rwa [← (rootRimChart_topology sign η α β hη0 hη).1])

theorem rim_forward (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16)
    (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ (rootRimChart sign η α β hη0 hη).source) :
    (rootRimChart sign η α β hη0 hη (FiniteKinkPlumbing.outsideInclusion sign o)).val = rimG n α β (outsideCoords o) := by
  rw [outside_inverse_info sign _ _ (rim_inverse sign η α β hη0 hη) o ho]
  apply Eq.symm
  apply rimG_F η α β hη ⟨_,?_⟩
  rw [← (rootRimChart_topology sign η α β hη0 hη).1]
  exact (rootRimChart sign η α β hη0 hη).map_source ho

theorem rim_forward_smooth (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16)
    (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ (rootRimChart sign η α β hη0 hη).source) :
    ContDiffAt ℝ ∞ (rimG n α β) (outsideCoords o) := by
  let u : rimDomain η := ⟨rootRimChart sign η α β hη0 hη (FiniteKinkPlumbing.outsideInclusion sign o), by
      rw [← (rootRimChart_topology sign η α β hη0 hη).1]
      exact (rootRimChart sign η α β hη0 hη).map_source ho⟩
  have hc : outsideCoords o = rimF n α β u.val.val := outside_inverse_info sign _ _ (rim_inverse sign η α β hη0 hη) o ho
  have hr1 : 0 < outerRadius n-(rimDepths u).1 := by linarith [u.property.1,radius_ge_four n]
  have hr2 : 0 < normalRadius-(rimDepths u).2 := by norm_num [normalRadius] at *; linarith [u.property.2.1]
  have hz1 : (outsideCoords o).1 ≠ 0 := by rw [hc]; exact smul_ne_zero hr1.ne' (Circle.coe_ne_zero _)
  have hz2 : (outsideCoords o).2 ≠ 0 := by rw [hc]; exact smul_ne_zero hr2.ne' (Circle.coe_ne_zero _)
  have hs1 : (outsideCoords o).1 * (Circle.exp (-α) : ℂ) ∈ Complex.slitPlane := by
    rw [hc];exact polar_slit hr1 (by simpa using u.property.2.2.1)
  have hs2 : (outsideCoords o).2 * (Circle.exp (-β) : ℂ) ∈ Complex.slitPlane := by
    rw [hc];exact polar_slit hr2 (by simpa using u.property.2.2.2)
  have hn1 : ContDiffAt ℝ ∞ (fun z : Ambient => outerRadius n-‖z.1‖) (outsideCoords o) :=
    contDiffAt_const.sub ((contDiffAt_norm ℝ hz1).comp _ contDiffAt_fst)
  have hn2 : ContDiffAt ℝ ∞ (fun z : Ambient => normalRadius-‖z.2‖) (outsideCoords o) :=
    contDiffAt_const.sub ((contDiffAt_norm ℝ hz2).comp _ contDiffAt_snd)
  have ha : ContDiffAt ℝ ∞ (fun z : Ambient => argNear α z.1) (outsideCoords o) :=
    (ThreeStageSmoothAtlas.cda_argAt α hs1).comp _ contDiffAt_fst
  have hb : ContDiffAt ℝ ∞ (fun z : Ambient => argNear β z.2) (outsideCoords o) :=
    (ThreeStageSmoothAtlas.cda_argAt β hs2).comp _ contDiffAt_snd
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact (contDiffAt_const.mul hn1).mul hn2
  · exact (hn1.pow 2).sub (hn2.pow 2)
  · exact ha.sub contDiffAt_const
  · exact hb.sub contDiffAt_const

theorem outside_transition_formula (sign : Fin n → Bool) (e e' : Chart sign) (F : E4 → Ambient) (G : Ambient → E4)
    (hi : ∀ u ∈ e.target, OutsideRep sign (F u.val) (e.symm u))
    (hf : ∀ o : FiniteKinkPorts.Outside n, FiniteKinkPlumbing.outsideInclusion sign o ∈ e'.source →
      (e' (FiniteKinkPlumbing.outsideInclusion sign o)).val = G (outsideCoords o))
    (y : E4) (hy : y ∈ (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)) :
    ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm) y = G (F y) := by
  have hu := hy.1
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
  have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
  obtain ⟨o,ho,hx⟩ := hi _ hu.1
  change outsideCoords o = F (((𝓡∂ 4).symm y).val) at ho
  have hos : FiniteKinkPlumbing.outsideInclusion sign o ∈ e'.source := by rw [← hx];exact hu.2
  change (e' (e.symm ((𝓡∂ 4).symm y))).val = _
  rw [hx,hf o hos,ho,hyv]

theorem rootRimChart_none_compat (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16) :
    Compat (rootRimChart sign η α β hη0 hη) (blockPatch sign none).half := by
  let e := rootRimChart sign η α β hη0 hη
  let B := noneOutsideCoordinates sign
  have fwd : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ (blockPatch sign none).half) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ (blockPatch sign none).half).source ∩ range (𝓡∂ 4)) := by
    have hs : ContDiffOn ℝ ∞ (B.G ∘ rimF n α β)
        ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ (blockPatch sign none).half).source ∩ range (𝓡∂ 4)) := by
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
      have hnb := blockPatch_source_interior sign none hu.2
      have h0 : 0 < y 0 := by
        have hp := ((𝓡∂ 4).symm y).property
        rw [hyv] at hp
        apply lt_of_le_of_ne hp
        intro hz
        apply hnb
        apply (rootRimChart_reads sign η α β hη0 hη _ (e.map_target hu.1)).mpr
        rw [e.right_inv hu.1,hyv]
        exact hz.symm
      exact ((ThreeStageSmoothAtlas.contDiff_expMap.comp GlobalPlumbingInteriorAtlas.ambientEquiv.contDiff).contDiffAt.comp y
        (rimF_interior_smooth n α β y h0)).contDiffWithinAt
    exact hs.congr (fun y hy => outside_transition_formula sign e _ (rimF n α β) B.G
      (rim_inverse sign η α β hη0 hη) B.forward y hy)
  have rev : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ ((blockPatch sign none).half.symm ≫ₕ e) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((blockPatch sign none).half.symm ≫ₕ e).source ∩ range (𝓡∂ 4)) := by
    have hs : ContDiffOn ℝ ∞ (rimG n α β ∘ B.F)
        ((𝓡∂ 4).symm ⁻¹' ((blockPatch sign none).half.symm ≫ₕ e).source ∩ range (𝓡∂ 4)) := by
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
      obtain ⟨o,ho,hx⟩ := B.inverse _ hu.1
      change outsideCoords o = B.F (((𝓡∂ 4).symm y).val) at ho
      have hos : FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source := by rw [← hx];exact hu.2
      have hG := rim_forward_smooth sign η α β hη0 hη o hos
      rw [ho,hyv] at hG
      exact (hG.comp y (B.smooth_inverse y hu.1 hy.2)).contDiffWithinAt
    exact hs.congr (fun y hy => outside_transition_formula sign _ e B.F (rimG n α β)
      B.inverse (rim_forward sign η α β hη0 hη) y hy)
  refine mem_groupoid_of_pregroupoid.mpr ⟨fwd,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact rev

theorem rootRimChart_good (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0 < η) (hη : η < 1/16) :
    GoodChart sign (rootRimChart sign η α β hη0 hη) := by
  apply good_of_none sign _ (rootRimChart_reads sign η α β hη0 hη) (rootRimChart_none_compat sign η α β hη0 hη)
  intro x hx hnb
  rw [rootRimChart,chartFrom_source] at hx
  obtain ⟨u,rfl⟩ := hx
  let o := rimOutside n η α β hη u
  have hB : FiniteKinkPlumbing.outsideInclusion sign o ∉ FiniteKinkBoundary.boundarySet sign := hnb
  have hr : ‖(o.1:ℂ)‖ ≠ outerRadius n := by
    intro h;apply hB;rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff];exact Or.inl h
  have hn : ‖(o.2:ℂ)‖ ≠ normalRadius := by
    intro h;apply hB;rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff];exact Or.inr h
  exact outside_none_source sign o
    (outer_band_free (rimOutside_band η α β hη u) (lt_of_le_of_ne (mem_closedBall_zero_iff.mp o.1.property.1) hr))
    (lt_of_le_of_ne (mem_closedBall_zero_iff.mp o.2.property) hn)

theorem a1_root_rim : A1RootRim := by
  intro n sign α β
  have hp : (0:ℝ)<1/32 := by norm_num
  have he : (1/32:ℝ)<1/16 := by norm_num
  have hr : (1/32:ℝ)<normalRadius := by norm_num [normalRadius]
  exact ⟨1/32,hp,hr,rootRimChart sign _ α β hp he,(rootRimChart_topology sign _ α β hp he).1,
    (rootRimChart_topology sign _ α β hp he).2,rootRimChart_good sign _ α β hp he⟩

theorem root_rim_coverage (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hb : ‖(o.1:ℂ)‖ = outerRadius n) (hn : ‖(o.2:ℂ)‖ = normalRadius) :
    ∃ (α β η : ℝ) (hη0 : 0<η) (hη : η<1/16),
      FiniteKinkPlumbing.outsideInclusion sign o ∈ (rootRimChart sign η α β hη0 hη).source := by
  let η : ℝ := 1/32
  have hp : 0<η := by norm_num [η]
  have hl : η<1/16 := by norm_num [η]
  let α := argNear 0 (o.1:ℂ)
  let β := argNear 0 (o.2:ℂ)
  let u : rimDomain η := ⟨⟨!₂[(0:ℝ),0,0,0],by simp⟩,by simp [rimDomain,rimDepths,hp,Real.pi_pos]⟩
  refine ⟨α,β,η,hp,hl,?_⟩
  rw [rootRimChart,chartFrom_source]
  refine ⟨u,?_⟩
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext <;> apply Subtype.ext
  · change (outerRadius n-(rimDepths u).1) • (Circle.exp (α+0):ℂ) = (o.1:ℂ)
    have hz : (rimDepths u).1=0 := by norm_num [u,rimDepths]
    rw [hz]
    simpa only [sub_zero,add_zero,hb,α,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using
      ThreeStageSmoothAtlas.norm_smul_argAt 0 (o.1:ℂ)
  · change (normalRadius-(rimDepths u).2) • (Circle.exp (β+0):ℂ) = (o.2:ℂ)
    have hz : (rimDepths u).2=0 := by norm_num [u,rimDepths]
    rw [hz]
    simpa only [sub_zero,add_zero,hn,β,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using
      ThreeStageSmoothAtlas.norm_smul_argAt 0 (o.2:ℂ)

end Poincare4D.SBase


