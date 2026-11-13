import SBaseBlockChartsNormal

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

theorem open_lift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (hf : IsOpenEmbedding f) (c : Z → Y) (hc : Continuous c) (hinj : Function.Injective c)
    (g : X → Z) (hg : Continuous g) (he : ∀ x, c (g x) = f x) : IsOpenEmbedding g := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hg
  · intro x y h
    apply hf.injective
    rw [← he x,← he y,h]
  · intro U hU
    have hh : g '' U = c ⁻¹' (f '' U) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(he x).symm⟩
      · rintro ⟨x,hx,h⟩
        exact ⟨x,hx,hinj ((he x).trans h)⟩
    rw [hh]
    exact (hf.isOpenMap U hU).preimage hc

def outerParams (η : ℝ) : outerDomain η ≃ₜ (Deficit η × AngleWindow) × ball (0 : ℂ) normalRadius where
  toFun u := ((⟨u.val.val 0,u.val.property,u.property.1⟩,⟨u.val.val 1,abs_lt.mp u.property.2.1⟩),
    ⟨Complex.equivRealProdCLM.symm (u.val.val 2,u.val.val 3),mem_ball_zero_iff.mpr u.property.2.2⟩)
  invFun p := ⟨⟨!₂[(p.1.1:ℝ),(p.1.2:ℝ),(p.2:ℂ).re,(p.2:ℂ).im],p.1.1.property.1⟩,
    p.1.1.property.2,abs_lt.mpr p.1.2.property,mem_ball_zero_iff.mp p.2.property⟩
  left_inv u := by apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨h,a⟩,z⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem radius_ge_four (n : ℕ) : (4 : ℝ) ≤ outerRadius n := by
  unfold outerRadius
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

def outerBase (n : ℕ) (η α : ℝ) (hη : η < 1/16) : Deficit η × AngleWindow → FiniteKinkPorts.Base n :=
  fun p => ⟨(radialWindow (outerRadius n) η (by linarith [radius_ge_four n]) α p : ℂ),
    FiniteKinkPorts.outer_band_mem_base
      (by rw [PlumbingCorner.norm_radialWindow]; linarith [p.1.property.1])
      (by rw [PlumbingCorner.norm_radialWindow]; unfold bandRadius; linarith [p.1.property.2])⟩

theorem outerBase_open (n : ℕ) (η α : ℝ) (hη : η < 1/16) : IsOpenEmbedding (outerBase n η α hη) := by
  let hR : η ≤ outerRadius n := by linarith [radius_ge_four n]
  let c : FiniteKinkPorts.Base n → closedBall (0 : ℂ) (outerRadius n) := fun z => ⟨z.val,z.property.1⟩
  apply open_lift (radialWindow (outerRadius n) η hR α) (PlumbingCorner.isOpenEmbedding_radialWindow _ _ hR α)
    c (by fun_prop) (fun x y h => by
      apply Subtype.ext
      change (c x).val = (c y).val
      exact congrArg Subtype.val h) (outerBase n η α hη)
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (PlumbingCorner.continuous_radialWindow _ _ hR α)
  · intro p
    rfl

def outerOutside (n : ℕ) (η α : ℝ) (hη : η < 1/16) : outerDomain η → FiniteKinkPorts.Outside n :=
  Prod.map (outerBase n η α hη) (fun z : ball (0 : ℂ) normalRadius =>
    (⟨z.val,ball_subset_closedBall z.property⟩ : closedBall (0 : ℂ) normalRadius)) ∘ outerParams η

theorem outerOutside_open (n : ℕ) (η α : ℝ) (hη : η < 1/16) : IsOpenEmbedding (outerOutside n η α hη) := by
  exact ((outerBase_open n η α hη).prodMap
    (open_codRestrict Subtype.val isOpen_ball.isOpenEmbedding_subtypeVal _ (fun z => ball_subset_closedBall z.property))).comp
      (outerParams η).isOpenEmbedding

theorem outerOutside_band (η α : ℝ) (hη : η < 1/16) (u : outerDomain η) :
    outerOutside n η α hη u ∈ FiniteKinkPlumbing.outerOpen n := by
  change bandRadius n < ‖(radialWindow (outerRadius n) η (by linarith [radius_ge_four n]) α (outerParams η u).1 : ℂ)‖
  rw [PlumbingCorner.norm_radialWindow]
  unfold bandRadius
  change outerRadius n - 1 < outerRadius n - u.val.val 0
  linarith [u.property.1]

def outerMap (sign : Fin n → Bool) (η α : ℝ) (hη : η < 1/16) : outerDomain η → Block sign :=
  FiniteKinkPlumbing.outsideInclusion sign ∘ outerOutside n η α hη

theorem outerMap_open (sign : Fin n → Bool) (η α : ℝ) (hη : η < 1/16) : IsOpenEmbedding (outerMap sign η α hη) :=
  (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).comp
    (open_codRestrict _ (outerOutside_open n η α hη) _ (outerOutside_band η α hη))

theorem outerDomain_open (η : ℝ) : IsOpen (outerDomain η) := by
  have hc : Continuous (fun u : H4 => Complex.equivRealProdCLM.symm (u.val 2,u.val 3)) := by fun_prop
  have h0 : Continuous (fun u : H4 => u.val 0) := by fun_prop
  have h1 : Continuous (fun u : H4 => |u.val 1|) := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_lt h1 continuous_const).inter (isOpen_lt hc.norm continuous_const))

theorem outerDomain_nonempty {η : ℝ} (hη : 0 < η) : Nonempty (outerDomain η) := by
  refine ⟨⟨⟨0,by simp⟩,?_,?_,?_⟩⟩
  · exact hη
  · simpa using Real.pi_pos
  · change ‖(0 : ℂ)‖ < normalRadius
    norm_num [normalRadius]

def rootOuterChart (sign : Fin n → Bool) (η α : ℝ) (hη0 : 0 < η) (hη : η < 1/16) : Chart sign :=
  chartFrom (outerDomain η) (outerDomain_open η) (outerDomain_nonempty hη0)
    (outerMap sign η α hη) (outerMap_open sign η α hη)

def outerF (n : ℕ) (α : ℝ) (y : E4) : Ambient :=
  ((outerRadius n-y 0) • ThreeStageSmoothAtlas.expI (α+y 1),Complex.equivRealProdCLM.symm (y 2,y 3))
def outerG (n : ℕ) (α : ℝ) (z : Ambient) : E4 :=
  !₂[outerRadius n-‖z.1‖,argNear α z.1-α,z.2.re,z.2.im]

theorem outside_inverse_info (sign : Fin n → Bool) (e : Chart sign) (F : E4 → Ambient)
    (hi : ∀ u ∈ e.target, OutsideRep sign (F u.val) (e.symm u))
    (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source) :
    outsideCoords o = F (e (FiniteKinkPlumbing.outsideInclusion sign o)).val := by
  obtain ⟨op,hc,hx⟩ := hi _ (e.map_source ho)
  have hh : op = o := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (hx.symm.trans (e.left_inv ho))
  exact (congrArg outsideCoords hh).symm.trans hc

theorem rootOuterChart_topology (sign : Fin n → Bool) (η α : ℝ) (hη0 : 0 < η) (hη : η < 1/16) :
    (rootOuterChart sign η α hη0 hη).target = outerDomain η ∧
    ∀ u ∈ outerDomain η, OutsideRep sign (outerF n α u.val) ((rootOuterChart sign η α hη0 hη).symm u) := by
  refine ⟨chartFrom_target _ _ _ _ _, ?_⟩
  intro u hu
  exact ⟨outerOutside n η α hη ⟨u,hu⟩,rfl,chartFrom_symm _ _ _ _ _ ⟨u,hu⟩⟩

theorem outerG_F (η α : ℝ) (hη : η < 1/16) (u : outerDomain η) : outerG n α (outerF n α u.val.val) = u.val.val := by
  have hr : 0 < outerRadius n-u.val.val 0 := by linarith [u.property.1,radius_ge_four n]
  have hn : ‖(outerF n α u.val.val).1‖ = outerRadius n-u.val.val 0 := by
    rw [outerF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one,Real.norm_of_nonneg hr.le]
  have ha : argNear α (outerF n α u.val.val).1 = α+u.val.val 1 :=
    ThreeStageSmoothAtlas.argAt_polar hr (by simpa using u.property.2.1)
  ext i
  fin_cases i
  · change outerRadius n-‖(outerF n α u.val.val).1‖ = u.val.val 0
    rw [hn]; ring
  · change argNear α (outerF n α u.val.val).1-α = u.val.val 1
    rw [ha]; ring
  · rfl
  · rfl

def rootOuterCoordinates (sign : Fin n → Bool) (η α : ℝ) (hη0 : 0 < η) (hη : η < 1/16) :
    OutsideCoordinates sign (rootOuterChart sign η α hη0 hη) where
  F := outerF n α
  G := outerG n α
  inverse u hu := (rootOuterChart_topology sign η α hη0 hη).2 u
    (by rwa [← (rootOuterChart_topology sign η α hη0 hη).1])
  forward o ho := by
    have ht := rootOuterChart_topology sign η α hη0 hη
    have hi : ∀ u ∈ (rootOuterChart sign η α hη0 hη).target,
      OutsideRep sign (outerF n α u.val) ((rootOuterChart sign η α hη0 hη).symm u) :=
      fun u hu => ht.2 u (by rwa [← ht.1])
    rw [outside_inverse_info sign _ _ hi o ho]
    exact (outerG_F η α hη ⟨_,by rw [← ht.1]; exact (rootOuterChart sign η α hη0 hη).map_source ho⟩).symm
  smooth_inverse y _ _ := by
    have hc := ThreeStageSmoothAtlas.contDiff_expI
    unfold outerF
    fun_prop
  smooth_forward o ho := by
    have ht := rootOuterChart_topology sign η α hη0 hη
    have hi : ∀ u ∈ (rootOuterChart sign η α hη0 hη).target,
      OutsideRep sign (outerF n α u.val) ((rootOuterChart sign η α hη0 hη).symm u) :=
      fun u hu => ht.2 u (by rwa [← ht.1])
    let u : outerDomain η := ⟨_,by rw [← ht.1]; exact (rootOuterChart sign η α hη0 hη).map_source ho⟩
    have hc : outsideCoords o = outerF n α u.val.val := outside_inverse_info sign _ _ hi o ho
    have hr : 0 < outerRadius n-u.val.val 0 := by linarith [u.property.1,radius_ge_four n]
    have hz : (outsideCoords o).1 ≠ 0 := by rw [hc]; exact smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
    have hs : (outsideCoords o).1 * (Circle.exp (-α) : ℂ) ∈ Complex.slitPlane := by
      rw [hc]; exact polar_slit hr (by simpa using u.property.2.1)
    have hn : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.1‖) (outsideCoords o) :=
      (contDiffAt_norm ℝ hz).comp _ contDiffAt_fst
    have ha : ContDiffAt ℝ ∞ (fun z : Ambient => argNear α z.1) (outsideCoords o) :=
      (ThreeStageSmoothAtlas.cda_argAt α hs).comp _ contDiffAt_fst
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.sub hn
    · exact ha.sub contDiffAt_const
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd

theorem rootOuterChart_reads (sign : Fin n → Bool) (η α : ℝ) (hη0 : 0 < η) (hη : η < 1/16)
    (x : Block sign) (hx : x ∈ (rootOuterChart sign η α hη0 hη).source) :
    x ∈ FiniteKinkBoundary.boundarySet sign ↔ (rootOuterChart sign η α hη0 hη x).val 0 = 0 := by
  rw [rootOuterChart,chartFrom_source] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [rootOuterChart,chartFrom_apply]
  change FiniteKinkPlumbing.outsideInclusion sign (outerOutside n η α hη u) ∈ _ ↔ u.val.val 0 = 0
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
  have hn : ‖((outerOutside n η α hη u).2 : ℂ)‖ < normalRadius := u.property.2.2
  rw [or_iff_left (ne_of_lt hn)]
  change ‖(radialWindow (outerRadius n) η (by linarith [radius_ge_four n]) α (outerParams η u).1 : ℂ)‖ = outerRadius n ↔ _
  rw [PlumbingCorner.norm_radialWindow]
  change outerRadius n-u.val.val 0 = outerRadius n ↔ u.val.val 0 = 0
  constructor <;> intro h <;> linarith

theorem outer_band_free {z : ℂ} (hb : bandRadius n < ‖z‖) (hR : ‖z‖ < outerRadius n) :
    z ∈ FiniteKinkAtlas.freeBase n := by
  refine ⟨hR,fun a => ?_⟩
  have ht := dist_triangle z (FiniteKinkPorts.center a) 0
  rw [dist_zero_right,dist_zero_right] at ht
  have hc := FiniteKinkPorts.norm_center_le a
  norm_num [bandRadius,outerRadius,GlobalSelfPlumbing.portRadius] at hb ⊢
  linarith

theorem rootOuterChart_good (sign : Fin n → Bool) (η α : ℝ) (hη0 : 0 < η) (hη : η < 1/16) :
    GoodChart sign (rootOuterChart sign η α hη0 hη) := by
  apply good_of_none sign _ (rootOuterChart_reads sign η α hη0 hη)
    (outside_coordinates_compat sign (rootOuterCoordinates sign η α hη0 hη) (noneOutsideCoordinates sign))
  intro x hx hnb
  rw [rootOuterChart,chartFrom_source] at hx
  obtain ⟨u,rfl⟩ := hx
  let o := outerOutside n η α hη u
  have he : ‖(o.1:ℂ)‖ ≠ outerRadius n := by
    intro h
    apply hnb
    change FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkBoundary.boundarySet sign
    rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
    exact Or.inl h
  have hR : ‖(o.1:ℂ)‖ < outerRadius n := lt_of_le_of_ne (mem_closedBall_zero_iff.mp o.1.property.1) he
  exact outside_none_source sign o (outer_band_free (outerOutside_band η α hη u) hR) u.property.2.2

theorem a1_root_outer : A1RootOuter := by
  intro n sign α
  have hp : (0 : ℝ) < 1/32 := by norm_num
  have hl : (1/32 : ℝ) < 1/16 := by norm_num
  exact ⟨1/32,hp,hl,rootOuterChart sign _ α hp hl,(rootOuterChart_topology sign _ α hp hl).1,
    (rootOuterChart_topology sign _ α hp hl).2,rootOuterChart_good sign _ α hp hl⟩

theorem rootOuterChart_compat (sign : Fin n → Bool) (η κ α β : ℝ)
    (hη0 : 0 < η) (hκ0 : 0 < κ) (hη : η < 1/16) (hκ : κ < 1/16) :
    Compat (rootOuterChart sign η α hη0 hη) (rootOuterChart sign κ β hκ0 hκ) :=
  outside_coordinates_compat sign (rootOuterCoordinates sign η α hη0 hη) (rootOuterCoordinates sign κ β hκ0 hκ)

theorem root_outer_coverage (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hb : ‖(o.1 : ℂ)‖ = outerRadius n) (hn : ‖(o.2 : ℂ)‖ < normalRadius) :
    ∃ (α η : ℝ) (hη0 : 0 < η) (hη : η < 1/16),
      FiniteKinkPlumbing.outsideInclusion sign o ∈ (rootOuterChart sign η α hη0 hη).source := by
  let η : ℝ := 1/32
  have hp : 0 < η := by norm_num [η]
  have hl : η < 1/16 := by norm_num [η]
  let α := argNear 0 (o.1 : ℂ)
  let u : outerDomain η := ⟨⟨!₂[(0:ℝ),0,(o.2:ℂ).re,(o.2:ℂ).im],by simp⟩,
    hp,by simpa using Real.pi_pos,hn⟩
  refine ⟨α,η,hp,hl,?_⟩
  rw [rootOuterChart,chartFrom_source]
  refine ⟨u,?_⟩
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext <;> apply Subtype.ext
  · change (outerRadius n-0) • (Circle.exp (α+0) : ℂ) = (o.1 : ℂ)
    simpa only [sub_zero,add_zero,hb,α,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using
      ThreeStageSmoothAtlas.norm_smul_argAt 0 (o.1 : ℂ)
  · rfl

theorem rootOuterChart_normal_compat (sign : Fin n → Bool) (η α : ℝ) (hη0 : 0 < η) (hη : η < 1/16)
    (c : ℂ) (θ κ : ℝ) (hc : c ∈ FiniteKinkAtlas.freeBase n) (hκ0 : 0 < κ) (hκ : κ < normalRadius) :
    Compat (rootOuterChart sign η α hη0 hη) (normalChart sign c θ κ hc hκ0 hκ) := by
  have ht := normalChart_topology sign c θ κ hc hκ0 hκ
  exact outside_coordinates_compat sign (rootOuterCoordinates sign η α hη0 hη)
    (normalOutsideCoordinates sign c θ κ hκ _ ht.1 ht.2)

end Poincare4D.SBase
