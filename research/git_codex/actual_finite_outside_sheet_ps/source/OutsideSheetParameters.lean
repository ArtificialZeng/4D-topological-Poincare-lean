import OutsideSheetTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOutsideSheetPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates

theorem isOpen_baseOpen (n : ℕ) : IsOpen (baseOpen n) := by
  have h : IsOpen (⋂ a : FiniteKinkPorts.Label n, {z : ℂ | portRadius < dist z (FiniteKinkPorts.center a)}) :=
    isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  convert (isOpen_lt continuous_norm (continuous_const (y := FiniteKinkPorts.outerRadius n))).inter h using 1
  ext z
  simp [baseOpen]

theorem isOpen_cartesianSet (n : ℕ) (b : Bool) : IsOpen (cartesianSet n b) := by
  cases b
  · exact isOpen_baseOpen n
  · exact isOpen_ball

theorem isOpen_domain (n : ℕ) (b : Bool) : IsOpen (domain n b) :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    ((isOpen_Ioo.preimage continuous_snd.fst).inter
      ((isOpen_cartesianSet n b).preimage
        (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd.snd)))

abbrev Source (n : ℕ) (b : Bool) := (Deficit (width b) × AngleWindow) × cartesianSet n b

def parameters (n : ℕ) (b : Bool) : domain n b ≃ₜ Source n b where
  toFun p := ((⟨p.val.1.val,p.val.1.property,p.property.1⟩,⟨p.val.2.1,p.property.2.1⟩),
    ⟨Complex.equivRealProdCLM.symm p.val.2.2,p.property.2.2⟩)
  invFun p := ⟨(⟨p.1.1.val,p.1.1.property.1⟩,(p.1.2.val,Complex.equivRealProdCLM p.2.val)),
    p.1.1.property.2,p.1.2.property,by
      rw [Complex.equivRealProdCLM.symm_apply_apply]; exact p.2.property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (Complex.equivRealProdCLM.apply_symm_apply p.val.2.2))
  right_inv p := by
    exact Prod.ext rfl (Subtype.ext (Complex.equivRealProdCLM.symm_apply_apply p.2.val))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem baseOpen_subset (n : ℕ) : baseOpen n ⊆ FiniteKinkPorts.outsideBase n := by
  intro z hz
  refine ⟨mem_closedBall_zero_iff.mpr hz.1.le,?_⟩
  intro h
  obtain ⟨a,ha⟩ := mem_iUnion.mp h
  exact (not_lt_of_ge (hz.2 a).le) (mem_ball.mp ha)

def baseInclusion (n : ℕ) : baseOpen n → FiniteKinkPorts.Base n := Set.inclusion (baseOpen_subset n)
theorem isOpenEmbedding_baseInclusion (n : ℕ) : IsOpenEmbedding (baseInclusion n) :=
  IsOpenEmbedding.inclusion (baseOpen_subset n) ((isOpen_baseOpen n).preimage continuous_subtype_val)

def normalInclusion : ball (0:ℂ) normalRadius → closedBall (0:ℂ) normalRadius :=
  Set.inclusion ball_subset_closedBall

theorem isOpenEmbedding_normalInclusion : IsOpenEmbedding normalInclusion :=
  IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)

def representative (n : ℕ) : (b : Bool) → ℝ → Source n b → FiniteKinkPorts.Outside n
  | false,c,p => (baseInclusion n p.2,radialWindow normalRadius (normalRadius/2) (by norm_num) c p.1)
  | true,c,p => FiniteKinkAtlas.outerNew (ActualFiniteOuterCornerPS.firstBase n c p.1,normalInclusion p.2)

theorem isOpenEmbedding_representative (n : ℕ) (b : Bool) (c : ℝ) :
    IsOpenEmbedding (representative n b c) := by
  cases b
  · exact ((isOpenEmbedding_baseInclusion n).prodMap
      (isOpenEmbedding_radialWindow normalRadius (normalRadius/2) (by norm_num) c)).comp
        (Homeomorph.prodComm _ _).isOpenEmbedding
  · exact FiniteKinkAtlas.isOpenEmbedding_outerNew.comp
      ((ActualFiniteOuterCornerPS.isOpenEmbedding_firstBase n c).prodMap isOpenEmbedding_normalInclusion)

theorem representative_misses (n : ℕ) (b : Bool) (c : ℝ) (a : FiniteKinkPorts.Trace n) :
    FiniteKinkPorts.outsidePort a ∉ range (representative n b c) := by
  rintro ⟨p,hp⟩
  cases b
  · have h := p.2.property.2 a.1
    have he := congrArg (fun q : FiniteKinkPorts.Outside n => (q.1:ℂ)) hp
    change (p.2:ℂ) = FiniteKinkPorts.center a.1 + (a.2.1:ℂ) at he
    rw [he] at h
    have hd : dist (FiniteKinkPorts.center a.1+(a.2.1:ℂ)) (FiniteKinkPorts.center a.1) = portRadius := by
      simp only [dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp a.2.1.property]
    rw [hd] at h
    exact (lt_irrefl _ h)
  · exact FiniteKinkAtlas.outerNew_misses
      (ActualFiniteOuterCornerPS.firstBase n c p.1,normalInclusion p.2) ⟨a,hp.symm⟩

def sourceChart {n : ℕ} (sign : Fin n → Bool) (b : Bool) (c : ℝ) :
    Source n b → FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.outsideInclusion sign ∘ representative n b c

theorem isOpenEmbedding_sourceChart {n : ℕ} (sign : Fin n → Bool) (b : Bool) (c : ℝ) :
    IsOpenEmbedding (sourceChart sign b c) :=
  TwoKinkAtlas.isOpenEmbedding_lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range
    (representative n b c) (isOpenEmbedding_representative n b c) (fun p ⟨a,ha⟩ => representative_misses n b c a ⟨p,ha.symm⟩)

def chart {n : ℕ} (sign : Fin n → Bool) (b : Bool) (c : ℝ) : domain n b → FiniteKinkPlumbing.Space sign :=
  sourceChart sign b c ∘ parameters n b

theorem isOpenEmbedding_chart {n : ℕ} (sign : Fin n → Bool) (b : Bool) (c : ℝ) :
    IsOpenEmbedding (chart sign b c) :=
  (isOpenEmbedding_sourceChart sign b c).comp (parameters n b).isOpenEmbedding

theorem representative_physical (n : ℕ) (b : Bool) (c : ℝ) (p : domain n b) :
    (((representative n b c (parameters n b p)).1:ℂ),((representative n b c (parameters n b p)).2:ℂ)) =
      physical n b c (raw p.val) := by cases b <;> rfl

end Poincare4D.ActualFiniteOutsideSheetPS
