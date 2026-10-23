import CornerPLCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteOuterCornerPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates

lemma one_le_outerRadius (n : ℕ) : 1 ≤ FiniteKinkPorts.outerRadius n := by
  have h := Nat.cast_nonneg (α := ℝ) n
  dsimp [FiniteKinkPorts.outerRadius]
  linarith

def firstBase (n : ℕ) (c : ℝ) (p : Deficit 1 × AngleWindow) : FiniteKinkAtlas.outerWindow n :=
  ⟨(radialWindow (FiniteKinkPorts.outerRadius n) 1 (one_le_outerRadius n) c p : ℂ),
    mem_closedBall_zero_iff.mp (radialWindow (FiniteKinkPorts.outerRadius n) 1
      (one_le_outerRadius n) c p).property,by
      rw [norm_radialWindow]
      have h := p.1.property.2
      dsimp [FiniteKinkPorts.bandRadius]
      linarith⟩

theorem continuous_firstBase (n : ℕ) (c : ℝ) : Continuous (firstBase n c) :=
  (continuous_subtype_val.comp (continuous_radialWindow _ _ (one_le_outerRadius n) c)).subtype_mk _

theorem isEmbedding_firstBase (n : ℕ) (c : ℝ) : IsEmbedding (firstBase n c) := by
  let g : FiniteKinkAtlas.outerWindow n → closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n) :=
    fun z => ⟨z.val,mem_closedBall_zero_iff.mpr z.property.1⟩
  apply IsEmbedding.of_comp (continuous_firstBase n c) (g := g) (by fun_prop)
  exact isEmbedding_radialWindow _ _ (one_le_outerRadius n) c

theorem isOpenEmbedding_firstBase (n : ℕ) (c : ℝ) : IsOpenEmbedding (firstBase n c) := by
  refine ⟨isEmbedding_firstBase n c,?_⟩
  have he : range (firstBase n c) =
      {z : FiniteKinkAtlas.outerWindow n | z.val ∈ ambientSector (FiniteKinkPorts.outerRadius n) 1 c} := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      have h := mem_range_self (f := radialWindow (FiniteKinkPorts.outerRadius n) 1
        (one_le_outerRadius n) c) p
      rw [range_radialWindow] at h
      exact h
    · intro hz
      have h : (⟨z.val,mem_closedBall_zero_iff.mpr z.property.1⟩ :
          closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n)) ∈
          range (radialWindow (FiniteKinkPorts.outerRadius n) 1 (one_le_outerRadius n) c) := by
        rw [range_radialWindow]
        exact hz
      obtain ⟨p,hp⟩ := h
      refine ⟨p,Subtype.ext ?_⟩
      exact congrArg (fun q : closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n) => (q : ℂ)) hp
  rw [he]
  exact (isOpen_ambientSector _ _ (one_le_outerRadius n) c).preimage continuous_subtype_val

def toWindow (n : ℕ) (c d : ℝ) : OuterCornerSource → FiniteKinkAtlas.OuterWindow n :=
  Prod.map (firstBase n c) (radialWindow normalRadius (normalRadius/2) (by norm_num) d)

theorem isOpenEmbedding_toWindow (n : ℕ) (c d : ℝ) : IsOpenEmbedding (toWindow n c d) :=
  (isOpenEmbedding_firstBase n c).prodMap (isOpenEmbedding_radialWindow _ _ (by norm_num) d)

def quotientWindow {n : ℕ} (sign : Fin n → Bool) :
    FiniteKinkAtlas.OuterWindow n → FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.outsideInclusion sign ∘ FiniteKinkAtlas.outerNew

theorem isOpenEmbedding_quotientWindow {n : ℕ} (sign : Fin n → Bool) :
    IsOpenEmbedding (quotientWindow sign) :=
  TwoKinkAtlas.isOpenEmbedding_lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range
    FiniteKinkAtlas.outerNew FiniteKinkAtlas.isOpenEmbedding_outerNew FiniteKinkAtlas.outerNew_misses

def chart {n : ℕ} (sign : Fin n → Bool) (c d : ℝ) : domain → FiniteKinkPlumbing.Space sign :=
  quotientWindow sign ∘ toWindow n c d ∘ sourceEquiv

theorem isOpenEmbedding_chart {n : ℕ} (sign : Fin n → Bool) (c d : ℝ) :
    IsOpenEmbedding (chart sign c d) :=
  (isOpenEmbedding_quotientWindow sign).comp ((isOpenEmbedding_toWindow n c d).comp sourceEquiv.isOpenEmbedding)

def representative (n : ℕ) (c d : ℝ) (p : domain) : FiniteKinkPorts.Outside n :=
  FiniteKinkAtlas.outerNew (toWindow n c d (sourceEquiv p))

theorem chart_representative {n : ℕ} (sign : Fin n → Bool) (c d : ℝ) (p : domain) :
    chart sign c d p = FiniteKinkPlumbing.outsideInclusion sign (representative n c d p) := rfl

theorem representative_physical (n : ℕ) (c d : ℝ) (p : domain) :
    (((representative n c d p).1 : ℂ),((representative n c d p).2 : ℂ)) =
      physical n c d (raw p.val) := rfl

theorem chart_boundary_iff {n : ℕ} (sign : Fin n → Bool) (c d : ℝ) (p : domain) :
    chart sign c d p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val.2 = 0 := by
  rw [chart_representative,FiniteKinkBoundary.outsideInclusion_mem_iff,
    FiniteKinkBoundary.outsideBoundary_iff]
  change ‖(radialWindow _ _ (one_le_outerRadius n) c (sourceEquiv p).1 : ℂ)‖ = _ ∨
    ‖(radialWindow _ _ (by norm_num) d (sourceEquiv p).2 : ℂ)‖ = _ ↔ _
  rw [norm_radialWindow,norm_radialWindow]
  change (FiniteKinkPorts.outerRadius n - (deficits p.val.1.val).1 = FiniteKinkPorts.outerRadius n ∨
    normalRadius - (deficits p.val.1.val).2 = normalRadius) ↔ _
  simpa only [sub_eq_self] using height_zero_iff p

theorem chart_center {n : ℕ} (sign : Fin n → Bool) (c d : ℝ)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n)) (w : sphere (0 : ℂ) normalRadius)
    (hz : (z : ℂ) = FiniteKinkPorts.outerRadius n • (Circle.exp c : ℂ))
    (hw : (w : ℂ) = normalRadius • (Circle.exp d : ℂ)) :
    chart sign c d center = FiniteKinkPlumbing.outsideInclusion sign
      (FiniteKinkPorts.outerMark (z,⟨w.val,mem_closedBall_zero_iff.mpr
        (mem_sphere_zero_iff_norm.mp w.property).le⟩)) := by
  rw [chart_representative]
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext <;> apply Subtype.ext
  · have h := congrArg Prod.fst (representative_physical n c d center)
    rw [center_raw] at h
    simp only [physical,deficits,max_self,neg_zero,add_zero,sub_zero] at h
    exact h.trans hz.symm
  · have h := congrArg Prod.snd (representative_physical n c d center)
    rw [center_raw] at h
    simp only [physical,deficits,max_self,neg_zero,add_zero,sub_zero] at h
    exact h.trans hw.symm

end Poincare4D.ActualFiniteOuterCornerPS
