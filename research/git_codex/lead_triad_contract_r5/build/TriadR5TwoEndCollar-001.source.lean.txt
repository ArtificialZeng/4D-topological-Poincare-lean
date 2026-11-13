import TriadR5ProductSmooth
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.ProductTopology
open CompactTriadInterface
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [ChartedSpace (EuclideanHalfSpace 4) P] [IsManifold (𝓡∂ 4) ∞ P]
local notation "X" => P × unitInterval
local notation "Y" => (P ⊕ P) × EuclideanHalfSpace 1

/-- Total coordinate injection with a smooth extension of its partial inverse. -/
def leftEmbedding (p0 : P) : OpenPartialHomeomorph P (P ⊕ P) where
  toFun := Sum.inl
  invFun := Sum.elim id (fun _ => p0)
  source := univ
  target := range Sum.inl
  map_source' := by intro p h; exact ⟨p,rfl⟩
  map_target' := by intro q h; trivial
  left_inv' := by intro p h; rfl
  right_inv' := by rintro q ⟨p,rfl⟩; rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inl
  continuousOn_toFun := continuous_inl.continuousOn
  continuousOn_invFun := (continuous_id.sumElim continuous_const).continuousOn

def rightEmbedding (p0 : P) : OpenPartialHomeomorph P (P ⊕ P) where
  toFun := Sum.inr
  invFun := Sum.elim (fun _ => p0) id
  source := univ
  target := range Sum.inr
  map_source' := by intro p h; exact ⟨p,rfl⟩
  map_target' := by intro q h; trivial
  left_inv' := by intro p h; rfl
  right_inv' := by rintro q ⟨p,rfl⟩; rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inr
  continuousOn_toFun := continuous_inr.continuousOn
  continuousOn_invFun := (continuous_const.sumElim continuous_id).continuousOn

def lowerBranch (p0 : P) : OpenPartialHomeomorph X Y :=
  ((lowerCollar (P := P)).restrOpen {x | (x.2:ℝ) < 1/2}
    (isOpen_lt (by fun_prop) continuous_const)).trans
    ((leftEmbedding p0).prod (Homeomorph.refl (EuclideanHalfSpace 1)).toOpenPartialHomeomorph)

def upperBranch (p0 : P) : OpenPartialHomeomorph X Y :=
  ((upperCollar (P := P)).restrOpen {x | (1/2:ℝ) < x.2}
    (isOpen_lt continuous_const (by fun_prop))).trans
    ((rightEmbedding p0).prod (Homeomorph.refl (EuclideanHalfSpace 1)).toOpenPartialHomeomorph)

theorem branch_sources (p0 : P) : Disjoint (lowerBranch p0).source (upperBranch p0).source := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' : (x.2:ℝ) < 1/2 := hx.1.2
  have hy' : (1/2:ℝ) < x.2 := hy.1.2
  exact (not_lt_of_ge hx'.le) hy'

theorem branch_targets (p0 : P) : Disjoint (lowerBranch p0).target (upperBranch p0).target := by
  rw [Set.disjoint_left]
  intro y hy hz
  obtain ⟨a,ha⟩ := hy.1.1
  obtain ⟨b,hb⟩ := hz.1.1
  cases ha.trans hb.symm

def twoEndCollar (p0 : P) : OpenPartialHomeomorph X Y :=
  (lowerBranch p0).disjointUnion (upperBranch p0) (branch_sources p0) (branch_targets p0)

theorem union_forward_smooth (e e' : OpenPartialHomeomorph X Y)
    (hs : Disjoint e.source e'.source) (ht : Disjoint e.target e'.target)
    (he : ContMDiffOn triadModel triadModel ∞ e e.source)
    (he' : ContMDiffOn triadModel triadModel ∞ e' e'.source) :
    ContMDiffOn triadModel triadModel ∞ (e.disjointUnion e' hs ht) (e.disjointUnion e' hs ht).source := by
  intro x hx
  rcases hx with hx | hx
  · have hd := (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change (if y ∈ e.source then e y else e' y) = e y
    simp [hy]
  · have hd := (he' x hx).contMDiffAt (e'.open_source.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [e'.open_source.mem_nhds hx] with y hy
    have hn : y ∉ e.source := fun h => Set.disjoint_left.mp hs h hy
    change (if y ∈ e.source then e y else e' y) = e' y
    simp [hn]

theorem union_inverse_smooth (e e' : OpenPartialHomeomorph X Y)
    (hs : Disjoint e.source e'.source) (ht : Disjoint e.target e'.target)
    (he : ContMDiffOn triadModel triadModel ∞ e.symm e.target)
    (he' : ContMDiffOn triadModel triadModel ∞ e'.symm e'.target) :
    ContMDiffOn triadModel triadModel ∞ (e.disjointUnion e' hs ht).symm (e.disjointUnion e' hs ht).target := by
  intro x hx
  rcases hx with hx | hx
  · have hd := (he x hx).contMDiffAt (e.open_target.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    change (if y ∈ e.target then e.symm y else e'.symm y) = e.symm y
    simp [hy]
  · have hd := (he' x hx).contMDiffAt (e'.open_target.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [e'.open_target.mem_nhds hx] with y hy
    have hn : y ∉ e.target := fun h => Set.disjoint_left.mp ht h hy
    change (if y ∈ e.target then e.symm y else e'.symm y) = e'.symm y
    simp [hn]

theorem lowerBranch_forward (p0 : P) : ContMDiffOn triadModel triadModel ∞
    (lowerBranch p0) (lowerBranch p0).source := by
  have hi : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (leftEmbedding p0) := ContMDiff.inl
  have hp := hi.prodMap (contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1))
  change ContMDiffOn triadModel triadModel ∞
    ((leftEmbedding p0).prod (Homeomorph.refl (EuclideanHalfSpace 1)).toOpenPartialHomeomorph ∘
      (lowerCollar (P := P))) _
  apply hp.comp_contMDiffOn
  exact (lowerCollar_smooth (P := P)).mono (by intro x hx; exact hx.1.1)

theorem upperBranch_forward (p0 : P) : ContMDiffOn triadModel triadModel ∞
    (upperBranch p0) (upperBranch p0).source := by
  have hi : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (rightEmbedding p0) := ContMDiff.inr
  have hp := hi.prodMap (contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1))
  change ContMDiffOn triadModel triadModel ∞
    ((rightEmbedding p0).prod (Homeomorph.refl (EuclideanHalfSpace 1)).toOpenPartialHomeomorph ∘
      (upperCollar (P := P))) _
  apply hp.comp_contMDiffOn
  exact (upperCollar_smooth (P := P)).mono (by intro x hx; exact hx.1.1)

theorem lowerBranch_inverse (p0 : P) : ContMDiffOn triadModel triadModel ∞
    (lowerBranch p0).symm (lowerBranch p0).target := by
  have hi : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (leftEmbedding p0).symm :=
    contMDiff_id.sumElim contMDiff_const
  have hp := hi.prodMap (contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1))
  change ContMDiffOn triadModel triadModel ∞
    ((lowerCollar (P := P)).symm ∘
      ((leftEmbedding p0).prod (Homeomorph.refl (EuclideanHalfSpace 1)).toOpenPartialHomeomorph).symm) _
  apply (lowerCollar_inverse_smooth (P := P)).comp hp.contMDiffOn
  intro x hx
  exact hx.2.1

theorem upperBranch_inverse (p0 : P) : ContMDiffOn triadModel triadModel ∞
    (upperBranch p0).symm (upperBranch p0).target := by
  have hi : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (rightEmbedding p0).symm :=
    contMDiff_const.sumElim contMDiff_id
  have hp := hi.prodMap (contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1))
  change ContMDiffOn triadModel triadModel ∞
    ((upperCollar (P := P)).symm ∘
      ((rightEmbedding p0).prod (Homeomorph.refl (EuclideanHalfSpace 1)).toOpenPartialHomeomorph).symm) _
  apply (upperCollar_inverse_smooth (P := P)).comp hp.contMDiffOn
  intro x hx
  exact hx.2.1

theorem twoEndCollar_forward (p0 : P) : ContMDiffOn triadModel triadModel ∞
    (twoEndCollar p0) (twoEndCollar p0).source :=
  union_forward_smooth _ _ _ _ (lowerBranch_forward p0) (upperBranch_forward p0)

theorem twoEndCollar_inverse (p0 : P) : ContMDiffOn triadModel triadModel ∞
    (twoEndCollar p0).symm (twoEndCollar p0).target :=
  union_inverse_smooth _ _ _ _ (lowerBranch_inverse p0) (upperBranch_inverse p0)

theorem lowerBranch_source (p0 : P) (x : X) :
    x ∈ (lowerBranch p0).source ↔ (x.2:ℝ) < 1/2 := by
  change ((x ∈ (lowerCollar (P := P)).source ∧ (x.2:ℝ) < 1/2) ∧ (True ∧ True)) ↔ _
  rw [lowerCollar_source]
  constructor
  · exact fun h => h.1.2
  · intro h; exact ⟨⟨by linarith,h⟩,trivial,trivial⟩

theorem upperBranch_source (p0 : P) (x : X) :
    x ∈ (upperBranch p0).source ↔ (1/2:ℝ) < x.2 := by
  change ((x ∈ (upperCollar (P := P)).source ∧ (1/2:ℝ) < x.2) ∧ (True ∧ True)) ↔ _
  rw [upperCollar_source]
  constructor
  · exact fun h => h.1.2
  · intro h; exact ⟨⟨by linarith,h⟩,trivial,trivial⟩

theorem twoEndCollar_apply_lower (p0 : P) (x : X) (h : (x.2:ℝ) < 1/2) :
    twoEndCollar p0 x = lowerBranch p0 x := by
  change (if x ∈ (lowerBranch p0).source then _ else _) = _
  rw [if_pos ((lowerBranch_source p0 x).mpr h)]
  rfl

theorem twoEndCollar_apply_upper (p0 : P) (x : X) (h : (1/2:ℝ) < x.2) :
    twoEndCollar p0 x = upperBranch p0 x := by
  change (if x ∈ (lowerBranch p0).source then _ else _) = _
  rw [if_neg (by rw [lowerBranch_source]; linarith)]
  rfl

theorem lowerBranch_zero (p0 p : P) :
    lowerBranch p0 (p,0) = (Sum.inl p,collarZero) := by
  change (Sum.inl p,chartAt (EuclideanHalfSpace 1) (0 : unitInterval) (0 : unitInterval)) = _
  simp [Icc_chartedSpaceChartAt,IccLeftChart,collarZero]
  apply Subtype.ext
  ext i; rfl

theorem upperBranch_zero (p0 p : P) :
    upperBranch p0 (p,1) = (Sum.inr p,collarZero) := by
  change (Sum.inr p,chartAt (EuclideanHalfSpace 1) (1 : unitInterval) (1 : unitInterval)) = _
  simp [Icc_chartedSpaceChartAt,IccRightChart,collarZero]
  apply Subtype.ext
  ext i; rfl

theorem twoEndCollar_zero_target (p0 : P) (q : P ⊕ P) :
    (q,collarZero) ∈ (twoEndCollar p0).target := by
  cases q with
  | inl p =>
    have hs : (p,(0 : unitInterval)) ∈ (twoEndCollar p0).source :=
      Or.inl ((lowerBranch_source p0 _).mpr (by norm_num))
    have he : twoEndCollar p0 (p,0) = (Sum.inl p,collarZero) :=
      (twoEndCollar_apply_lower p0 _ (by norm_num)).trans (lowerBranch_zero p0 p)
    rw [← he]; exact (twoEndCollar p0).map_source hs
  | inr p =>
    have hs : (p,(1 : unitInterval)) ∈ (twoEndCollar p0).source :=
      Or.inr ((upperBranch_source p0 _).mpr (by norm_num))
    have he : twoEndCollar p0 (p,1) = (Sum.inr p,collarZero) :=
      (twoEndCollar_apply_upper p0 _ (by norm_num)).trans (upperBranch_zero p0 p)
    rw [← he]; exact (twoEndCollar p0).map_source hs

theorem twoEndCollar_zero_eq (p0 : P) (q : P ⊕ P) :
    (twoEndCollar p0).symm (q,collarZero) = Sum.elim (fun p => (p,0)) (fun p => (p,1)) q := by
  cases q with
  | inl p =>
    have hs : (p,(0 : unitInterval)) ∈ (twoEndCollar p0).source :=
      Or.inl ((lowerBranch_source p0 _).mpr (by norm_num))
    have he : twoEndCollar p0 (p,0) = (Sum.inl p,collarZero) :=
      (twoEndCollar_apply_lower p0 _ (by norm_num)).trans (lowerBranch_zero p0 p)
    rw [← he]; exact (twoEndCollar p0).left_inv hs
  | inr p =>
    have hs : (p,(1 : unitInterval)) ∈ (twoEndCollar p0).source :=
      Or.inr ((upperBranch_source p0 _).mpr (by norm_num))
    have he : twoEndCollar p0 (p,1) = (Sum.inr p,collarZero) :=
      (twoEndCollar_apply_upper p0 _ (by norm_num)).trans (upperBranch_zero p0 p)
    rw [← he]; exact (twoEndCollar p0).left_inv hs

theorem twoEndCollar_face (p0 : P) (x : X) (hx : x ∈ (twoEndCollar p0).source) :
    (x.2 = 0 ∨ x.2 = 1) ↔ (twoEndCollar p0 x).2.val 0 = 0 := by
  rcases hx with hx | hx
  · have h := (lowerBranch_source p0 x).mp hx
    rw [twoEndCollar_apply_lower p0 x h]
    have hn : (lowerBranch p0 x).2.val 0 = (x.2:ℝ) := by
      change (chartAt (EuclideanHalfSpace 1) (0 : unitInterval) x.2).val 0 = _
      simp [Icc_chartedSpaceChartAt,IccLeftChart]
    rw [hn]
    constructor
    · rintro (hz | ho)
      · simp [hz]
      · rw [ho] at h; norm_num at h
    · intro hz; exact Or.inl (Subtype.ext hz)
  · have h := (upperBranch_source p0 x).mp hx
    rw [twoEndCollar_apply_upper p0 x h]
    have hn : (upperBranch p0 x).2.val 0 = 1-(x.2:ℝ) := by
      change (chartAt (EuclideanHalfSpace 1) (1 : unitInterval) x.2).val 0 = _
      simp [Icc_chartedSpaceChartAt,IccRightChart]
    rw [hn]
    constructor
    · rintro (hz | ho)
      · rw [hz] at h; norm_num at h
      · simp [ho]
    · intro hz; exact Or.inr (Subtype.ext (by change (x.2:ℝ) = 1; linarith))

end Poincare4D.TriadContractR5.ProductTopology
