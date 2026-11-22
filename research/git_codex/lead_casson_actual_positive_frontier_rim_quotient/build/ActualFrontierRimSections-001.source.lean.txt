import ActualFrontierRimQuotient

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Metric Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open ActualSignedRamifiedDesignBridge (unglued)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)

private theorem dense_strict_base (q : ℕ) :
    Dense ({z | ‖(z : ℂ)‖ < outerRadius q} : Set (closedBall (0 : ℂ) (outerRadius q))) := by
  rw [dense_iff_closure_eq, IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
  have h : Subtype.val '' ({z | ‖(z : ℂ)‖ < outerRadius q} :
      Set (closedBall (0 : ℂ) (outerRadius q))) = ball 0 (outerRadius q) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact mem_ball_zero_iff.mpr hu
    · intro hz
      exact ⟨⟨z,ball_subset_closedBall hz⟩,mem_ball_zero_iff.mp hz,rfl⟩
  rw [h, closure_ball _ (outerRadius_pos q).ne']
  exact eq_univ_of_forall fun z => z.property

private theorem nodeEmbedding_mem_unglued (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (x : NodeHandle T d v) (hx : x ∈ unglued (T.kinkCount d v)) :
    nodeEmbedding T d v x ∈ unglued (T.kinkCount 0 (rootVertex T)) := by
  induction d with
  | zero =>
    have hv := rootVertex_unique T v
    subst v
    exact hx
  | succ d ih =>
    let a := (T.children d v).1
    let k := (T.children d v).2
    let q := T.kinkCount (d+1) v
    let y := cap (T.sign d a) k q x
    have hy : y ∈ unglued (T.kinkCount d a) :=
      range_cap_subset_unglued (T.sign d a) k q (mem_range_self x)
    exact ih a y hy

/-- Rim preservation extends to the entire source by varying only its base
coordinate while holding the original closed normal-rim coordinate fixed. -/
theorem nodeEmbedding_closed_normalRim (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (x : NodeHandle T d v) (hx : ‖(x.2 : ℂ)‖ = normalRadius) :
    nodeEmbedding T d v x ∈ normalRim T := by
  let q := T.kinkCount d v
  let f : closedBall (0 : ℂ) (outerRadius q) → RootHandle T :=
    fun b => nodeEmbedding T d v (b,x.2)
  have hf : Continuous f :=
    (nodeEmbedding T d v).continuous.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed (f ⁻¹' normalRim T) := (isClosed_normalRim T).preimage hf
  have hsub : {z : closedBall (0 : ℂ) (outerRadius q) | ‖(z : ℂ)‖ < outerRadius q} ⊆
      f ⁻¹' normalRim T := by
    intro z hz
    exact ((actualNode_normalRim_iff T d v (z,x.2) hz).mpr hx).2
  exact hclosed.closure_subset_iff.mpr hsub (dense_strict_base q x.1)

def nodeNormalRim (q : ℕ) : Set (CompactHandle q) := {x | ‖(x.2 : ℂ)‖ = normalRadius}

def nodeRimSection (T : LevelTree) (d : ℕ) (v : Vertex T d) : Set (RootHandle T) :=
  nodeEmbedding T d v '' nodeNormalRim (T.kinkCount d v)

/-- Explicit product coordinates with the complete closed base disk and
normal circle, retaining every corner parameter. -/
def nodeRimProduct (q : ℕ) :
    (closedBall (0 : ℂ) (outerRadius q) × sphere (0 : ℂ) normalRadius) ≃ₜ nodeNormalRim q where
  toFun x := ⟨(x.1,⟨x.2.val,sphere_subset_closedBall x.2.property⟩),
    mem_sphere_zero_iff_norm.mp x.2.property⟩
  invFun x := (x.val.1,⟨x.val.2.val,mem_sphere_zero_iff_norm.mpr x.property⟩)
  left_inv x := Prod.ext rfl (Subtype.ext rfl)
  right_inv x := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Each full original rim section is the image of the literal source solid torus. -/
def nodeRimSectionHomeomorph (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    (closedBall (0 : ℂ) (outerRadius (T.kinkCount d v)) × sphere (0 : ℂ) normalRadius) ≃ₜ
      nodeRimSection T d v :=
  (nodeRimProduct _).trans ((isClosedEmbedding_nodeEmbedding T d v).isEmbedding.homeomorphImage _)

theorem nodeRimSection_subset_normalRim (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    nodeRimSection T d v ⊆ normalRim T := by
  rintro _ ⟨x,hx,rfl⟩
  exact nodeEmbedding_closed_normalRim T d v x hx

theorem nodeRimSection_subset_region (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    nodeRimSection T d v ⊆ region T d v := image_subset_range _ _

/-- The converse is needed only after passing to a whole deeper cap,
where the original parent source base is known to be strict. -/
theorem childRegion_inter_rim_subset_parentSection (T : LevelTree) (d : ℕ)
    (v : Vertex T (d+1)) :
    region T (d+1) v ∩ normalRim T ⊆ nodeRimSection T d (T.children d v).1 := by
  rintro _ ⟨⟨x,rfl⟩,hr⟩
  let a := (T.children d v).1
  let k := (T.children d v).2
  let q := T.kinkCount (d+1) v
  let y := cap (T.sign d a) k q x
  have hy : y ∈ unglued (T.kinkCount d a) :=
    range_cap_subset_unglued (T.sign d a) k q (mem_range_self x)
  have hroot := nodeEmbedding_mem_unglued T d a y hy
  have hn := (actualNode_normalRim_iff T d a y hy).mp ⟨hroot,hr⟩
  exact ⟨y,hn,rfl⟩

theorem nodeRimSection_nested (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)) :
    nodeRimSection T (d+1) v ⊆ nodeRimSection T d (T.children d v).1 :=
  (subset_inter (nodeRimSection_subset_region T (d+1) v)
    (nodeRimSection_subset_normalRim T (d+1) v)).trans
      (childRegion_inter_rim_subset_parentSection T d v)

theorem originalBranchFiber_inter_rim_eq (T : LevelTree) (b : CassonGeometricControl.End T) :
    ((actualRegions T).branchFiber b ∩ normalRim T) = ⋂ n, nodeRimSection T n (b.val n) := by
  apply Subset.antisymm
  · intro x hx
    apply mem_iInter.mpr
    intro n
    have h := childRegion_inter_rim_subset_parentSection T n (b.val (n+1))
      ⟨mem_iInter.mp hx.1 (n+1),hx.2⟩
    change x ∈ nodeRimSection T n (CassonGeometricControl.parent T n (b.val (n+1))) at h
    rwa [b.property n] at h
  · intro x hx
    exact ⟨mem_iInter.mpr fun n => nodeRimSection_subset_region T n (b.val n) (mem_iInter.mp hx n),
      nodeRimSection_subset_normalRim T 0 (b.val 0) (mem_iInter.mp hx 0)⟩

/-- The nesting is strict in the relative topology of the actual original
root rim. The whole child lies in the open base image of its parent. -/
theorem nodeRimSection_strict_nested (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)) :
    (Subtype.val : normalRim T → RootHandle T) ⁻¹' nodeRimSection T (d+1) v ⊆
      interior ((Subtype.val : normalRim T → RootHandle T) ⁻¹'
        nodeRimSection T d (T.children d v).1) := by
  let a := (T.children d v).1
  let A : Set (normalRim T) := Subtype.val ⁻¹' openBase T d a
  have ho : IsOpen A := (isOpen_openBase T d a).preimage continuous_subtype_val
  have hsub : A ⊆ Subtype.val ⁻¹' nodeRimSection T d a := by
    intro x hx
    obtain ⟨p,hp,he⟩ := hx
    have hr : nodeEmbedding T d a p ∈ normalRim T := he.symm ▸ x.property
    have hroot := nodeEmbedding_mem_unglued T d a p hp
    exact ⟨p,(actualNode_normalRim_iff T d a p hp).mp ⟨hroot,hr⟩,he⟩
  intro x hx
  apply interior_maximal hsub ho
  exact region_child_subset_openBase T d v (nodeRimSection_subset_region T (d+1) v hx)

end Poincare4D.ActualFrontier
