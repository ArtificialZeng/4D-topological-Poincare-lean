import R10FForkFamilies

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4

theorem word_eq_of_before {c d : ℕ → Bool} {n : ℕ} (h : ∀ k, k < n → c k = d k) :
    word c n = word d n := by
  unfold word JointAssociation.branchWord
  exact congrArg List.ofFn (funext fun i : Fin n => h i.val i.isLt)

section Assembly

variable {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    {S : MarkedSiblingFamily O} {B : BranchChartFamily O D} (F : ForkExtensionFamily S B)

def ForkExtensionFamily.compare (c d : ℕ → Bool) (n : ℕ) (h : word c n = word d n) :
    Stage (B.tree c) (branchDepth n) ≃ₜ Stage (B.tree d) (branchDepth n) :=
  compareEmbeddings (B.stage_embedding c n) (B.stage_embedding d n) (F.common_range c d n h)

theorem ForkExtensionFamily.common_stage (c d : ℕ → Bool) (n : ℕ) (h : word c n = word d n)
    (x : Stage (B.tree c) (branchDepth n)) :
    B.stage c n x = B.stage d n (F.compare c d n h x) :=
  comparison_reads (B.stage_embedding c n) (B.stage_embedding d n) (F.common_range c d n h) x

def ForkExtensionFamily.packageInStage (c : ℕ → Bool) (n : ℕ) (i : Fin (O.count (word c n))) :
    C(Stage (O.packageTree (word c n) i) 5, Stage (B.tree c) (branchDepth n)) :=
  liftInto (B.stage_embedding c n) (B.package (word c n) i) (F.package_lands c n i)

theorem ForkExtensionFamily.package_commutes (c : ℕ → Bool) (n : ℕ) (i : Fin (O.count (word c n)))
    (x : Stage (O.packageTree (word c n) i) 5) :
    B.package (word c n) i x = B.stage c n (F.packageInStage c n i x) :=
  (liftInto_reads (B.stage_embedding c n) _ (F.package_lands c n i) x).symm

def ForkExtensionFamily.tailInBranch (e : Word) (i : Fin (O.count (e ++ [true]))) :
    C((S.placement e i).defining.K, (B.defining (eventuallyTrue (e ++ [false]))).K) :=
  liftInto (B.embedding _) ((B.package (e ++ [true]) i).comp (S.placement e i).intoTower)
    (F.sibling_lands e i)

theorem ForkExtensionFamily.sibling_commutes (e : Word) (i : Fin (O.count (e ++ [true])))
    (x : (S.placement e i).defining.K) :
    B.package (e ++ [true]) i ((S.placement e i).intoTower x) =
      B.into (eventuallyTrue (e ++ [false])) (F.tailInBranch e i x) :=
  (liftInto_reads (B.embedding _) _ (F.sibling_lands e i) x).symm

include F in
theorem ForkExtensionFamily.nesting (c d : ℕ → Bool) (h : CantorLE c d) :
    range (B.into c) ⊆ range (B.into d) := by
  rcases h with rfl | ⟨n,hprefix,hc,hd⟩
  · exact subset_rfl
  · let A := F.ordered c d n (word_eq_of_before hprefix) hc hd
    rintro _ ⟨x, rfl⟩
    exact ⟨A.into x, A.reads x⟩

include F in
theorem ForkExtensionFamily.ordered_overlap (c d : ℕ → Bool) (n : ℕ) (h : word c n = word d n)
    (hc : c n = false) (hd : d n = true) :
    (B.into c '' (B.defining c).positiveFrontier) ∩ (B.into d '' (B.defining d).positiveFrontier) ⊆
      range (B.stage c n) := by
  let A := F.ordered c d n h hc hd
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
  have ha : A.into x = y := (B.embedding d).injective ((A.reads x).trans he.symm)
  obtain ⟨u,hu⟩ := A.frontier_cut x hx (ha.symm ▸ hy)
  exact ⟨u, congrArg (B.into c) hu⟩

include F in
theorem ForkExtensionFamily.frontier_overlap (c d : ℕ → Bool) (n : ℕ)
    (hne : c n ≠ d n) (h : word c n = word d n) :
    (B.into c '' (B.defining c).positiveFrontier) ∩ (B.into d '' (B.defining d).positiveFrontier) ⊆
      range (B.stage c n) := by
  cases hc : c n <;> cases hd : d n
  · exact (hne (hc.trans hd.symm)).elim
  · exact F.ordered_overlap c d n h hc hd
  · rw [inter_comm, F.common_range c d n h]
    exact F.ordered_overlap d c n h.symm hd hc
  · exact (hne (hc.trans hd.symm)).elim

def geometry_of_siblings_and_forks : GeometricAssociation O D where
  tower := S.tower
  sibling := S.placement
  siblingRoot := S.root
  sibling_marking := S.marked
  sibling_tail := S.tail
  branchTree := B.tree
  branchData := B.defining
  branch_prefix := B.branch_prefix
  branchRoot := B.root
  intoK := B.into
  embedding := B.embedding
  packageInto := B.package
  package_embedding := B.package_embedding
  tailIntoBranch := F.tailInBranch
  tail_embedding := fun e i => by
    have he : IsEmbedding ((B.package (e ++ [true]) i).comp (S.placement e i).intoTower) :=
      (B.package_embedding (e ++ [true]) i).comp (S.placement e i).embedding
    exact liftInto_embedding (B.embedding _) he (F.sibling_lands e i)
  sibling_commutes := F.sibling_commutes
  packageInStage := F.packageInStage
  packageInStage_embedding := fun c n i =>
    liftInto_embedding (B.stage_embedding c n) (B.package_embedding _ i) (F.package_lands c n i)
  package_commutes := F.package_commutes
  negative := B.negative
  nesting := F.nesting
  top_onto := B.top_onto
  stageCompare := F.compare
  common_stage := F.common_stage
  frontier_overlap_control := F.frontier_overlap

end Assembly

def associationChoice_of_siblings_and_forks {Q : LevelTree} {G : GeometricTower Q 5}
    (R : SourcePlacement G) (O : OrderedAssociation R.tree) (S : MarkedSiblingFamily O)
    (B : BranchChartFamily O R.defining) (F : ForkExtensionFamily S B) : AssociationChoice R where
  order := O
  geometry := geometry_of_siblings_and_forks F
  branch_actual := fun _ => rfl
  sibling_actual := S.actual

end Poincare4D.R10F.R41
