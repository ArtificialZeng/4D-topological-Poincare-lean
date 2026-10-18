import ActualCapReplacement
import ActualTreeEnds

/-! A nonshrinking defining sequence produced from actual signed one-kink
fillings, not from assumed region geometry. It is an unramified concrete
instance only. No link certification, diameter decay or general design is claimed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization
open Set Metric Topology Function
open FiniteBranchingPlumbingTower

/-- The genuine one-successor LevelTree, with either sign at every stage. -/
def linearTree (sign : ℕ → Bool) : LevelTree where
  width := fun _ => 1
  width_zero := rfl
  kinkCount := fun _ _ => 1
  sign := fun n _ _ => sign n
  children := fun _ =>
    { toFun := fun _ => ⟨0,0⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by
        rintro ⟨i,j⟩
        have hi : i=0 := Subsingleton.elim _ _
        subst i
        have hj : j=0 := Subsingleton.elim _ _
        subst j
        rfl }

theorem linearTree_noTerminal (sign : ℕ → Bool) (n : ℕ)
    (v : Fin ((linearTree sign).width n)) :
    0 < (linearTree sign).kinkCount n v := Nat.zero_lt_one

def capIterate (sign : ℕ → Bool) : ℕ → C(Handle,Handle)
  | 0 => ContinuousMap.id _
  | n+1 => (capIterate sign n).comp (cap (sign n))

theorem isClosedEmbedding_capIterate (sign : ℕ → Bool) (n : ℕ) :
    IsClosedEmbedding (capIterate sign n) := by
  induction n with
  | zero => exact (Homeomorph.refl Handle).isClosedEmbedding
  | succ n ih => exact ih.comp (isClosedEmbedding_cap (sign n))

def capRegion (sign : ℕ → Bool) (n : ℕ) : Set Handle := range (capIterate sign n)

theorem capRegion_nested (sign : ℕ → Bool) (n : ℕ) :
    capRegion sign (n+1) ⊆ capRegion sign n := by
  rintro x ⟨p,rfl⟩
  exact ⟨cap (sign n) p,rfl⟩

private theorem connected_handle : ConnectedSpace Handle := by
  have h₁ := Metric.isConnected_closedBall
    (x:=(0:ℂ)) (FiniteKinkPorts.outerRadius_pos 1).le
  have h₂ := Metric.isConnected_closedBall (x:=(0:ℂ))
    (show 0≤GlobalSelfPlumbing.normalRadius by norm_num [GlobalSelfPlumbing.normalRadius])
  let : ConnectedSpace (closedBall (0:ℂ) (FiniteKinkPorts.outerRadius 1)) :=
    Subtype.connectedSpace h₁
  let : ConnectedSpace (closedBall (0:ℂ) GlobalSelfPlumbing.normalRadius) :=
    Subtype.connectedSpace h₂
  infer_instance

theorem isConnected_capRegion (sign : ℕ → Bool) (n : ℕ) :
    IsConnected (capRegion sign n) := by
  let := connected_handle
  exact isConnected_range (capIterate sign n).continuous

/-- All five region axioms are proved from actual compact filling maps.
There is deliberately no diameter or singleton-intersection field. -/
def actualRegions (sign : ℕ → Bool) :
    CassonDecompositionEnds.Regions (CassonGeometricControl.parent (linearTree sign)) Handle where
  region := fun n _ => capRegion sign n
  compact := fun n _ => isCompact_range (capIterate sign n).continuous
  nonempty := fun n _ => (isConnected_capRegion sign n).nonempty
  nested := fun n _ => capRegion_nested sign n
  disjoint := by
    intro n i j hij
    have he : i=j := by
      change @Eq (Fin 1) i j
      exact Subsingleton.elim _ _
    exact False.elim (hij he)

def linearEnd (sign : ℕ → Bool) : CassonGeometricControl.End (linearTree sign) :=
  CassonGeometricControl.firstEnd (linearTree sign) (linearTree_noTerminal sign)

/-- The original, possibly nondegenerate, whole nested intersection. -/
def residual (sign : ℕ → Bool) : Set Handle := ⋂ n,capRegion sign n

theorem branchFiber_eq_residual (sign : ℕ → Bool)
    (b : CassonGeometricControl.End (linearTree sign)) :
    (actualRegions sign).branchFiber b=residual sign := rfl

theorem residual_nonempty_connected (sign : ℕ → Bool) :
    IsConnected (residual sign) :=
  (actualRegions sign).isConnected_branchFiber
    (fun n _=>isConnected_capRegion sign n) (linearEnd sign)

theorem outerPoint_not_mem_residual (sign : ℕ → Bool)
    (p : FiniteKinkPorts.OuterTorus 1) : outerPoint p∉residual sign := by
  intro hp
  exact outerPoint_not_mem_cap (sign 0) p (mem_iInter.mp hp 1)

/-- The decomposition is the actual native quotient, with no topology or
Hausdorff certificate supplied by an input field. -/
abbrev Compactification (sign : ℕ → Bool) := (actualRegions sign).Space

/-- Every two distinct points of the whole residual continuum are identified;
every point outside it remains a singleton class. -/
theorem actual_quotient_fibers (sign : ℕ → Bool) (x y : Handle) :
    (actualRegions sign).quotientMap x=(actualRegions sign).quotientMap y ↔
      x=y ∨ (x∈residual sign ∧ y∈residual sign) := by
  rw [(actualRegions sign).quotientMap_eq_iff]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨mem_iInter.mpr (fun n=>by obtain ⟨v,hx,_⟩:=h n;exact hx),
        mem_iInter.mpr (fun n=>by obtain ⟨v,_,hy⟩:=h n;exact hy)⟩
  · rintro (h|⟨hx,hy⟩)
    · exact Or.inl h
    · exact Or.inr (fun n=>⟨⟨0,by change 0<1;decide⟩,mem_iInter.mp hx n,mem_iInter.mp hy n⟩)

/-- The complete retained root marking survives injectively in the actual
quotient; no points of this solid torus are collapsed with a branch fiber. -/
theorem quotient_outerPoint_injective (sign : ℕ → Bool) :
    Injective (fun p : FiniteKinkPorts.OuterTorus 1 =>
      (actualRegions sign).quotientMap (outerPoint p)) := by
  intro p q he
  have hpq : outerPoint p=outerPoint q :=
    ((actual_quotient_fibers sign _ _).mp he).resolve_right
      (fun h=>outerPoint_not_mem_residual sign p h.1)
  exact Prod.ext (Subtype.ext (congrArg (fun x : Handle=>(x.1:ℂ)) hpq))
    (congrArg (fun x : Handle=>x.2) hpq)

/-- The original continuum is the literal full preimage of the unique end. -/
theorem entire_residual_fiber (sign : ℕ → Bool) :
    (actualRegions sign).quotientMap ⁻¹'
      {(actualRegions sign).endPoint (linearEnd sign)}=residual sign :=
  (actualRegions sign).quotient_branch_fiber (linearEnd sign)

/-- At every depth the compact defining region consists exactly of an
ACTUAL signed parent block together with the next embedded child cap. -/
theorem finite_layer_cover (sign : ℕ → Bool) (n : ℕ) :
    capRegion sign n=
      range ((capIterate sign n).comp (block (sign n))) ∪ capRegion sign (n+1) := by
  apply Subset.antisymm
  · rintro x ⟨p,rfl⟩
    have hp : p∈range (block (sign n)) ∪ range (cap (sign n)) := by
      rw [block_cap_cover];trivial
    rcases hp with ⟨q,rfl⟩|⟨q,rfl⟩
    · exact Or.inl ⟨q,rfl⟩
    · exact Or.inr ⟨q,rfl⟩
  · intro x hx
    rcases hx with ⟨p,rfl⟩|hp
    · exact ⟨block (sign n) p,rfl⟩
    · exact capRegion_nested sign n hp

/-- The complete trace equation persists at every actual depth. -/
theorem finite_layer_trace (sign : ℕ → Bool) (n : ℕ) (a : Trace) :
    capIterate sign (n+1) (childCoordinates.symm (childTrace a))=
      capIterate sign n (block (sign n) (parentTrace (sign n) a)) :=
  congrArg (capIterate sign n) (cap_trace (sign n) a)

/-- Exact layer/exterior membership, retaining the full closed attaching tube. -/
theorem finite_layer_overlap (sign : ℕ → Bool) (n : ℕ) (p : Parent (sign n)) :
    capIterate sign n (block (sign n) p)∈capRegion sign (n+1) ↔
      p∈range (parentTrace (sign n)) := by
  rw [←block_mem_cap_iff (sign n) p]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,(isClosedEmbedding_capIterate sign n).injective hq⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,congrArg (capIterate sign n) hq⟩

end Poincare4D.CassonDesignRealization
