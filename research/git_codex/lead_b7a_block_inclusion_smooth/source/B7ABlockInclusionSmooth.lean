import B7AReduce

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff Manifold
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open GlobalSelfPlumbing (Ambient)
open PlacementContractR3
open ThreeStageSmoothAtlas (blockMap blockSrc)

/-- The actual subtower inclusion is smooth with injective manifold derivative
at each point of a pinned block-interior chart. -/
theorem into_block_interior_smooth (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    (G : GeometricTower Q (m + 1)) (S : SmoothStage (tree Q a) m)
    (d : ℕ) (hd : d ≤ m) (v : Vertex (tree Q a) d)
    (i : Option (FiniteKinkPorts.Label ((tree Q a).kinkCount d v)))
    (p : Ambient) (hp : p ∈ blockSrc i) :
    letI := S.charts
    letI := G.smoothStage.charts
    let x := blockIn (tree Q a) m d hd v (blockMap ((tree Q a).sign d v) i ⟨p, hp⟩).val
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (into Q a m) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (into Q a m) x) := by
  let _ := S.charts
  let _ := G.smoothStage.charts
  let x := blockIn (tree Q a) m d hd v (blockMap ((tree Q a).sign d v) i ⟨p, hp⟩).val
  change ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (into Q a m) x ∧
    Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (into Q a m) x)
  let w : Vertex Q (d + 1) := vertex Q a d v
  -- The restricted tree gives the shifted vertex the same kink count and sign.
  let j : Option (FiniteKinkPorts.Label (Q.kinkCount (d + 1) w)) := i
  have hd' : d + 1 ≤ m + 1 := Nat.succ_le_succ hd
  obtain ⟨φ, hφsource, hφ⟩ := S.block_charts d hd v i
  obtain ⟨ψ, hψsource, hψ⟩ := G.smoothStage.block_charts (d + 1) hd' w j
  have hφp : p ∈ φ.source := hφsource.symm ▸ hp
  have hφx : φ p = x := hφ p hp
  have hagree : ∀ q ∈ φ.source, into Q a m (φ q) = ψ q := by
    intro q hq
    have hq' : q ∈ blockSrc i := hφsource ▸ hq
    let b := (blockMap ((tree Q a).sign d v) i ⟨q, hq'⟩).val
    calc
      into Q a m (φ q) = into Q a m (blockIn (tree Q a) m d hd v b) :=
        congrArg (fun y => into Q a m y) (hφ q hq')
      _ = blockIn Q (m + 1) (d + 1) hd' w b := into_block Q a m d hd v b
      _ = ψ q := (hψ q hq').symm
  let χ := φ.symm.trans ψ
  have hsource : χ.source = φ.target := by
    change φ.target ∩ (φ.symm ⁻¹' ψ.source) = φ.target
    have hsame : ψ.source = φ.source := hψsource.trans hφsource.symm
    rw [hsame]
    exact inter_eq_left.mpr (fun y hy => φ.map_target hy)
  have hx : x ∈ χ.source := by
    rw [hsource, ← hφx]
    exact φ.map_source hφp
  have heq : EqOn (into Q a m) χ χ.source := by
    intro y hy
    have hy' : y ∈ φ.target := hsource ▸ hy
    change into Q a m y = ψ (φ.symm y)
    exact (congrArg (fun z => into Q a m z) (φ.right_inv hy')).symm.trans
      (hagree (φ.symm y) (φ.map_target hy'))
  have hlocal : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (into Q a m) x :=
    ⟨χ, hx, heq⟩
  exact ⟨hlocal.contMDiffAt, (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective⟩

end Poincare4D.B7A
