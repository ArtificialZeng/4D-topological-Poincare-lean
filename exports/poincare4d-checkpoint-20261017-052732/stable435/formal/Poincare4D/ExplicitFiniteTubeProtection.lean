import Poincare4D.ExplicitFiniteTubeBoundary
import Poincare4D.FiniteChildOuterCollar

/-! The complete common generator corridor misses the actual retained outer
closed collar of the finite-kink block. This controls each whole transported
tube and its transverse edge, independently of any framing convention. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ExplicitFiniteGeneratorTubes
open Set Metric Topology Function GlobalSelfPlumbing
open DifferentialGeometry.Topology FiniteKinkGeneratorTubes
open TwoKinkGeneratorTubes (corridor)
variable {n:ℕ}

theorem translation_norm_lt_band (k : Fin n) {z : Plane} (hz : z∈corridor) :
    ‖translation k z‖<FiniteKinkPorts.bandRadius n := by
  have hnorm : ‖blockCenter k‖=4*(k:ℝ) := by
    rw [blockCenter,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
  have ht:=norm_add_le (blockCenter k) z
  rw [hnorm] at ht
  have hn:=Complex.norm_le_abs_re_add_abs_im z
  have hk : (k:ℝ)≤(n:ℝ) := by exact_mod_cast k.isLt.le
  change ‖blockCenter k+z‖<FiniteKinkPorts.bandRadius n
  dsimp [FiniteKinkPorts.bandRadius,FiniteKinkPorts.outerRadius]
  linarith [hz.1,hz.2]

theorem collarOutside_mem_retainedBand (p : FiniteKinkPorts.OuterTorus n×unitInterval) :
    FiniteChildOuterCollar.collarOutside n p∈FiniteKinkPorts.retainedBand n := by
  change FiniteKinkPorts.bandRadius n≤‖FiniteChildOuterCollar.collarBase p.1.1 p.2‖
  rw [FiniteChildOuterCollar.norm_collarBase]
  dsimp [FiniteKinkPorts.bandRadius]
  linarith [p.2.property.2]

/-- The actual quotient can create no new collision with the outer collar:
local representatives would have to be actual ports, while outside
representatives have strictly smaller base norm. -/
theorem actualMap_ne_outerCollar (sign : Fin n→Bool) (x : CommonSpace sign)
    (p : FiniteKinkPorts.OuterTorus n×unitInterval) :
    actualMap sign x≠FiniteChildOuterCollar.collar sign p := by
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inl x=>
      intro h
      obtain ⟨a,_,ha⟩:=(adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
        FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
        x (FiniteChildOuterCollar.collarOutside n p)).mp h
      exact disjoint_left.mp (FiniteKinkPorts.disjoint_ports_retainedBand n)
        ⟨a,ha⟩ (collarOutside_mem_retainedBand p)
    | inr x=>
      intro h
      have he : translatedOutside x.1 x.2=FiniteChildOuterCollar.collarOutside n p :=
        (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
      have hret:=collarOutside_mem_retainedBand p
      rw [←he] at hret
      exact not_lt_of_ge hret (translation_norm_lt_band x.1 x.2.1.property)

theorem tube_avoids_outerCollar (sign : Fin n→Bool) (k : Fin n) (p : SolidTorus sign k) :
    tube sign k p∉range (FiniteChildOuterCollar.collar sign) := by
  rintro ⟨q,hq⟩
  exact actualMap_ne_outerCollar sign (coordinateLift sign k p) q hq.symm

theorem disjoint_tube_outerCollar (sign : Fin n→Bool) (k : Fin n) :
    Disjoint (range (tube sign k)) (range (FiniteChildOuterCollar.collar sign)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ h
  exact tube_avoids_outerCollar sign k p h

end Poincare4D.ExplicitFiniteGeneratorTubes
