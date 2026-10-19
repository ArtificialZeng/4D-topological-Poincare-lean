import LowerNormalCollar

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped NNReal
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

abbrev PositiveCoordinates (m : ℕ) := EuclideanSpace ℝ (Fin m) × ℝ≥0

def depthParameter (D : ℝ) (d : ℝ≥0) : unitInterval :=
  ⟨1-Real.smoothTransition ((d:ℝ)/D),by
    constructor
    · linarith [Real.smoothTransition.le_one ((d:ℝ)/D)]
    · linarith [Real.smoothTransition.nonneg ((d:ℝ)/D)]⟩

theorem continuous_depthParameter (D : ℝ) : Continuous (depthParameter D) := by
  exact (continuous_const.sub (Real.smoothTransition.continuous.comp
    (NNReal.continuous_coe.div_const D))).subtype_mk _

theorem depthParameter_zero (D : ℝ) : depthParameter D 0=1 := by
  apply Subtype.ext
  simp [depthParameter]

theorem depthParameter_deep (D : ℝ) (hD : 0<D) (d : ℝ≥0) (hd : D≤(d:ℝ)) :
    depthParameter D d=0 := by
  apply Subtype.ext
  simp [depthParameter,Real.smoothTransition.one_of_one_le ((one_le_div hD).mpr hd)]

variable {n k : ℕ}
variable (J : unitInterval → PositiveCoordinates (n-k) ≃ₜ PositiveCoordinates (n-k))
variable (hJ : Continuous (fun z : unitInterval × PositiveCoordinates (n-k) => J z.1 z.2))
variable (hJi : Continuous (fun z : unitInterval × PositiveCoordinates (n-k) => (J z.1).symm z.2))
variable (D : ℝ)

def depthCoordinateHomeomorph : LowerCoordinates n k ≃ₜ LowerCoordinates n k where
  toFun q := (q.1,(J (depthParameter D q.2.2) q.2.1,q.2.2))
  invFun q := (q.1,((J (depthParameter D q.2.2)).symm q.2.1,q.2.2))
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by
    have hs : Continuous (fun q : LowerCoordinates n k => depthParameter D q.2.2) :=
      (continuous_depthParameter D).comp (continuous_snd.comp continuous_snd)
    exact continuous_fst.prodMk
      ((hJ.comp (hs.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  continuous_invFun := by
    have hs : Continuous (fun q : LowerCoordinates n k => depthParameter D q.2.2) :=
      (continuous_depthParameter D).comp (continuous_snd.comp continuous_snd)
    exact continuous_fst.prodMk
      ((hJi.comp (hs.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))

variable (hk : k≤n) (c ε : ℝ) (hε : 0<ε)

/-- Explicit isotopy extension over the actual lower normal collar. It
preserves the exact original function value; it is not an assumed extension
homeomorphism. -/
def lowerDepthHomeomorph : (lowerCone hk c ε) ≃ₜ (lowerCone hk c ε) :=
  (lowerNormalCollar hk c ε hε).trans
    ((depthCoordinateHomeomorph J hJ hJi D).trans (lowerNormalCollar hk c ε hε).symm)

theorem lowerDepthHomeomorph_depth (z : lowerCone hk c ε) :
    lowerDepth hk ε (lowerDepthHomeomorph J hJ hJi D hk c ε hε z).1=
      lowerDepth hk ε z.1 := by
  have h := lowerTo_from hk c ε hε
    ((depthCoordinateHomeomorph J hJ hJi D) (lowerToCoordinates hk c ε hε z))
  have hv := congrArg (fun q : LowerCoordinates n k => (q.2.2:ℝ)) h
  exact hv

theorem lowerDepthHomeomorph_deep_fixed
    (hJ0 : ∀w,J 0 w=w) (hD : 0<D) (z : lowerCone hk c ε)
    (hz : D≤lowerDepth hk ε z.1) : lowerDepthHomeomorph J hJ hJi D hk c ε hε z=z := by
  have hs : depthParameter D (lowerToCoordinates hk c ε hε z).2.2=0 :=
    depthParameter_deep D hD _ hz
  have hc : depthCoordinateHomeomorph J hJ hJi D (lowerToCoordinates hk c ε hε z)=
      lowerToCoordinates hk c ε hε z := by
    change ((lowerToCoordinates hk c ε hε z).1,
      (J (depthParameter D (lowerToCoordinates hk c ε hε z).2.2)
        (lowerToCoordinates hk c ε hε z).2.1,(lowerToCoordinates hk c ε hε z).2.2))=_
    rw [hs,hJ0]
  change lowerFromCoordinates hk c ε hε
    (depthCoordinateHomeomorph J hJ hJi D (lowerToCoordinates hk c ε hε z))=z
  rw [hc,lowerFrom_to]

theorem lowerDepthHomeomorph_end_iff
    (hJe : ∀s w,(J s w).2=0 ↔ w.2=0) (z : lowerCone hk c ε) :
    (lowerDepthHomeomorph J hJ hJi D hk c ε hε z).1.2=0 ↔ z.1.2=0 := by
  change ((J (depthParameter D (lowerToCoordinates hk c ε hε z).2.2)
    (lowerToCoordinates hk c ε hε z).2.1).2:ℝ)=0 ↔ z.1.2=0
  rw [NNReal.coe_eq_zero,hJe]
  exact NNReal.coe_eq_zero.symm

end Poincare4D.EndRoundingSameCut
