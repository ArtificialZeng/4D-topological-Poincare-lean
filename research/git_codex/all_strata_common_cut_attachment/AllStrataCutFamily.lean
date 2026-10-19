import InteriorCommonCut

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.AllStrataCommonCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open HCCommonEndCutContract CommonEndCutProducer
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

abbrev InteriorAt (c : ℝ) := {p : {x | g x ∈ Icc u v ∧
  IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) g x} // g p.val = c}

abbrev Index (_F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :=
  InteriorAt (g:=g) (u:=u) (v:=v) c ⊕
    (BottomAt (f₀:=f₀) (u:=u) (v:=v) c ⊕ TopAt (f₁:=f₁) (u:=u) (v:=v) c)

@[instance_reducible] def indexFintype (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Fintype (Index F c) := by
  classical
  let := F.interior.finite.fintype
  let := F.bottom.finite.fintype
  let := F.top.finite.fintype
  exact Fintype.ofFinite _

def oldHeight (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℝ
  | .inl p => handleHeight (F.interior.D p.val)
  | .inr (.inl p) => handleHeight (F.bottom.D p.val)
  | .inr (.inr p) => handleHeight (F.top.D p.val)

def oldRadius (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℝ
  | .inl p => handleRadius (F.interior.D p.val)
  | .inr (.inl p) => handleRadius (F.bottom.D p.val)
  | .inr (.inr p) => handleRadius (F.top.D p.val)

def oldExtent (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → unitInterval
  | .inl _ => 1
  | .inr (.inl p) => F.bottom.e p.val
  | .inr (.inr p) => F.top.e p.val

structure CutFamily (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) where
  δ : ℝ
  δ_pos : 0 < δ
  δ_small : δ < ε
  d : Index F c → CutData
  E_eq : ∀ i, (d i).E = oldHeight F c i
  R_eq : ∀ i, (d i).R = oldRadius F c i
  e_eq : ∀ i, (d i).e = (oldExtent F c i:ℝ)
  δ_eq : ∀ i, (d i).δ = δ
  band_bound : ∀ i, (d i).R^2*(d i).s^2+(d i).e*(d i).s < ε

theorem exists_cutFamily (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) (hε : 0 < ε) :
    Nonempty (CutFamily F c ε) := by
  classical
  let := indexFintype F c
  let A := Unit ⊕ Index F c
  let h : A → ℝ := Sum.elim (fun _ => ε) (fun i => oldHeight F c i/2)
  have hh : ∀ a, 0 < h a := by
    rintro (a | i)
    · exact hε
    · rcases i with p | (p | p) <;> exact half_pos (handleHeight_pos _)
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image (Set.univ : Set A) h (Set.toFinite _) Set.univ_nonempty
  let δ := h a/2
  have hδ : 0 < δ := half_pos (hh a)
  have hδε : δ < ε := (half_lt_self (hh a)).trans_le (hmin (.inl ()) (mem_univ _))
  have hδE (i : Index F c) : δ < oldHeight F c i/2 :=
    (half_lt_self (hh a)).trans_le (hmin (.inr i) (mem_univ _))
  have hc (i : Index F c) : ∃ d : CutData,
      d.E=oldHeight F c i ∧ d.R=oldRadius F c i ∧ d.e=(oldExtent F c i:ℝ) ∧ d.δ=δ ∧
        d.R^2*d.s^2+d.e*d.s < ε := by
    rcases i with p | (p | p)
    · exact exists_cutData (F.interior.D p.val) 1 (by norm_num) ε δ hε hδ (hδE (.inl p))
    · exact exists_cutData (F.bottom.D p.val) (F.bottom.e p.val) (F.bottom.positive p.val)
        ε δ hε hδ (hδE (.inr (.inl p)))
    · exact exists_cutData (F.top.D p.val) (F.top.e p.val) (F.top.positive p.val)
        ε δ hε hδ (hδE (.inr (.inr p)))
  choose d hE hR he hd hb using hc
  exact ⟨⟨δ,hδ,hδε,d,hE,hR,he,hd,hb⟩⟩

#print axioms exists_cutFamily
end Poincare4D.AllStrataCommonCut
