import H2KSmoothSlit

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

def swapPlane : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.prodComm ℝ ℝ

def flipCut : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := fun p => (-p.1,p.2)
  invFun := fun p => (-p.1,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

def conjProfile {r : ℝ} (F : PlaneProfile r) (E : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hE : ∀ p : ℝ × ℝ, 8*r ≤ |p.1| ∨ 8*r ≤ |p.2| →
      8*r ≤ |(E p).1| ∨ 8*r ≤ |(E p).2|) : PlaneProfile r where
  change := ⟨fun q => E.symm (F.change (q.1,E q.2)),
    E.symm.continuous.comp (F.change.continuous.comp (continuous_fst.prodMk
      (E.continuous.comp continuous_snd)))⟩
  start p := by simp [F.start]
  injective t := E.symm.injective.comp ((F.injective t).comp E.injective)
  fixed t p hp := by simp [F.fixed t (E p) (hE p hp)]

def swapProfile {r : ℝ} (F : PlaneProfile r) : PlaneProfile r :=
  conjProfile F swapPlane (fun _ h => h.symm)

def flipProfile {r : ℝ} (F : PlaneProfile r) : PlaneProfile r :=
  conjProfile F flipCut (fun _ h => by simpa [flipCut] using h)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

def endSide (s : Bool) : H1.Handle.Side := if s then .top else .bottom

def sameMark (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) : Bool :=
  let lower := decide (endSide j.1 = lowerSide (canonicalWindows O) i)
  match j.2 with
  | .first => lower
  | .middle => !lower
  | .finish => lower

/-- Smooth same-face joins. At the transitions between different face
groups the paired bevel creates a third, transverse product face. -/
def profileFor (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) {r : ℝ}
    (hr : 0 < r) : PlaneProfile r :=
  if sameMark O i j then
    match j.2 with
    | .first => diagonalProfile hr
    | .middle => swapProfile (supportedSlitProfile hr)
    | .finish => flipProfile (diagonalProfile hr)
  else swapProfile (bevelProfile hr)

theorem zero_middle_bottom_profile (O : AnchoredOutput seed) {r : ℝ} (hr : 0 < r) :
    (profileFor O 0 (false,.middle) hr).change (1,(0,0)) = (0,r) := by
  have hzero := first_zero_of_e1R2 (canonical_selection O)
  have hs : lowerSide (canonicalWindows O) 0 = .bottom := by rw [lowerSide,hzero]; decide
  have h : sameMark O 0 (false,.middle) = false := by simp [sameMark,endSide,hs]
  rw [profileFor,ite_eq_right (by simp [h])]
  change (0,(pairedBevel r (1,(0,0))).1) = (0,r)
  apply Prod.ext
  · rfl
  · change (0+(1:ℝ)*bevelRise r 0*rimGate r 0) = r
    rw [rimGate_plateau hr (by simpa using (show 0 ≤ 4*r by positivity))]
    simp [bevelRise,max_eq_right hr.le]

end Poincare4D.H2K
