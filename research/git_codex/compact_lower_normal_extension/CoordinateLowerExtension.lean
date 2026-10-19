import LowerExtensionCutoff

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.CompactLowerNormalExtension
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut
variable {n k : ℕ}

def coordinateForward (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (q : LowerCoordinates n k) : LowerCoordinates n k :=
  (q.1,(compactForward C (depthTime D hD s q.2.2) q.2.1,q.2.2))
def coordinateBackward (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (q : LowerCoordinates n k) : LowerCoordinates n k :=
  (q.1,(compactBackward C (depthTime D hD s q.2.2) q.2.1,q.2.2))

theorem coordinateBackward_forward (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) :
    coordinateBackward C D hD s (coordinateForward C D hD s q)=q := by
  simp [coordinateForward,coordinateBackward,compactBackward_forward]

theorem coordinateForward_backward (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) :
    coordinateForward C D hD s (coordinateBackward C D hD s q)=q := by
  simp [coordinateForward,coordinateBackward,compactForward_backward]

theorem continuous_coordinateForward (C : Config) (D : ℝ) (hD : 0<D) :
    Continuous (fun z : unitInterval × LowerCoordinates n k => coordinateForward C D hD z.1 z.2) := by
  have hd : Continuous (fun z : unitInterval × LowerCoordinates n k => z.2.2.2) := by fun_prop
  have hw : Continuous (fun z : unitInterval × LowerCoordinates n k => z.2.2.1) := by fun_prop
  have hs := (continuous_depthTime D hD).comp (continuous_fst.prodMk hd)
  have hmap := (continuous_compactForward (m:=n-k) C).comp (hs.prodMk hw)
  exact continuous_snd.fst.prodMk (hmap.prodMk hd)

theorem continuous_coordinateBackward (C : Config) (D : ℝ) (hD : 0<D) :
    Continuous (fun z : unitInterval × LowerCoordinates n k => coordinateBackward C D hD z.1 z.2) := by
  have hd : Continuous (fun z : unitInterval × LowerCoordinates n k => z.2.2.2) := by fun_prop
  have hw : Continuous (fun z : unitInterval × LowerCoordinates n k => z.2.2.1) := by fun_prop
  have hs := (continuous_depthTime D hD).comp (continuous_fst.prodMk hd)
  have hmap := (continuous_compactBackward (m:=n-k) C).comp (hs.prodMk hw)
  exact continuous_snd.fst.prodMk (hmap.prodMk hd)

def coordinateHomeomorph (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval) :
    LowerCoordinates n k ≃ₜ LowerCoordinates n k where
  toFun := coordinateForward (n:=n) (k:=k) C D hD s
  invFun := coordinateBackward (n:=n) (k:=k) C D hD s
  left_inv := coordinateBackward_forward C D hD s
  right_inv := coordinateForward_backward C D hD s
  continuous_toFun := (continuous_coordinateForward (n:=n) (k:=k) C D hD).curry_right (x:=s)
  continuous_invFun := (continuous_coordinateBackward (n:=n) (k:=k) C D hD).curry_right (x:=s)

@[simp] theorem coordinateForward_depth (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) : (coordinateForward C D hD s q).2.2=q.2.2 := rfl
@[simp] theorem coordinateForward_unit (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) : (coordinateForward C D hD s q).1=q.1 := rfl

@[simp] theorem coordinateForward_zero (C : Config) (D : ℝ) (hD : 0<D)
    (q : LowerCoordinates n k) : coordinateForward C D hD 0 q=q := by
  simp [coordinateForward]

theorem coordinateForward_deep_fixed (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) (hq : D≤(q.2.2:ℝ)) :
    coordinateForward C D hD s q=q := by
  simp [coordinateForward,depthTime_deep D hD s _ hq]

theorem coordinateForward_outer_fixed (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) (hq : C.outer^2≤energy q.2.1) :
    coordinateForward C D hD s q=q := by
  simp [coordinateForward,compactForward_fixed C _ _ hq]

theorem coordinateForward_end_iff (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) :
    (coordinateForward C D hD s q).2.1.2=0 ↔ q.2.1.2=0 :=
  compactForward_boundary_iff C _ _

theorem coordinateForward_front_raw (C : Config) (D : ℝ) (hD : 0<D)
    (s : unitInterval) (q : LowerCoordinates n k) (hd : q.2.2=0)
    (hr : q.2.1∈rectangle C.r₀ C.h) :
    coordinateForward C D hD s q=
      (q.1,(forward C.r₀ C.h C.r₁ s q.2.1,q.2.2)) := by
  unfold coordinateForward
  rw [hd,depthTime_front,compactForward_eq_raw_on_rectangle C s q.2.1 hr]

end Poincare4D.CompactLowerNormalExtension
