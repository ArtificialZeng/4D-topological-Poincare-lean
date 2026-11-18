import ActualFirstSuccessorSpineTerminal
import Poincare4D.JointRetracing
import Mathlib.Topology.CompactOpen

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
open FiniteBranchingPlumbingTower (LevelTree Vertex)

section General
variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X]

private def timeCurry (F : C(I × X,X)) : C(X,C(I,X)) :=
  (F.comp ⟨Prod.swap,continuous_swap⟩).curry

/-- Extend once into the compact-open path space. The two endpoint tracks
correct any motion that the extension introduces at times zero and one. -/
theorem strongRetractionRange_of_HEP (j : C(A,X)) (hj : GraphTipHEP j)
    (e : A ≃ₕ X) (he : e.toFun = j) :
    Nonempty (StrongDeformationRetract (range j)) := by
  have hleft : (e.invFun.comp j).Homotopic (ContinuousMap.id A) := by
    rw [← he]
    exact e.left_inv
  obtain ⟨L⟩ := hleft
  obtain ⟨E,hE₀,hE⟩ := hj e.invFun L.toContinuousMap (fun a => L.apply_zero a)
  let r : C(X,A) := E.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hr (a : A) : r (j a) = a := (hE 1 a).trans (L.apply_one a)
  let Q : e.invFun.Homotopy r := ⟨E,hE₀,fun _ => rfl⟩
  let f := j.comp r
  have hh : (ContinuousMap.id X).Homotopic (j.comp e.invFun) := by
    rw [← he]
    exact e.right_inv.symm
  obtain ⟨H₀⟩ := hh
  let H : (ContinuousMap.id X).Homotopy f :=
    H₀.trans ((ContinuousMap.Homotopy.refl j).comp Q)
  have hf (a : A) : f (j a) = j a := congrArg j (hr a)
  let hJ : (ContinuousMap.id X).comp j = j := ContinuousMap.ext fun _ => rfl
  let hF : f.comp j = j := ContinuousMap.ext hf
  let P : j.Homotopy j := (H.compContinuousMap j).cast hJ hF
  let K : f.Homotopy f :=
    (H.compContinuousMap f).cast (ContinuousMap.ext fun _ => rfl)
      (ContinuousMap.ext fun x => hf (r x))
  let G : (ContinuousMap.id X).Homotopy f :=
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id X)).trans H).trans K.symm
  let R := JointRetracing.cancellation (ContinuousMap.Homotopy.refl j) P
  have hG (t : I) (a : A) : G (t,j a) =
      (((ContinuousMap.Homotopy.refl j).trans P).trans P.symm) (t,a) := by
    unfold G
    rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · let u : I := ⟨2*(t:ℝ),mul_nonneg (by norm_num) t.2.1,by
        change (t:ℝ) ≤ 1/2 at h
        linarith⟩
      change ((ContinuousMap.Homotopy.refl (ContinuousMap.id X)).trans H)
        (u,j a) = ((ContinuousMap.Homotopy.refl j).trans P) (u,a)
      rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
      split_ifs <;> rfl
    · rw [ContinuousMap.Homotopy.symm_apply,ContinuousMap.Homotopy.symm_apply]
      change H (_, f (j a)) = H (_, j a)
      rw [hf]
  let C : C(I × A,C(I,X)) :=
    (⟨fun p : (I × A) × I => R (p.1.1,(p.2,p.1.2)),
      R.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))⟩ :
        C((I × A) × I,X)).curry
  have hC₀ (a : A) : C (0,a) = timeCurry G.toContinuousMap (j a) := by
    ext t
    exact (R.toHomotopy.apply_zero (t,a)).trans (hG t a).symm
  obtain ⟨M,hM₀,hM⟩ := hj (timeCurry G.toContinuousMap) C hC₀
  let N : C((I × X) × I,X) := M.uncurry
  let F₀ : C(X,X) := N.comp ⟨fun x => ((1,x),0),
    (continuous_const.prodMk continuous_id).prodMk continuous_const⟩
  let F₁ : C(X,X) := N.comp ⟨fun x => ((1,x),1),
    (continuous_const.prodMk continuous_id).prodMk continuous_const⟩
  have hMstart (t : I) (x : X) : N ((0,x),t) = G (t,x) := by
    change M (0,x) t = G (t,x)
    rw [hM₀]
    rfl
  have hMon (u t : I) (a : A) : N ((u,j a),t) = R (u,(t,a)) := by
    change M (u,j a) t = R (u,(t,a))
    rw [hM]
    rfl
  let L₀ : (ContinuousMap.id X).Homotopy F₀ :=
    ⟨N.comp ⟨fun p => (p,0),continuous_id.prodMk continuous_const⟩,
      fun x => (hMstart 0 x).trans (G.apply_zero x),fun _ => rfl⟩
  let L₁ : f.Homotopy F₁ :=
    ⟨N.comp ⟨fun p => (p,1),continuous_id.prodMk continuous_const⟩,
      fun x => (hMstart 1 x).trans (G.apply_one x),fun _ => rfl⟩
  let D : F₀.Homotopy F₁ :=
    ⟨N.comp ⟨fun p => ((1,p.2),p.1),
      (continuous_const.prodMk continuous_snd).prodMk continuous_fst⟩,fun _ => rfl,fun _ => rfl⟩
  have hL₀ (t : I) (a : A) : L₀ (t,j a) = j a :=
    (hMon t 0 a).trans (JointRetracing.cancellation_zero (ContinuousMap.Homotopy.refl j) P t a)
  have hL₁ (t : I) (a : A) : L₁ (t,j a) = j a :=
    (hMon t 1 a).trans (JointRetracing.cancellation_one (ContinuousMap.Homotopy.refl j) P t a)
  have hD (t : I) (a : A) : D (t,j a) = j a :=
    (hMon 1 t a).trans (R.toHomotopy.apply_one (t,a))
  let S : (ContinuousMap.id X).Homotopy f := (L₀.trans D).trans L₁.symm
  have hS (t : I) (a : A) : S (t,j a) = j a := by
    unfold S
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact hL₀ _ _
      · exact hD _ _
    · exact hL₁ _ _
  let ret : C(X,range j) := ⟨fun x => ⟨f x,r x,rfl⟩,f.continuous.subtype_mk _⟩
  refine ⟨{ retraction := ret, homotopy := { toHomotopy := S, prop' := ?_ }}⟩
  intro t x hx
  obtain ⟨a,rfl⟩ := hx
  exact hS t a

end General

variable (T : LevelTree) (v : Vertex T 6)

def FirstSuccessorSpineHEP : Prop := GraphTipHEP (firstSuccessorComplexMap T v)

theorem firstSuccessorSpine_strongDeformationRetract_of_HEP
    (h : FirstSuccessorSpineHEP T v) :
    Nonempty (StrongDeformationRetract (range (firstSuccessorComplexMap T v))) := by
  obtain ⟨e,he⟩ := firstSuccessorSpineEquivalence T v
  exact strongRetractionRange_of_HEP (firstSuccessorComplexMap T v) h e he

end Poincare4D.ActualMitosis
