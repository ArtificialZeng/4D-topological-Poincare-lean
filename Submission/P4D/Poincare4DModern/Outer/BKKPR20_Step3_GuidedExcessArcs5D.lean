import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_Interface5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ExcessPairPartition5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite-incident Whitney arcs on the embedded Step 2 sphere families.
The stereographic strip construction is performed on each finite incident
fiber, simultaneously avoiding the designated diagonal and geometric dual.
The physical arcs are on the original spheres, not abstract new sheets. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-- Smooth parameter-plane charts and disjoint strips for a locally finite
pairing on the sphere fibers. -/
structure Step3SphereArcStrips5D {ι χ : Type}
    (pair : χ → ι) (x : χ → Bool → SphereS2)
    (Bad : ι → Set SphereS2) where
  north : ι → SphereS2
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i
  map : ι → Euc 2 ≃ₜ Euc 2
  map_cd : ∀ i, ContDiff ℝ ∞ (map i)
  map_inv_cd : ∀ i, ContDiff ℝ ∞ (map i).symm
  height : χ → ℝ
  margin : ι → ℝ
  margin_pos : ∀ i, 0 < margin i
  endpoint : ∀ k b, sphereReflectTo (north (pair k)) (sphereS2HemispherePlus
    (radius (pair k) • map (pair k) (WithLp.toLp 2
      ![(if b then (1 / 4 : ℝ) else -(1 / 4)), height k]))) = (x k b).1
  rect_avoid : ∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + margin (pair k) →
    |u 1 - height k| ≤ margin (pair k) →
    (⟨sphereReflectTo (north (pair k))
      (sphereS2HemispherePlus (radius (pair k) • map (pair k) u)),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉ Bad (pair k)
  separate : ∀ k l, k ≠ l → pair k = pair l →
    2 * margin (pair k) < |height k - height l|

theorem exists_step3_sphereArcStrips_4d {ι χ : Type}
    (pair : χ → ι) (x : χ → Bool → SphereS2) (Bad : ι → Set SphereS2)
    (hfin : ∀ i, {k : χ | pair k = i}.Finite)
    (hinj : Function.Injective (fun q : χ × Bool => (pair q.1, x q.1 q.2)))
    (havoid : ∀ k b, x k b ∉ Bad (pair k))
    (hBad : ∀ i, (Bad i).Finite) :
    Nonempty (Step3SphereArcStrips5D pair x Bad) := by
  classical
  have hs (i : ι) :
      ∃ (north : SphereS2) (R : ℝ) (Ψ : Euc 2 ≃ₜ Euc 2)
        (y : {k : χ // pair k = i} → ℝ) (d : ℝ),
        0 < R ∧ 0 < d ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
        (∀ k b, sphereReflectTo north (sphereS2HemispherePlus
          (R • Ψ (WithLp.toLp 2 ![(if b then (1 / 4 : ℝ) else -(1 / 4)), y k]))) =
          (x k.1 b).1) ∧
        (∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + d → |u 1 - y k| ≤ d →
          (⟨sphereReflectTo north (sphereS2HemispherePlus (R • Ψ u)),
            sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ :
            SphereS2) ∉ Bad i) ∧
        (∀ k l, k ≠ l → 2 * d < |y k - y l|) := by
    letI : Finite {k : χ // pair k = i} := (hfin i).to_subtype
    letI : Fintype {k : χ // pair k = i} := Fintype.ofFinite _
    let m := Fintype.card {k : χ // pair k = i}
    let e : Fin m ≃ {k : χ // pair k = i} := (Fintype.equivFin _).symm
    let a : Fin m → SphereS2 := fun k => x (e k).1 false
    let b : Fin m → SphereS2 := fun k => x (e k).1 true
    have htag (k l : Fin m) (s t : Bool)
        (h : x (e k).1 s = x (e l).1 t) : k = l ∧ s = t := by
      have he : ((e k).1, s) = ((e l).1, t) :=
        hinj (Prod.ext ((e k).2.trans (e l).2.symm) h)
      exact ⟨e.injective (Subtype.ext (congrArg Prod.fst he)), congrArg Prod.snd he⟩
    obtain ⟨n,R,Ψ,y,d,hR,hd,hcd,hcd',_,ha,hb,hrect,hsep⟩ :=
      exists_pairwiseDisjoint_arcs_in_sphereS2 a b (hBad i)
        (fun k => (e k).2 ▸ havoid (e k).1 false)
        (fun k => (e k).2 ▸ havoid (e k).1 true)
        (fun k l h => (htag k l false false h).1)
        (fun k l h => (htag k l true true h).1)
        (fun k l h => Bool.false_ne_true (htag k l false true h).2)
    refine ⟨n,R,Ψ,y ∘ e.symm,d,hR,hd,hcd,hcd',?_,?_,?_⟩
    · intro k t
      have he := e.apply_symm_apply k
      cases t
      · simpa only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, a, he] using ha (e.symm k)
      · simpa only [Function.comp_apply, ↓reduceIte, b, he] using hb (e.symm k)
    · intro k u h0 h1
      exact hrect (e.symm k) u h0 h1
    · intro k l h
      exact hsep (e.symm k) (e.symm l) (fun he => h (e.symm.injective he))
  choose n R Ψ y d hR hd hcd hcd' he hrect hsep using hs
  let height : χ → ℝ := fun k => y (pair k) ⟨k, rfl⟩
  refine ⟨{ north := n
            radius := R
            radius_pos := hR
            map := Ψ
            map_cd := hcd
            map_inv_cd := hcd'
            height := height
            margin := d
            margin_pos := hd
            endpoint := fun k b => he (pair k) ⟨k,rfl⟩ b
            rect_avoid := fun k u => hrect (pair k) ⟨k,rfl⟩ u
            separate := ?_ }⟩
  intro k l hne hkl
  have hheight : ∀ i l (h : pair l = i), height l = y i ⟨l,h⟩ := by
    intro i l h
    subst i
    rfl
  have hh := hheight (pair k) l hkl.symm
  rw [hh]
  exact hsep (pair k) ⟨k,rfl⟩ ⟨l,hkl.symm⟩ (fun h => hne (congrArg Subtype.val h))

namespace Step3SphereArcStrips5D
variable {ι χ : Type} {pair : χ → ι} {x : χ → Bool → SphereS2}
    {Bad : ι → Set SphereS2}
    (T : Step3SphereArcStrips5D pair x Bad)

/-- Reflected stereographic map of a selected sphere's coordinate plane. -/
def chartParam (i : ι) (u : Euc 2) : SphereS2 :=
   ⟨sphereReflectTo (T.north i) (sphereS2HemispherePlus (T.radius i • T.map i u)),
    sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩

lemma chartParam_continuous (i : ι) : Continuous (T.chartParam i) :=
  ((contDiff_sphereReflectTo (T.north i)).continuous.comp
    (contDiff_sphereS2HemispherePlus.continuous.comp ((T.map i).continuous.const_smul
      (T.radius i)))).subtype_mk _

lemma chartParam_injective (i : ι) : Function.Injective (T.chartParam i) := by
  intro u v h
  have hh := congrArg (fun w : SphereS2 => sphereReflectTo (T.north i) w.1) h
  change sphereReflectTo (T.north i)
    (sphereReflectTo (T.north i) (sphereS2HemispherePlus (T.radius i • T.map i u))) =
    sphereReflectTo (T.north i)
    (sphereReflectTo (T.north i) (sphereS2HemispherePlus (T.radius i • T.map i v))) at hh
  rw [sphereReflectTo_involutive,sphereReflectTo_involutive] at hh
  exact (T.map i).injective (smul_right_injective (Euc 2) (T.radius_pos i).ne'
    (sphereS2HemispherePlus_injective hh))

def arcPt (k : χ) (s : ℝ) : SphereS2 :=
  T.chartParam (pair k) (WithLp.toLp 2 ![s / 4, T.height k])

def arcImage (k : χ) : Set SphereS2 := T.arcPt k '' Set.Icc (-1 : ℝ) 1

lemma arcPt_continuous (k : χ) : Continuous (T.arcPt k) := by
  apply (T.chartParam_continuous _).comp
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_id.div_const _
    · exact continuous_const)

lemma arcPt_injective (k : χ) : Function.Injective (T.arcPt k) := by
  intro s t h
  have he := T.chartParam_injective (pair k) h
  have h0 := congrArg (fun u : Euc 2 => u 0) he
  change s / 4 = t / 4 at h0
  linarith

lemma arcImage_compact (k : χ) : IsCompact (T.arcImage k) :=
  isCompact_Icc.image (T.arcPt_continuous k)

lemma arcPt_endpoint (k : χ) (b : Bool) :
    T.arcPt k (if b then 1 else -1) = x k b := by
  apply Subtype.ext
  cases b
  · simpa [arcPt, chartParam, neg_div] using T.endpoint k false
  · simpa [arcPt, chartParam] using T.endpoint k true

lemma endpoint_mem_arcImage (k : χ) (b : Bool) : x k b ∈ T.arcImage k := by
  refine ⟨if b then 1 else -1, ?_, T.arcPt_endpoint k b⟩
  cases b <;> norm_num

lemma arcImage_avoid (k : χ) : Disjoint (T.arcImage k) (Bad (pair k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩
  apply T.rect_avoid k
  · change |s / 4| ≤ 1 / 4 + T.margin (pair k)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h : |s| ≤ 1 := abs_le.mpr hs
    linarith [T.margin_pos (pair k)]
  · change |T.height k - T.height k| ≤ T.margin (pair k)
    rw [sub_self,abs_zero]
    exact (T.margin_pos _).le

lemma arcImage_disjoint {k l : χ} (hkl : k ≠ l) (hpair : pair k = pair l) :
    Disjoint (T.arcImage k) (T.arcImage l) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s,_,rfl⟩ ⟨t,_,he⟩
  have hh : T.chartParam (pair k) (WithLp.toLp 2 ![s / 4,T.height k]) =
      T.chartParam (pair k) (WithLp.toLp 2 ![t / 4,T.height l]) := by
    unfold arcPt at he
    rw [← hpair] at he
    exact he.symm
  have hcoords := T.chartParam_injective (pair k) hh
  have h1 := congrArg (fun u : Euc 2 => u 1) hcoords
  change T.height k = T.height l at h1
  have hsep := T.separate k l hkl hpair
  rw [h1,sub_self,abs_zero] at hsep
  linarith [T.margin_pos (pair k)]

lemma arcPt_eq_other_endpoint {k l : χ} (hpair : pair k = pair l) (s : ℝ)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (b : Bool) (h : T.arcPt k s = x l b) :
    k = l ∧ s = (if b then 1 else -1) := by
  have hkl : k = l := by
    by_contra hne
    exact Set.disjoint_left.mp (T.arcImage_disjoint hne hpair) ⟨s,hs,rfl⟩
      (h.symm ▸ T.endpoint_mem_arcImage l b)
  subst l
  exact ⟨rfl, T.arcPt_injective k (h.trans (T.arcPt_endpoint k b).symm)⟩

end Step3SphereArcStrips5D

#print axioms exists_step3_sphereArcStrips_4d
#print axioms Step3SphereArcStrips5D.arcImage_disjoint
#print axioms Step3SphereArcStrips5D.arcPt_eq_other_endpoint

end Poincare4DModern.Outer
