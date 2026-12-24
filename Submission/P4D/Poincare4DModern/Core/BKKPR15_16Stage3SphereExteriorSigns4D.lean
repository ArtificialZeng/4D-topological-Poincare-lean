import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MovingSphereGGBookkeeping4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual external sphere charts use standard oriented stereographic
coordinates. Even when a small source patch crosses the equator, its
intersection sign agrees with the adapted local chart at each actual hit. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
 [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

def p1aSphereChartSource (u : SphereS2) (q : Euc 2) : SphereS2 :=
  ⟨sphereLocalParam4D u q,by
    unfold sphereLocalParam4D
    split_ifs
    · exact sphereS2HemispherePlus_mem_sphere _
    · exact sphereS2HemisphereMinusOriented_mem_sphere _⟩

lemma p1aSphereChartSource_injective (u : SphereS2) :
    Function.Injective (p1aSphereChartSource u) := by
  intro x y h
  have hxy := congrArg Subtype.val h
  change sphereLocalParam4D u x = sphereLocalParam4D u y at hxy
  unfold sphereLocalParam4D at hxy
  split_ifs at hxy
  · exact sphereS2HemispherePlus_injective hxy
  · have heq := congrArg (fun z : Euc 3 => (WithLp.toLp 2 ![z 0 / (1-z 2),-(z 1 / (1-z 2))] : Euc 2)) hxy
    have he (p : Euc 2) : (WithLp.toLp 2 ![(sphereS2HemisphereMinusOriented p) 0 /
        (1-(sphereS2HemisphereMinusOriented p) 2),
        -((sphereS2HemisphereMinusOriented p) 1 / (1-(sphereS2HemisphereMinusOriented p) 2))] : Euc 2) = p :=
      sphereUMinus_sphereS2HemisphereMinusOriented p
    simpa only [he] using heq

lemma p1aSphereChartSource_core (G : CInfFramedSphere M K) (u : SphereS2) (q : Euc 2) :
    sphereLocalCoreMap4D G u q = G.core (p1aSphereChartSource u q) :=
  G.extMap_eq (p1aSphereChartSource u q) ⟨0,mem_closedBall_self zero_le_one⟩

/-- Every external chart has the actual orientation at its hit, without
a sign error at the equator. -/
theorem p1a_sphere_exterior_chart_sign
    (orient : SmoothOrientation4D M) (G : CInfFramedSphere M K) (u : SphereS2)
    (α : Euc 2 → M) (x q : Euc 2)
    (hEq : α x = sphereLocalCoreMap4D G u q) :
    let v := p1aSphereChartSource u q
    manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G u) x q =
      manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G v) x (sphereLocalCoord4D v) := by
  let v := p1aSphereChartSource u q
  have hhit : α x = G.core v := hEq.trans (p1aSphereChartSource_core G u q)
  by_cases hu : 0 ≤ u.1 2
  · have hv : v.1 = sphereS2HemispherePlus q := by simp [v,p1aSphereChartSource,sphereLocalParam4D,hu]
    have hq : sphereUPlus v = q := by
      have e : v = ⟨sphereS2HemispherePlus q,sphereS2HemispherePlus_mem_sphere q⟩ := Subtype.ext hv
      rw [e]; exact sphereUPlus_sphereS2HemispherePlus q
    have hmap : sphereLocalCoreMap4D G u = (fun z : Euc 2 => G.extMap (sphereS2HemispherePlus z,0)) := by
      funext z; simp [sphereLocalCoreMap4D,sphereLocalParam4D,hu]
    by_cases hvz : 0 ≤ v.1 2
    · have hmap' : sphereLocalCoreMap4D G v = sphereLocalCoreMap4D G u := by
        funext z; simp [sphereLocalCoreMap4D,sphereLocalParam4D,hu,hvz]
      have hc : sphereLocalCoord4D v = q := by
        unfold sphereLocalCoord4D
        rw [if_pos hvz]; exact hq
      change _ = manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G v) x (sphereLocalCoord4D v)
      rw [hmap',hc]
    · have hmap' : sphereLocalCoreMap4D G v =
          (fun z : Euc 2 => G.extMap (sphereS2HemisphereMinusOriented z,0)) := by
        funext z; simp [sphereLocalCoreMap4D,sphereLocalParam4D,hvz]
      have hc : sphereLocalCoord4D v = sphereUMinus v := by unfold sphereLocalCoord4D; rw [if_neg hvz]; rfl
      have hvgt : -1 < v.1 2 := by rw [hv]; exact hemispherePlus_coord2_gt_neg_one q
      have h := manifoldTransverseSign4D_sphere_hemi_compat orient G α x v hhit
        (by linarith [lt_of_not_ge hvz]) hvgt
      change manifoldTransverseSign4D orient α
        (fun z => G.extMap (sphereS2HemispherePlus z,0)) x (sphereUPlus v) =
        manifoldTransverseSign4D orient α
          (fun z => G.extMap (sphereS2HemisphereMinusOriented z,0)) x (sphereUMinus v) at h
      change _ = manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G v) x (sphereLocalCoord4D v)
      rwa [hmap,hmap',hc,← hq]
  · have hv : v.1 = sphereS2HemisphereMinusOriented q := by simp [v,p1aSphereChartSource,sphereLocalParam4D,hu]
    have hq : sphereUMinus v = q := by
      have e : v = ⟨sphereS2HemisphereMinusOriented q,sphereS2HemisphereMinusOriented_mem_sphere q⟩ :=
        Subtype.ext hv
      rw [e]; exact sphereUMinus_sphereS2HemisphereMinusOriented q
    have hmap : sphereLocalCoreMap4D G u =
        (fun z : Euc 2 => G.extMap (sphereS2HemisphereMinusOriented z,0)) := by
      funext z; simp [sphereLocalCoreMap4D,sphereLocalParam4D,hu]
    by_cases hvz : 0 ≤ v.1 2
    · have hmap' : sphereLocalCoreMap4D G v =
          (fun z : Euc 2 => G.extMap (sphereS2HemispherePlus z,0)) := by
        funext z; simp [sphereLocalCoreMap4D,sphereLocalParam4D,hvz]
      have hc : sphereLocalCoord4D v = sphereUPlus v := by unfold sphereLocalCoord4D; rw [if_pos hvz]; rfl
      have hvlt : v.1 2 < 1 := by
        rw [hv]
        change (q 0 ^ 2 + (-q 1) ^ 2 - 1) / stereoDenom (WithLp.toLp 2 ![q 0,-q 1]) < 1
        apply (div_lt_iff₀ (stereoDenom_pos _)).2
        simp [stereoDenom]; ring_nf; norm_num
      have h := manifoldTransverseSign4D_sphere_hemi_compat orient G α x v hhit hvlt (by linarith)
      change manifoldTransverseSign4D orient α
        (fun z => G.extMap (sphereS2HemispherePlus z,0)) x (sphereUPlus v) =
        manifoldTransverseSign4D orient α
          (fun z => G.extMap (sphereS2HemisphereMinusOriented z,0)) x (sphereUMinus v) at h
      change _ = manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G v) x (sphereLocalCoord4D v)
      rw [hmap,hmap',hc,← hq]
      exact h.symm
    · have hmap' : sphereLocalCoreMap4D G v = sphereLocalCoreMap4D G u := by
        funext z; simp [sphereLocalCoreMap4D,sphereLocalParam4D,hu,hvz]
      have hc : sphereLocalCoord4D v = q := by
        unfold sphereLocalCoord4D; rw [if_neg hvz]; exact hq
      change _ = manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G v) x (sphereLocalCoord4D v)
      rw [hmap',hc]

end
#print axioms p1a_sphere_exterior_chart_sign
end Poincare4DModern.Core
