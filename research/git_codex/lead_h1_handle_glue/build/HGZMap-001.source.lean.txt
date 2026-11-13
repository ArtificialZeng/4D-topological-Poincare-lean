import HGCocoreSurj

/-! Dimension bookkeeping for the k=1,2 cocore parametrizations. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

def hg_zMap (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) (r : ℝ) : CD k → Disk (5-k) := by
  by_cases h : k = 1
  · subst k
    exact hg_cubeMap r
  · have hk : k = 2 := by omega
    subst k
    exact hg_cubeMap r

lemma hg_zMap_continuous (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (hg_zMap k h1 h2 r) := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · simpa [hg_zMap] using hg_cubeMap_continuous (n := 3) hr
  · simpa [hg_zMap] using hg_cubeMap_continuous (n := 2) hr

lemma hg_zMap_norm (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) {r : ℝ} (hr : 0 ≤ r) (q : CD k) :
    ‖hg_zMap k h1 h2 r q‖ = r * min 1 ‖q‖ := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · simpa [hg_zMap] using hg_cubeMap_norm (n := 3) hr q
  · simpa [hg_zMap] using hg_cubeMap_norm (n := 2) hr q

lemma hg_zMap_injOn (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) {r : ℝ} (hr : 0 < r) :
    InjOn (hg_zMap k h1 h2 r) (closedBall 0 1) := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · simpa [hg_zMap] using hg_cubeMap_injOn (n := 3) hr
  · simpa [hg_zMap] using hg_cubeMap_injOn (n := 2) hr

lemma hg_zMap_surj (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) {r : ℝ} (hr : 0 < r) :
    closedBall (0 : Disk (5-k)) r ⊆ hg_zMap k h1 h2 r '' closedBall 0 1 := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · simpa [hg_zMap] using hg_cubeMap_surj (n := 3) hr
  · simpa [hg_zMap] using hg_cubeMap_surj (n := 2) hr

lemma hg_zMap_fc_zero_iff (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) {r : ℝ} (hr : 0 < r) (q : CD k) :
    fc (hg_zMap k h1 h2 r q) = 0 ↔ q.2 = 0 := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · simpa [hg_zMap] using hg_cubeMap_fc_zero_iff (n := 3) hr q
  · simpa [hg_zMap] using hg_cubeMap_fc_zero_iff (n := 2) hr q

lemma hg_zMap_fc_nonneg_iff (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) {r : ℝ} (hr : 0 < r) (q : CD k) :
    0 ≤ fc (hg_zMap k h1 h2 r q) ↔ 0 ≤ q.2 := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · simpa [hg_zMap] using hg_cubeMap_fc_nonneg_iff (n := 3) hr q
  · simpa [hg_zMap] using hg_cubeMap_fc_nonneg_iff (n := 2) hr q

end Poincare4D.H1.Handle
