# Independent semantic review — actual cylinder quotient

Reviewed all 8 complete frozen source bodies, 1326 lines in total, including every private helper. Main source `CylinderQuotient.lean` has SHA `e3e3835813b87084a4c55e93ca0aec990592d15fa84ca8dc25b616a4b954a823`. No author/canonical/reference source was edited. No mathematical blocker or source repair request was found.

## Native quotient, independently defined

`PeriodCircle` (line15) is literally native `AddCircle (8:ℝ)`. `circleProjection` (line20) is the original native additive quotient on height, times the unchanged X coordinate. Its exact fibre theorem (line24) is derived from native AddCircle subtraction / `coe_eq_zero_iff`, not a relation defined from the desired h₂ map.

`shortCircleProjection` is the actual closed interval [-4,4] projection. Surjectivity (line43) uses the native image-of-Icc theorem for one complete period. Its properness follows from compact interval source and native Hausdorff circle target. Taking products with id_X and id_P preserves properness, so `totalShortProjection` is continuous, closed and surjective, hence quotient (lines58–70). This is a genuine proof for arbitrary topological P and X at this stage; no incorrect unrestricted product-of-quotient-maps assertion is used, and compactness of P is not required.

`shortProjection_eq_iff` (line73) proves that **this native source quotient** identifies precisely equal points and the full two endpoint faces with the same X parameter. Its use of the orbit helper is instantiated with the literal original interval inclusion, not h₂. The top/bottom comparisons cover whole X faces.

## Actual h₂ fibres are separately proved

The actual h₂ is `cylinderPasted`, defined in `CylinderPasting.lean:151` by the real compact-image conjugation, its exact domain and the explicit stretch. In `CylinderPasting:354`, `cylinderPasted_orbit_iff` proves its actual period-eight fibres from the original h only:

- original joint continuity and per-parameter injectivity;
- original interior-image openness;
- original height error ≤δ with 0<δ≤1/72;
- actual independently proved injectivity of pasted h₂;
- actual entire upper/lower collar formulas;
- actual height error of h₂ ≤3δ≤1/24.

The helper `CylinderOrbitFibers` proves the classification without topology or quotient assumptions. The height bound confines the possible integral shift to -1,0,1. Shift0 uses actual h₂ injectivity. Shifts±1 force top/bottom height faces by the actual upper/lower collar formulas and original h injectivity; conversely those two entire faces really differ by8 and have the same normal output. This is not merely a one-basepoint seam check.

Only **after** these independent theorems does `CylinderQuotient:96` combine native circle fibres, actual h₂ fibres and the actual source seam to obtain `cylinderPasted_projection_eq_iff`. The `FactorsThrough` proof (line122) is derived from this already-proved mathematical relation. No desired h₂ kernel is used as its definition, and the kernel lemma alone is not being mistaken for a proof of actual fibre compatibility.

## Genuine descent and retained parameter

`projectedCylinderPasted` (line109) is jointly continuous in P and the entire closed short cylinder: it is literally native circleProjection composed with actual h₂ and actual short→long inclusion. The continuity of h₂ is produced from the real parameter-dependent frontier calculation, not assumed.

`cylinderDescended` (line136) is the continuous-map lift along the independently proved **actual** quotient `totalShortProjection`. `cylinderDescended_on_cylinder` (line146) retains its value on every parameter and every point of the whole closed cylinder. `injective_cylinderDescended` (line158) chooses actual short representatives by surjectivity, uses the full-cylinder value formula and the proved fibre equivalence, then returns equality in the actual circle×X. The output is a single jointly continuous family, not a collection of maps selected separately for each parameter.

## Read-through of the seven predecessors

1. `CompactEmbeddingFamily` (60 lines): total compact-source family map `(p,x)↦(p,f(p,x))` is genuinely proper/closed and injective even if P is noncompact; the actual inverse is defined only on its true range. P and target are T2 where used. No inverse extension outside the image is assumed.
2. `ParametricConjugation` (151): inside conjugation maps inside the same actual family image; outside is identity. The relative frontier fixed-point premise gives honest continuity across the seam. The four inside/outside cases prove total injectivity without assuming the conjugation is onto. In this generic predecessor the frontier condition is explicitly a hypothesis; the actual cylinder later supplies it.
3. `CylinderImageStrip` (113): compactness makes the range closed, original interior-image openness makes its intersection with the central strip open, connectedness of X makes the strip preconnected, and an actual central image point gives nonemptiness. Thus whole central strip coverage is proved. The openness assumption is about the **original** h, is explicitly retained, and must still be provided by its intended geometric consumer.
4. `CylinderStretch` (248): genuine piecewise affine forward/backward homeomorphism with breakpoints -11/3,13/3,14/3; endpoint and overlap arithmetic checked. Composition order `barOmega=lambda∘omega⁻¹∘lambda⁻¹` and `B=barOmega∘lambda⁻¹` correctly retains the second inverse translation. Its compact-cylinder self-map is injective but not asserted onto that entire source interval.
5. `CylinderStretchControl` (48): actual stretch is expressed by max/min of affine maps with slopes bounded by1; native Lipschitz max/min produces the global height Lipschitz constant1, including both breakpoints.
6. `CylinderOrbitFibers` (124): actual definitions of short/long/raise/top/bottom, full forward and reverse orbit implication, integer±1 endpoint forcing as above.
7. `CylinderPasting` (411): the actual transformed domain is B applied to the shifted total image. Geometric low and central regions make a frontier point's source inverse height≥14/3, where cylinderW is actually fixed; this discharges the generic relative-frontier condition. Joint h₂ continuity, cross-seam injectivity, original upper collar, shifted-original lower collar, ≤3δ height error and exact periodic fibres all follow from actual definitions. The included literal cylinder inclusion satisfies the original assumptions at δ=1/100, so the hypothesis interface has a concrete nonempty model.

## Accurate limits

The final actual h₂ conclusions assume P T2, X compact connected Hausdorff, original h jointly continuous and per-parameter injective, original source-interior image open, and a uniform **height-only** bound 0<δ≤1/72. They do not establish these geometric assumptions for every original Edwards–Kirby application. P need not be compact. The descended map is jointly continuous and injective for each p; **surjectivity, an ambient homeomorphism, inverse continuity in p, full periodization support/relative controls and the Edwards–Kirby deformation theorem are not claimed**. This review does not upgrade the quotient construction to those missing endpoints.

The author manifest status/scope strings retained an older pending / StretchControl label. This is metadata staleness, not a proof defect: the actual final author verification is pass=true, identifies all 8 source builds and all compiled declarations, and its main SHA matches the frozen file. The independent runner uses the exact current frozen manifest and performs its own fresh builds/census; it does not treat those stale labels as mathematical evidence.
