# Exploratory numerical evidence (not a proof certificate)

The original phase_scan.py/JSON is preserved unchanged as historical exploratory input. Its profile amplitude was epsilon/4 and its transition width epsilon. The early handoff's claim that its slope budget was <=1/4 was incorrect: the nominal maximum derivative is 1/2 (the smooth transition has midpoint derivative 2).

The corrected phase_scan_admissible.py uses transition width 2*epsilon, giving nominal maximum slope 1/4. Its 144000 samples cover both signs, both ports, eta=1/128,1/1024,1e-5, and epsilon=eta/16. It found no recovered-phase crossing of eta. Floating point inverse iteration and boundary cancellation are not rigorous certificates. The Lean proof uses the exact IsProfile hypotheses and none of these numerical values or inverse iterates. Corrected files are bound by DELIVERY.sha256; historical input files remain bound by INPUTS.sha256.
