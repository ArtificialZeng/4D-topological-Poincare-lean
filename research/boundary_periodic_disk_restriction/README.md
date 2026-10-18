# Actual complex closed-disk restriction consumer

`BoundaryPeriodicDiskRestriction.lean` constructs an actual open embedding from the transverse strip into the complex plane. Given proved local open inverses for the actual periodic family at every central-circle point, it derives a uniform open product embedding, chooses a positive complex closed disk inside the transverse coordinate image, and uses the actual inverse homeomorphism to construct the complete continuous disk family. Its domain is circle times an actual compact complex closed ball. Its closed embedding, exact central value equal to the actual periodic core, and open embedding on the entire disk interior are all proved.

Frozen SHA-256: `58f678676f38b7deffdaa968dd22b0697482cc1f03069b782c6937d9b276f179`. Actual Lean 4.35.0-rc3 build: 3443 jobs, zero warnings; 6/6 public declarations checked with only `Classical.choice`, `Quot.sound`, and `propext`.

The theorem still explicitly takes the actual family's all-core local-inverse premise. The geometric seam verification is not hidden in a data structure or claimed proved by this consumer. No proper-space instance is supplied for the open transverse strip. This is not the original four-dimensional recognition theorem or a framing comparison.
