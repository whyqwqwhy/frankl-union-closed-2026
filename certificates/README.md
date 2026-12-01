# Reproducing the certificates

Run `python certificates/verify_all_fast.py` from the repository root with Python 3.10 or later. It uses the standard library and enforces a 15-second timeout per check. The suite covers the exact Steiner witnesses, co-singleton sharpness, 834 hypertree cases, 231 girth cases, five height-six local models, and the stated finite counterexamples. It also checks the archived SAT records for complete shard coverage and the reported UNSAT status.

## Exact SAT reruns

Install `python-sat` with CaDiCaL195 support and `numpy`, then run from the repository root.

```sh
python -m pip install python-sat numpy
python certificates/wave11c_sat_ji7_unconditional_cert.py
python certificates/wave13e_sat_ji8_47to64.py
python certificates/wave13d_sat_ji8_65to128.py
```

The scripts build the SAT encodings and write new JSON records under `runs/`. The archived records in this directory report 32, 18, and 64 UNSAT results respectively. The fast suite checks the solver-run metadata. Fresh UNSAT results require running CaDiCaL195, and the hard shards may take several minutes. The lattice embeds into the Boolean lattice on its join-irreducibles by taking the join-irreducibles below each element, so eight join-irreducibles give at most 256 lattice elements. For sizes 129–256, any meet-irreducible in a counterexample would need more than 64 elements below it. Its Boolean support would therefore have size seven. Meet-irreducibles generate the lattice by intersection, which would then be Boolean.

## Exact design checks and optional probes

- [Wave 17e](wave17e_s2kn_exact_rational_cert.py) verifies eight fixed dual witnesses for $S(2,4,n)$, 78 exact averaging cases, and an exact rational Chernoff tail starting at $n=517$. The finite and analytic ranges overlap. Its full entry point also runs exploratory probes.
- [Wave 21g](wave21g_private_point_johnson_s25.py) verifies the small parameters $n=21,25,41,45$ via exact missing-layer bounds. The $n=45$ witness uses one row with multiplier 1. The full entry point recomputes LP candidates with HiGHS and evaluates the rational bounds.
- [Wave 18e](wave18e_close_all_s25n_s26n.py) probes $S(2,5,n)$ and $S(2,6,n)$ with floating-point bounds and LP search. The campaign report lists the $S(2,5,n)$ large-parameter range beginning at 201. The bundled fast suite certifies the four small values, and the finite wave 18e probe does not establish the whole tail. The project lists the open admissible values as $61,65,81,85,101,105,121,125,141,145,161,165,181,185$.

Use `python -m pip install highspy numpy scipy` for the optional LP and Euclidean exploration routines. Their numerical and search outputs should be interpreted within the tested ranges.
