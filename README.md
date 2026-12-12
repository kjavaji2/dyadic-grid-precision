# Exact precision for origin recovery on a finite dyadic grid

[Karan Javaji](https://orcid.org/0009-0007-0694-5602) · 12 December 2026 · Preprint v1.0

[Read the five-page note](dyadic-grid.pdf) · [Main Lean statements](FiniteGrid.lean) · [Replay output](replay.txt)

A polynomial is known on a family of 2-adic balls, at a different precision on each valuation level. Which requests determine the value at zero? A descending recurrence gives the least degree of a difference that escapes detection. Below that degree it returns a compact interpolation certificate. The test can operate on the level description without enumerating the grid. The normalized optimal price is **6 − 4/u + O(1/u²)** uniformly in the positive integer degree multiplier, in the scaling of Theorem 2.

The single-level sum, general greedy selection and the leading constant have close antecedents. Sections 4 and 5 derive the overlap explicitly. The proposed contribution is the compressed calculation across levels and its finite analysis. This is a methods preprint. It has not been peer reviewed. No end-to-end SAT speedup or complexity separation follows.

## Try the precision test

Use Python 3.10 or later with assertions enabled. No third-party packages are needed for the checker or examples. Save one JSON object as `request.json` and run `python3 -B precision_oracle.py request.json`.

```json
{"test":"uniform","a":4,"degree":1984,"p":1,"reads":[2153,1077]}
```

The threshold is 1,985. The two interpolation counts are 1,409 and 576. Replace the reads with `[2152,1076]` to get a failure certificate of degree 1,983. The array starts at level zero and contains one entry per level. A zero entry means no bits. All remaining levels are unread.

- `{"test":"optimum","u":2,"M":64}` returns the exact normalized cost as a rational string. Here a = 2u and d = M(2L − 1).
- `{"test":"by_ball","a":1,"degree":1,"p":2,"reads":[0,0,0,3]}` runs the slower weighted greedy algorithm in Section 4. Supply an entry for each center from −L to L−1, where L = 2^a. A full level cannot be inferred from its largest request.

```sh
python3 -B verify_oracle.py | diff -u checks.json -
python3 -B example.py | diff -u example.json -
```

The first check compares 1,110 level schedules and 1,440 individual requests against separate elimination on Taylor coefficient matrices. It also checks 11,968 identities for the earlier tapered witness. The second uses the [deformation in the reference algorithm](https://github.com/openai/math/blob/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex#L163-L190). It uses a single packet with four wires, column copies (a,b,a,b), two literal tests and an equality constraint. Residues are computed in an unramified degree-four extension defined by z⁴ + z + 1. The [reference step](https://github.com/openai/math/blob/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex#L317-L325) requests d+1 evaluations per active center. The example counts scalar slots and checks exact answers. It does not measure the total cost of recursive contraction.

## Replay the proofs

Use the Lean 4.35.0 distribution with `lean`, `lake`, `leanexport` and `con-ron` on PATH. Prepare Mathlib at [56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). From a clean directory containing these files, one setup is

```sh
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && lake exe cache get Mathlib/Tactic/{Ring,Linarith,NormNum,Positivity,FieldSimp,LinearCombination}.lean Mathlib/LinearAlgebra/Lagrange.lean Mathlib/Data/Rat/Floor.lean Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/RingTheory/Valuation/Basic.lean)
bash replay.sh "$PWD/mathlib4"
```

Use Bash for the brace expansion. An existing prepared checkout works too. The script verifies the two output files, compiles the seven modules away from any previous build, prints axiom dependencies, exports the five named theorems with their dependencies and checks them again with con-ron in verified mode. It removes the temporary build after completion.

| Statement in PrecisionGrid | Role |
| --- | --- |
| sharp_threshold | The same counts give a minimum obstruction and allow recovery prefixes. |
| origin_threshold | Polynomial interpolation and failure over a valued field satisfying Nodes. |
| finite_correction | Uniform finite bounds for the optimal count schedule. |
| optimum_on_grid | Transfers the optimal price and bounds to the lifted-value model. |
| sparse_reads | A successful schedule admits d+1 evaluation points in total. |

`Grid` feeds both `Counts → Interpolation` and `Correction → Threshold → Asymptotic`. The two lines meet in `FiniteGrid`. All five exports use only propext, Classical.choice and Quot.sound. The 14,027 declarations in the log include library dependencies.

The abstract model specifies the valuation of point ratios and the existence of elements of each integer valuation. The concrete point construction, coefficient-data interpretation, dense comparison, complexity accounting and expansion beyond the finite inequality are written arguments. The Python programs are executable examples and checks. They are outside the Lean proof.

## Attribution and reuse

Karan Javaji, *Exact precision for origin recovery on a finite dyadic grid*, version 1.0, 2026. The note, including its text and equations in `paper.py`, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original software and proofs are under [MIT](LICENSE). Third-party dependencies retain their own terms. The PDF can be rebuilt with Python, ReportLab and Matplotlib using `python3 paper.py`. AI tools assisted the mathematical work, code, proofs and writing.
