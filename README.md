# Rado numbers for x + by = bz

Two papers use this repository.

- [On Rado Numbers for x + by = bz. Thresholds and the Limits of Finite Memory](https://doi.org/10.5281/zenodo.18957993) · [SSRN 6814341](https://ssrn.com/abstract=6814341)
- [Extending Rado Colorings by One Point. Distance Pairs and Compression in Lean 4](https://doi.org/10.5281/zenodo.20346816)

A solution can have repeated entries. For example, extending red, blue, red on the first three points with blue at 4 produces (4,2,4). The pair at distance two only explains why red fails. The full test also considers the other endpoint and a single old point.

## Reproduce the two papers

Run at the repository root with Python 3.10 or newer.

```sh
python3 src/check_extensions.py
python3 src/audit_extensions.py
```

The first command uses the standard library. It enumerates 16,362 triples on 243 points and 24,157 on 296 points. The two five-color certificates differ at position 243. The longer coloring gives a six-color witness on 890 points, checked against 219,484 triples. The same command checks the four-color example on 80 points, extension counts, the exceptional levels and the finite table. A table with 296 distinct keys demonstrates existence. The paper's sharp memory bounds allow an arbitrary finite palette.

The second command uses elan and the pinned Mathlib revision. In `lean4` run `lake exe cache get` to populate the dependency cache. Return to the repository root for the command above. It builds two named targets, checks 21 dependency reports and rejects missing, duplicate and unexpected reports. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Claim | File in lean4/RadoNumbers |
|---|---|
| Lifting to the end of the last incomplete block and iteration | LastBlock.lean |
| Exact endpoint test and failure of the all-color distance pair property in base two for every positive k | OnePoint.lean |
| Reduction to omitted colors under the prior upper bound and prefix compression | OmittedPairs.lean |

Earlier exploratory comments in DPLStructure.lean proposed a universal pair condition. The binary counterexample rules out that route. The definitions and conditional implications in the file remain useful. Full-interval compression and compression of the prefix are separate hypotheses. Historical solver modules contain additional axioms. The audit above tests only its listed declarations. In particular, the general threshold remains open.

## Earlier calculations


- SAT encoder for k-color instances of x + by = bz.
- R_4(3) = 81 Combined-G*-Tree SAT verification artifacts.
- Distance Pair Lemma slab: k=3, b=3..10 and k=4, b=3..5.
- Explicit R_5(3) > 296 witness and verifier. The exact value is not claimed.
- G* core and core-shrink artifacts.
- Lean 4 + Mathlib formalization and axiom audit.

## Attribution and current scope

The values R_4(3) = 81, R_4(4) = 256, and R_4(5) = 625 were
published by Chang, De Loera, and Wesley in
[Rado Numbers and SAT Computations (2022), Table 10](https://arxiv.org/abs/2210.03262).
Their equation a(x-y) = bz, with their b=1, gives this family's
values after a permutation of variables. The additional values 171 and 103
in main_results.json are also previously published values.

The [September 2026 v2.1 manuscript](https://doi.org/10.5281/zenodo.22654788)
already distinguishes these known values from this project's proofs and
independent verification artifacts. On 12 November 2026, the repository's
older NEW flags were synchronized with that attribution. Unresolved cells
are not labelled as new exact values. Numerical witnesses, solver artifacts,
and Lean source are unchanged by this metadata correction.

### Independent corroboration of pattern failure

The [axeyum report, Section C1](https://github.com/mjbommar/axeyum/blob/650b3bac4f7bcecf673f0fe1f54ef31fbe62b1be/docs/campaign-2026-08-13/agent-c-rado-akb2/RESULT.md)
records an independently found and checked five-colouring of `[243]` for
the equivalent equation `3(x-y) = z`. It therefore independently
corroborates the failure of the `b^k` value at `b=3, k=5`.

The report explicitly attributes this repository's stronger `R_5(3) > 296`
witness and treats its own `> 243` result as a weaker reproduction.
This corroboration concerns the pattern failure; it does not independently
verify the stronger 296-point bound, every artifact here, or the full
threshold conjecture.

### Acknowledgement

I thank the [axeyum project](https://github.com/mjbommar/axeyum/blob/650b3bac4f7bcecf673f0fe1f54ef31fbe62b1be/docs/campaign-2026-08-13/agent-c-rado-akb2/RESULT.md)
for identifying the stale novelty flags and explaining their correspondence
with the earlier table, and for documenting its independent corroboration
of the pattern failure while preserving the earlier attribution.

## Reproduce earlier SAT checks

```bash
pip install -r requirements.txt

python src/verify_R5_witness.py data/results/R5_witness_296.json
python src/verify_gstar_tree.py
python src/verify_dpl_paper_slab.py

cd lean4
lake env lean RadoNumbers/AxiomAudit.lean
```

The DPL slab includes the largest checked case b=5, k=4 and can take
substantial CPU time. The checked manifest is included at
`data/results/dpl_paper_slab_verification.json`.

## Key Files

```text
src/encoder.py
src/verify_gstar_tree.py
src/verify_dpl_paper_slab.py
src/verify_R5_witness.py
data/results/main_results.json
data/results/R5_witness_296.json
data/results/R5_witness_243.json
data/results/dpl_paper_slab_verification.json
lean4/RadoNumbers/AxiomAudit.lean
```

## Citation

```bibtex
@misc{li2026rado,
  author       = {Li, Alex Chengyu},
  title        = {On Rado Numbers for $x + by = bz$: Thresholds and the Limits of Finite Memory},
  year         = {2026},
  note         = {Preprint, SSRN abstract 6814341},
  howpublished = {\url{https://ssrn.com/abstract=6814341}},
  doi          = {10.5281/zenodo.18957993}
}
```

## License

MIT
