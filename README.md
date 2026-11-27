# Power-of-Two-Cycle-Free Cubic Graphs: Orientation Theorems and Improved Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24604702.svg)](https://doi.org/10.5281/zenodo.24604702)

Companion manuscript, explicit graphs (`graph6` and JSON), and standalone verification scripts for:

> Bailey Pillon, *Orientation Theorems and Improved Bounds for Power-of-Two-Cycle-Free Cubic Graphs* (November 2026), Zenodo preprint & archival bundle: [doi:10.5281/zenodo.24604702](https://doi.org/10.5281/zenodo.24604702).

Let $f(k)$ denote the minimum order of a cubic graph containing no simple cycle of length $2^m$ for any $2 \le m \le k$, and let $n_3(g)$ denote the minimum order of a cubic graph of girth at least $g$.

**Scope.** This work proves deterministic and probabilistic orientation theorems for vertex-replacement constructions and tightens finite and asymptotic upper bounds on $f(k)$, building on Exoo (2014) and Garcia (2026). It does not resolve the Erdős–Gyárfás conjecture (Erdős Problem #64) and makes no claim toward any prize.

## Summary of results

| Quantity | Prior published bound | Result here | Construction / argument |
|---|---:|---:|---|
| All $k \ge 4$ | $15\,n_3(2^{k-2}+1)$ (Garcia 2026) | $15\,n_3(2^{k-2})$ | Theorem 3.1 (unicyclic orientation) |
| All $k \ge 12$ | $15\,n_3(2^{k-2}+1)$ (Garcia 2026) | $15\,n_3(\lceil 0.99 \cdot 2^{k-2}\rceil)$ | Theorem 4.3 (fair-edge transfer-matrix LLL; also $k=10 \to 255$, $k=11 \to 508$) |
| Asymptotic ($k \to \infty$) | $O(2^{0.1875 \cdot 2^k})$ | $O(2^{0.1853 \cdot 2^k})$ | Theorem 4.3 & Corollary 4.4 ($c^* = 0.0117645\dots$; exponential $2^{\Omega(2^k)}$ reduction) |
| $f(5)$ | $\le 450$ (Exoo 2014; Garcia 2026) | $\le 370$ | $20\,H_{15} + 10\,H_7$ on Tutte–Coxeter (`G370_f5`) |
| $f(6)$ (pure $H_{15}$) | $\le 32{,}640$ (Garcia 2026) | $\le 9{,}300$ | Oriented $H_{15}$ on Biggs–Hoare $S(31)$ (`G9300_f6_pure_H15`) |
| $f(6)$ (dist-3 mix) | $\le 32{,}640$ (Garcia 2026) | $\le 8{,}860$ | $55\,H_7 + 565\,H_{15}$ on $S(31)$ (`G8860_f6_dist3`) |
| $f(6)$ (indep. mix) | $\le 32{,}640$ (Garcia 2026) | $\le 8{,}660$ | $80\,H_7 + 540\,H_{15}$ on $S(31)$ (`G8660_f6`) |
| Expansion lower bounds | — | $\ge 354$ ($\mathrm{TC}$), $\ge 8{,}060$ ($S(31)$) | Propositions 5.2 and 6.2 (cycle-incidence counting) |
| Small-gadget exclusions | $11\text{v}$, $d \ge (3,3,3)$ (Garcia 2026) | $13\text{v}$ $(3,3,5)$; $15\text{v}$ $(3,3,7)$ | Proposition 7.1 (Z3 CEGAR) |

## Verification

### Core theorem, transfer-matrix, and graph6 verification (standard library only)

```bash
python scripts/verify.py
```

`scripts/verify.py` uses only the Python standard library (Python 3.10+). From scratch, it:

1. Verifies the internal cycle spectra and contiguous attachment path-length intervals of $H_7$ and $H_{15}$.
2. Verifies the exact $2 \times 2$ transfer-matrix identity of Lemma 4.1 by brute-force enumeration of all $2^{2\ell}$ edge orientations for $\ell \in \{3, 4, 5, 6\}$, and verifies the $60$-digit Asymmetric LLL bounds of Theorem 4.3 at $t_0 = 1/32$ (certifying $k = 10 \to 255$, $k = 11 \to 508$, and $g = \lceil 0.99 \cdot 2^{k-2}\rceil$ for every $k \ge 12$, plus $c^* = 0.01176455\dots$).
3. Reconstructs the 620-vertex, girth-15 Biggs–Hoare sextet graph $S(31)$ directly from the three explicit $\mathrm{SL}(2,31)$ matrices $(r, s, t)$ given in Section 6 of the paper.
4. Checks $G_{90}$ ($k=4$ on $K_{3,3}$) and $G_{450}^{\mathrm{cyc}}$ ($k=5$ cyclic orientation on $\mathrm{TC}$) by explicit DFS and Window Lemma evaluation.
5. Checks $G_{370}$ on $\mathrm{TC}$ ($0$ cycles of length $4, 8, 16$ by DFS; all $90$ eight-cycles $\ge 33$, all $72$ ten-cycles $\ge 40$, all $300$ twelve-cycles $\ge 48$; $\ell \ge 12 \implies 3\ell \ge 36 > 32$).
6. Checks $G_{9{,}300}$, $G_{8{,}860}$ (distance-3 packing of $55\,H_7$), and $G_{8{,}660}$ (independent set of $80\,H_7$) on $S(31)$ ($0$ cycles of length $4, 8$ by DFS; exhaustive Window Lemma verification over all $19{,}809$ base cycles of lengths $15, 16, 17, 18$; $\ell \ge 19 \implies 3\lfloor\ell/2\rfloor + 4\lceil\ell/2\rceil \ge 67 > 64$).
7. Decodes all eight `graphs/*.g6` files bit-for-bit in pure Python and verifies exact edge-set equality against the reconstructed graphs.

Pass `--write-receipt` to regenerate `data/verification_receipt.json` and `SHA256SUMS.txt`. Runtime is approximately 25 seconds on a single core.

### Optional Z3 gadget-exclusion verification (Proposition 7.1)

Requires `z3-solver` (`pip install z3-solver`):

```bash
python scripts/verify_gadgets_z3.py
```

Reproduces both UNSAT results of Proposition 7.1 (no connected $\{4,8\}$-free vertex gadget on $13$ vertices with pairwise attachment distances $\ge (3,3,5)$, and no $C_4$-free vertex gadget on $15$ vertices with pairwise attachment distances $\ge (3,3,7)$) in under 10 seconds.

## Repository layout

- `paper/paper.tex` — self-contained arXiv-ready LaTeX source (including native TikZ figures).
- `paper/paper.pdf` — typeset reading copy corresponding to `paper/paper.tex`.
- `scripts/verify.py` — zero-dependency standalone verifier for all theorems, LLL bounds, and `graph6` files.
- `scripts/verify_gadgets_z3.py` — Z3 CEGAR verifier for Proposition 7.1.
- `scripts/graph_tools.py` — exact adjacency, connectivity, and canonical rooted-DFS cycle-enumeration primitives.
- `graphs/*.g6` — explicit graphs in standard `graph6` format (`TC30_base.g6`, `S31_base.g6`, `G90_k4.g6`, `G450_cyclic.g6`, `G370_f5.g6`, `G9300_f6_pure_H15.g6`, `G8860_f6_dist3.g6`, `G8660_f6.g6`).
- `data/*.json` — base graphs, gadget/orientation specifications, and verification telemetry (`verification_receipt.json`).
- `SHA256SUMS.txt` — SHA-256 manifest for all graph and data files.
- `.github/workflows/verify.yml` — continuous integration running `scripts/verify.py` and `sha256sum -c SHA256SUMS.txt` on Ubuntu.

## Open questions noted in the paper

- Tightening the universal $H_{15}$ girth-threshold interval $[\frac{6}{7},\, 0.98824] \cdot 2^{k-2}$.
- Whether mixed $\{H_7, H_{15}\}$-expansions of $\mathrm{TC}$ exist at order $362$ or the algebraic floor $354$.
- Whether mixed expansions of $S(31)$ exist below $8{,}660$ down to the algebraic floor $8{,}060$.

## License

Code is released under the MIT License; manuscript and graph datasets are released under CC BY 4.0. See `LICENSE`.
