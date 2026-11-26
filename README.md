# A smooth counterexample for real-bid token auctions

Preparation by Erfan Oliaei · Edition 1 · 26 November 2026

A smooth two-bidder, two-token mechanism satisfies the hypotheses of Theorem 8.35 in *Accelerating Scientific Research with Gemini*. No separate relabeling of the two bids can make its allocation monotone while preserving the allocation and both expected payments. The note also characterizes the positive opponent-dependent rates that admit such a representation within this family.

[Read the research note](note.pdf) · [Download the Lean proofs](lean-source.zip) · [Edition 1 release](https://github.com/erfano1991/token-auction-counterexample/releases/tag/v1.0.0)

## The counterexample

Take `g(t) = t/(1+t)²`. Given ideal masses `p,r`, the probability of the first token is `r + (½ + g(b) − g(c))(p−r)`. Bidder one pays `(p−r)² g(b)/(1+c)` and bidder two pays `(p−r)² g(c)/(1+b)`. At `p = ¾`, `r = ¼`, and `c = 1`, the outcomes are

| First bid | First-token probability | First bidder pays | Second bidder pays |
| ---: | ---: | ---: | ---: |
| ½ | 35/72 | 1/36 | 1/24 |
| 2 | 35/72 | 1/36 | 1/48 |

For every `0 < x < 1`, the two bids `x` and `1/x` share a score but must have distinct labels to preserve the opponent’s payment. Monotone allocation orders these pairs by score. The intervals between their labels would be uncountably many, nonempty and disjoint, although each contains a rational.

For the rates `(p−r)² g(b) k(c)` and `(p−r)² g(c) k(b)`, with `k` positive on nonnegative bids and continuous on positive bids, a monotone representation exists for every ideal profile exactly when `k(x) = k(1/x)` for all `0 < x < 1`.

## Verify the proofs

The main statements use Mathlib’s two-token probability simplex and preserve the entire vector of expected payments. The proof of impossibility permits arbitrary own-bid maps for each ideal profile. The extended-real criterion allows infinite prices away from the image of those maps.

| Statement | Lean declaration |
| --- | --- |
| Counterexample to the real-bid implication | `TokenAuction.Paper.real_bid_claim_fails` |
| Exact criterion for opponent-dependent rates | `TokenAuction.Paper.rate_criterion` |
| Criterion with extended-real target prices | `TokenAuction.Paper.rate_criterion_extended` |
| Obstruction at one fixed profile, preserving the opponent’s bill | `TokenAuction.AdditionalChecks.single_slice_obstruction` |
| The fold’s image, preimages and endpoints | `TokenAuction.fold_range`, `TokenAuction.fold_fiber`, `TokenAuction.AdditionalChecks.boundary_fibers` |

With elan installed, run the following from the repository root or the source archive extracted from the PDF. [elan](https://github.com/leanprover/elan)

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true AuditClosure.lean
lake env leanchecker -v TokenAuction
```

The package pins Lean 4.34.0-rc2 and Mathlib commit `85e3a25e006c35636f0e53b0e9296caca2685bc0`. The first audit checks 44 named results. The second walks the dependencies of every local declaration and replays them in an empty kernel. Both restrict the reachable axioms to `propext`, `Classical.choice`, and `Quot.sound`. For a replay of the full imported environment, run `lake env leanchecker -v --fresh TokenAuction`.

To rebuild the PDF, use Typst 0.15.2 and Python.

```sh
python package_proofs.py
typst compile note.typ note.pdf
python -m pip install pypdf==6.1.1
python package_proofs.py --check
```

The final command checks that the PDF contains the source archive generated from the repository and displays its SHA-256 digest.

## Citation

Oliaei, Erfan. 2026. *A smooth counterexample for real-bid token auctions*. Edition 1, v1.0.0, 26 November 2026. [Versioned release](https://github.com/erfano1991/token-auction-counterexample/releases/tag/v1.0.0)

```bibtex
@misc{oliaei2026realbid,
  author = {Oliaei, Erfan},
  title  = {A smooth counterexample for real-bid token auctions},
  year   = {2026},
  month  = nov,
  note   = {Edition 1, v1.0.0},
  url    = {https://github.com/erfano1991/token-auction-counterexample/releases/tag/v1.0.0}
}
```

[Machine-readable citation](CITATION.cff) · [Copyright notice](NOTICE.md)

## References

- The real-bid statement and its payment extension appear in §8.4 of *Accelerating Scientific Research with Gemini*. [Woodruff et al., Theorem 8.35](https://arxiv.org/html/2602.03837v3#Sx2.Thmtheorem35)
- Definition 3.4 of *Mechanism Design for Large Language Models* specifies preservation of the entire allocation and payment vector. Its Appendix A describes the ordering obstruction for uncountable sets. [Dütting et al., §3](https://arxiv.org/html/2310.10826v3#S3.Thmtheorem4) · [Appendix A](https://arxiv.org/html/2310.10826v3#A1)
