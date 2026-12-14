# Sharp repetition thresholds for round-by-round soundness

**Keita Yamamoto** · 14 December 2026 · Preprint, not peer reviewed

[Paper (PDF, 8 pages)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main Lean theorem](lean/General.lean) · [Reproduction instructions](REPRODUCE.md)

## Question

How many parallel copies of a public-coin protocol guarantee a given round-by-round (RBR) soundness error? The prover sees the entire joint history and chooses the next message vector before the verifier samples fresh, independent challenges. Every copy must accept. A joint RBR certificate may depend on the entire transcript, not just the number of copies in a given state.

## Results

For an $r$-round protocol with RBR error at most $p$ and a target $b$, where $0<p,b<1$, set

$$
a_0=1,\qquad a_t=\min\{s\ge a_{t-1}:\Pr[\mathrm{Bin}(s,1-p)<a_{t-1}]\le b\},
$$

where $s$ ranges over integers. The least number of copies that works **uniformly over all such protocols** is $a_r$. This is a worst-case guarantee from the RBR bound alone. Section 6 treats individual protocols.

For integer $k\ge2$, exactly $kr$ copies suffice to reach $p^k$ in the worst case if and only if

$$
\Pr[\mathrm{Bin}(kr,p)\ge k+1]\le p^k.
$$

In two rounds with $p=2^{-k}$ and $k\ge3$, the least count is $2k+1$. At $k=3$, the target is $1/512$. The optimal worst-case error is $778/262144$ for six copies and exactly $1/512$ for seven.

The result concerns the exact finite-parameter reading of [Bitan et al., Remark 3](https://cs.nyu.edu/~zd2131/papers/26-sumcheck-eurocrypt.pdf#page=24), under the repetition convention above. It does not change their protocol-specific theorem or make a claim about a noninteractive transform, hash function or implementation. The paper compares earlier count-based bounds and makes no priority claim.

## Verification

- [General threshold and converse](lean/General.lean) · [Power boundary](lean/Power.lean) · [Two-round family](lean/GeneralFamily.lean) · [Direct finite example](lean/Counter.lean)
- [Individual lower bound](lean/Lower.lean) · [Smaller endpoint](lean/Small.lean) · [Larger endpoint](lean/Extremes.lean)

Lean 4.36.0 checks the finite uniform-alphabet statements with integer counts and rational budgets. The checked declarations depend only on `propext` and, in some cases, `Quot.sound`. The real-parameter extension, the one-bit cutoff estimate and the asymptotic results are paper proofs. The Python checks are separate from the formal proofs.

For the six-versus-seven example, using only Python 3.10 or later:

```text
python checks/threshold.py --p 1/8 --rounds 2 --budget 1/512
```

The output gives the cutoffs 1, 3 and 7, starting at the last level. To build and check everything, see the [reproduction instructions](REPRODUCE.md) and [SHA-256 manifest](SHA256SUMS).

## AI use and review

AI agents from OpenAI contributed to the mathematical arguments, primary-source checks, formalization, numerical verification, writing and review. Separate AI agents checked the claims and computations. These checks are not external peer review. The human author has not verified each proof or computation line by line.

[Citation metadata](CITATION.cff)
