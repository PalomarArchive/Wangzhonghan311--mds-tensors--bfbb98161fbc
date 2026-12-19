# Cancellation across the three balanced cuts of four-party code tensors

How can a coherent sum of tensor networks save on edge dimensions? A useful
first test is to look at the three ways to split four parties into pairs.
A network is cheap across at least one split. Different networks can be
cheap across different splits. The results here quantify how much their
outputs must cancel if the total cost drops below the rate of a star.

[Challenge.lean](Challenge.lean) states seven results. [Solution.lean](Solution.lean)
contains the proofs. All declaration names below are in the `ThreeCuts` namespace.

## The model

Let $A$ be a finite alphabet of size $D$. The target $T$ is a complex
amplitude table on $A^4$. For each of $12|34$, $13|24$ and $14|23$, viewing
the first pair as a row and the second as a column gives a permutation
matrix. Equivalently, $T$ is a code indicator for which any two symbols in
specified positions determine one codeword. `MDS` expresses this through a
column permutation for each cut. Linearity over a finite field is unnecessary.
`copies_mds` proves that taking tensor powers and grouping the copies by
party preserves the condition under any common relabeling of the words.

Each branch $u$ has six edge dimensions $d_{ij,u}$. An edge carries the same
label to its two ends. For each assignment of the six labels, multiply the
four complex local coefficients and sum over the assignments to obtain
$X_u$. Output amplitudes add, so $X=\sum_u X_u$. The number of branches is
$L$. The budget $B$ is in bits and satisfies
$\prod_{i<j}d_{ij,u}\le 2^B$ separately for every branch. `Branch.cost` is
this product before taking a logarithm. No bound is imposed on local map
norms. An edge of dimension one is trivial. The Lean definitions also allow
a zero dimension, which makes the branch zero.

For nonzero inputs, squared fidelity is
$F=|\langle T,X\rangle|^2/(\|X\|_F^2\|T\|_F^2)$, and $\|T\|_F^2=D^2$.
Lean assigns zero to division by zero. The finite inequalities using that
convention also hold for zero inputs. Positive-fidelity conclusions concern
nonzero inputs.

## The finite obstruction

Assign each branch to a cut minimizing the product of crossing dimensions.
Break ties in the order above. Denote the sums of the three groups by
$Z_1,Z_2,Z_3$ and put $\kappa=(\sum_u\|X_u\|_F)/\|X\|_F$.

* `grouped_fidelity` proves
  $F\le L\,2^{2B/3}\sum_i\|Z_i\|_F^2/(D^2\|X\|_F^2)$.
* `kappa_fidelity` proves $F\le\kappa^2 2^{2B/3}/D^2$.
* `forced_pair` assumes $X\ne0$ and
  $L\,2^{2B/3}<\delta D^2F$ with $0<\delta\le1$. Two distinct nonzero
  groups then satisfy
  $$\frac{\operatorname{Re}\langle Z_i,Z_j\rangle}
          {\|Z_i\|_F\|Z_j\|_F}<-\frac{1-\delta}{2}.$$
* `group_nonnegative_fidelity` assumes $X\ne0$ and
  $\sum_{i\ne j}\operatorname{Re}\langle Z_i,Z_j\rangle\ge0$ over ordered
  pairs. It gives $F\le L\,2^{2B/3}/D^2$.

The distinction matters for tensor network lower bounds. For example, at
fixed positive fidelity and $L=D^{o(1)}$, a budget
$B\le(3-\gamma)\log_2 D$ for some fixed $\gamma>0$ makes the ratio
$L2^{2B/3}/(D^2F)$ at most $D^{-2\gamma/3+o(1)}$. Thus every fixed
$0<\delta\le1$ eventually meets the angle test. The offending pair can
depend on $D$. This is an interpretation of the finite inequality.

## The cost under a sign constraint

`asymptotic_lower` takes any integer $q>1$ and a sequence of targets on
alphabets of size $D=q^n$, each satisfying `MDS`. It assumes an output of
positive mass, one fixed positive lower bound on squared fidelity,
$\log_2 L_n/n\to0$, and nonnegative real inner products between every
two distinct branches at each $n$. For every $\epsilon>0$, eventually
$B_n/(n\log_2 q)\ge3-\epsilon$. The input data are indexed from $n=0$.
The zero-copy case can be filled by a single unit branch.

`star_attains` constructs one branch at each positive dimension with
product $D^3$, squared fidelity one and positive output mass. Its three
edges of dimension $D$ join party 1 to the others. The center supplies the
coefficient of the target, and each leaf copies its label. Together the
two declarations give the sharp rate three with the stated pairwise sign
constraint. The formal statements give the eventual lower bound and a
pointwise witness. They do not introduce a separate infimum over sequences.

## Proof outline

Each edge crosses exactly two balanced cuts. The least crossing product
cubed is therefore at most the square of the edge product. For each split
the proof explicitly reindexes the six sums. Once the four crossing
labels are fixed, the two internal sums separate. This bounds the
dimension of the row space, and dimensions add as upper bounds within
one group.

In coordinates where the target is an identity matrix, overlap is a
trace. Expanding rows in an orthonormal basis of their span and applying
Cauchy–Schwarz bounds the squared trace by the dimension times the squared
Frobenius norm. Applying this to group sums gives the first inequality.
Applying it branch by branch gives the second. Expanding the squared norm
of the sum of three vectors controls the cross terms. Under the strict
deficit in `forced_pair` one ordered pair must satisfy
$4\operatorname{Re}\langle Z_i,Z_j\rangle<
-(1-\delta)(\|Z_i\|_F^2+\|Z_j\|_F^2)$. The arithmetic–geometric mean
inequality gives the angle bound. For pairwise nonnegative branch
overlaps, the branch masses sum to at most the output mass. Taking
logarithms then yields the eventual lower bound.

## Sources, limits and production

The model, the fixed-capacity rank argument and the star construction come
from Zhonghan Wang, [Coherent sums of pairwise resources for half-rate
linear MDS tensors, v1.0.0](https://doi.org/10.5281/zenodo.25302557),
[Section 1](https://github.com/Wangzhonghan311/mds-tensors/blob/56ea69ba8eb1ec5f01000b9b997203e6f0dbb34e/src/main.tex#L30-L71).
This development adapts the common-cut argument by treating each branch's
choice separately. The cancellation estimates and the sign-constrained
rate are extensions for this formalization. Novelty is unknown. The
unrestricted optimum remains open. The proof uses no external spectral
comparison or boundary-flux assumption. The [earlier Lean supplement](https://github.com/Wangzhonghan311/mds-tensors/tree/56ea69ba8eb1ec5f01000b9b997203e6f0dbb34e/lean)
concerns different parts of the preprint. Its sources are independent of
this Lean development.

Zhonghan Wang directed the research and requested formal verification.
OpenAI Codex developed the arguments, wrote the Lean files, ran local
checks and prepared the documentation. No human peer review of this
formalization is claimed. The repository uses [Apache-2.0](LICENSE).
The source preprint retains its own CC BY 4.0 license.

## Checking the statements

Use the toolchain in `lean-toolchain` and the exact dependency commits
in [lake-manifest.json](lake-manifest.json). A fresh checkout needs network
access to fetch transitive dependencies, including ProofWidgets4. To check
that the pinned ProofWidgets4 source is reachable before a long build,
run this from the repository root with Git and Python 3.

```sh
python3 - <<'PYTHON'
import json, subprocess, tempfile
from pathlib import Path
packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
pkg = next(x for x in packages if x["name"] == "proofwidgets")
with tempfile.TemporaryDirectory() as d:
    def git(*args):
        return subprocess.check_output(["git", "-C", d, *args], text=True).strip()
    git("init", "-q")
    git("fetch", "--quiet", "--depth=1", pkg["url"], pkg["rev"])
    if git("rev-parse", "FETCH_HEAD^{commit}") != pkg["rev"]:
        raise SystemExit("Unexpected ProofWidgets4 revision")
    print("Fetched ProofWidgets4", pkg["rev"])
PYTHON
```

This diagnostic checks the download from the current machine only. On a
connection timeout, retry the fetch with network access restored, keeping
the manifest unchanged. To verify the proofs, run `lake build Solution Challenge`,
then `lake comparator` in a supported Linux environment. The seven statement
holes in Challenge are intentional. Solution has no holes. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.
