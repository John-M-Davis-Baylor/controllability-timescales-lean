# Corrections found by the formalization

This note lists, in our own words, what changes in Davis, Gravagne, Jackson and Marks, *Controllability, observability, realizability, and stability of dynamic linear systems*, Electron. J. Differential Equations 2009, No. 37, 1–32. Read it next to the published article.

Statements were changed only where they are false, or where a hypothesis is needed. Lean names are in the namespace `Controllability`. Names ending in `_false` are in `Controllability.Counterexamples` and refute the printed statement.

## Statements

| Place | Correction | Reason | Lean |
| --- | --- | --- | --- |
| Theorem 2.4 | Assume $\sigma^q(t_c)<t_f$, not only $t_c<t_f$. | The proof differentiates an identity on $[t_0,t_f)$ up to $q$ times at $t_c$. On $\mathbb Z$ with $t_c=t_0=t_f-1$ the rank condition does not give controllability. | `theorem_2_4`, `theorem_2_4_false` |
| Theorem 3.4 | The same. | The same, with outputs. | `theorem_3_4`, `theorem_3_4_false` |
| Theorem 2.4 | $\mu$ and $A$ are $q$ times differentiable, not $q-1$ times. Continuity of the derivatives is not needed. In Theorem 3.4 the printed $q-1$ is enough, because $L_q$ contains only $q-1$ derivatives of $\mu$ and $A$; the formal version assumes $q$. | $K_q$ contains $q$ derivatives of $\mu$ and $A$. | `theorem_2_4`, `theorem_3_4` |
| Lemma 2.6, Theorem 2.7 | Assume $\sigma^{n-1}(t_0)<t_f$. The rank condition is necessary on every interval. | On $\mathbb Z$ this is the usual requirement of at least $n$ steps. | `lemma_2_6`, `theorem_2_7`, `theorem_2_7_false` |
| Theorem 3.5 | The same. The observability matrix is $np\times n$. | The same. | `theorem_3_5`, `theorem_3_5_false` |
| Theorems 2.10, 2.11, 3.8, 3.9, 4.6 | The same condition on $[t_0,t_f]$. In 4.6, minimality is among time invariant realizations. | They use Theorems 2.7 and 3.5. | `theorem_2_10`, `theorem_2_11`, `theorem_3_8`, `theorem_3_9`, `theorem_4_6` |
| Theorem 4.2 | The factorization is $G(t,\sigma(s))=H(t)F(s)$, not $H(t)F(\sigma(s))$. | $B$ can take two values at points $s$ with the same $\sigma(s)$. The realization in the printed proof has the corrected form. | `theorem_4_2`, `theorem_4_2_false` |
| Theorem 4.4 | $\mathbb T$ is unbounded above. | At a maximum $M$ of $\mathbb T$ the pattern contains $B(M)$, which no interval $[t_0,t_f]$ sees. | `theorem_4_4` |
| Theorem 4.5 | Every pole $z$ of $G$ also satisfies $1+\mu(t)z\ne0$. | Poles are eigenvalues of $A$, and $A$ has to be regressive. On $\mathbb Z$, $1/(z+1)$ has no regressive realization. | `theorem_4_5`, `theorem_4_5_false` |
| Theorem 5.2 | The bound $\beta$ holds for all $t_0$, and the graininess is bounded. | A bound for one $t_0$ does not give *uniform* stability. | `theorem_5_2`, `theorem_5_2_false` |
| After Definition 5.3 | Definitions 5.1 and 5.3 are equivalent if the graininess is bounded. | For $\mu\le H$, $e^{-\alpha h}\le1-h\lambda$ for $0\le h\le H$, with $\lambda=(1-e^{-\alpha H})/H$. | `isUESDaCunha_iff` |
| Theorem 5.4 | The average in $S(\mathbb T)$ is at most $-c<0$ for all $t_0$ and all $t\ge t_0+R$, with $c$, $R$ independent of $t_0$. With the printed $S(\mathbb T)$ only necessity holds. | On a time scale with steps $1$ and $2$ where steps of length $2$ come in longer and longer but rare runs, $-3/2\in S(\mathbb T)$ and $x^\Delta=-\frac32x$ is not uniformly exponentially stable. | `theorem_5_4`, `theorem_5_4_real`, `theorem_5_4_necessity`, `theorem_5_4_false` |
| Theorem 5.12 | The input is a function $w(t,s)$ of two variables in place of the shift $u(t,\sigma(s))$. Sufficiency holds for genuine shifts. | The proof of the converse prescribes $u(t,\sigma(s))$, but a shift is determined by $u$. | `theorem_5_12`, `theorem_5_12_sufficiency` |
| Theorem 5.13 | BIBO stability is the uniform notion of Definition 5.5. | With Definition 5.11 the same time scale is a counterexample. | `theorem_5_13`, `theorem_5_13_false` |
| Theorem 5.15 | The same, with the corrected stability region. No controllability or observability is needed. | It rests on Theorems 5.4 and 5.13. | `theorem_5_15`, `theorem_5_15_real` |
| Example 4.3 | $B(t)=e_{\ominus(-1/4)}(\sigma(t),0)$, not $e_{\ominus(-1/4)}(t,0)$. | This is the factor in the printed factorization. | `example_4_3` |
| Example 5.8 | $\mathbb T\subseteq[0,\infty)$. The value $\mu=\frac12$ is allowed. | $e_{-1}(t,0)$ is unbounded as $t\to-\infty$. | `example_5_8` |

## Proofs repaired

| Place | Repair | Lean |
| --- | --- | --- |
| Lemma 2.6, Theorem 2.7 | The functions $\gamma_i$ can be linearly dependent on $[t_0,t_f]$, so they cannot be orthogonalized. We differentiate $x^Te_A(t_0,\sigma(t))A^kB=0$ instead. | `lemma_2_6`, `theorem_2_7` |
| Theorem 5.4 | Sufficiency uses the representation (5.1) at $t_0=0$ only. We peel off one eigenvalue at a time, with bounds that are uniform in $t_0$. | `theorem_5_4` |
| Theorem 5.6 | The sign of $G_{ij}(t,\sigma(s))$ is not rd-continuous in $s$. The test input is $\bar g/(\lvert g\rvert+\varepsilon)$. | `theorem_5_6` |
| Theorem 5.13 | The printed proof takes limits of derivatives of $Ce_A(t,0)B$. We bound the outputs $CA^kx$ and then the state by the input, using the Horner polynomials of the characteristic polynomial. | `theorem_5_13` |

## Smaller points

- Theorem 2.11, proof: $p^T[\lambda I-A,\ B]=0$, not $\ne0$.
- Theorems 2.9, 3.7: the condition $0<q<n$ is not needed.
- Theorem 5.7: the constants are $\alpha$ and $\beta$, not $\beta$ and $\gamma$. We assume bounded graininess, which also makes Definitions 5.1 and 5.3 equivalent.
- Theorems 5.4 and 5.15: $S(\mathbb C)$ stands for $S(\mathbb T)$.
- Examples 2.8, 3.6, 4.7: the system is regressive if $\mu\le4$ (`isMRegressive_exA`), and controllability needs $\sigma(t_0)<t_f$.
- Theorem 2.10, proof: Theorem 2.9 does not cover $B=0$, which is immediate.
- Theorem 3.4: the derivatives that define $L_j$ are taken in $t$, not in $s$.
- Theorem 4.5, proof: $F(z)\to0$ does not make $F$ rational; use Cramer's rule. In the realization, $C$ is the block row $[P_0\ \cdots\ P_{r-1}]$ and the next to last block row of $A$ ends in $I_q$.
- Theorem 5.6, proof: take $\rho=pm\eta$, since the norm of $G$ can exceed each entry.
- Theorem 5.12, proof: $\eta=\beta$, since $\beta$ bounds $\int\lVert G\rVert$.
- After (5.1): the polynomial bound on $f_j$ needs $1+\mu\lambda_k$ bounded away from $0$.
- After Definition 5.3: DaCunha's definition is the stronger one.
