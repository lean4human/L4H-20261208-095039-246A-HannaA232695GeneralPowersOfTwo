# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s OEIS A232695 conjecture on divisibility by powers of two

## Original statement

    Let $A(x)$ be the normalized rational formal power series specified by
    $$
    A(0)=1,\qquad A'(x)=A\bigl(x(A'(x))^5\bigr).
    $$
    Its integer exponential coefficients are $a(n)=n!\,[x^n]A(x)$. Prove that for all natural numbers $k,n$ with $k>1$ and $n\ge 8k-6$,
    $$
    2^k\mid a(n).
    $$
    The separately listed cases are $4\mid a(n)$ for $n\ge 10$ and $8\mid a(n)$ for $n\ge 18$.

## Source or original work

    Paul D. Hanna, OEIS A232695, revision 22, COMMENTS (%C), fifth congruence.

## Definitions and assumptions

    The equation is in $\mathbb{Q}[[x]]$ with formal derivative and substitution. The inner series $x(A'(x))^5$ has zero constant term. The sequence starts at $n=0$. The Lean formulation includes existence and uniqueness of the normalized series and represents all its factorial-normalized coefficients by an integer sequence $a\colon\mathbb{N}\to\mathbb{Z}$.
