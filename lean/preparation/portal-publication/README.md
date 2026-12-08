# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Even exceptions to Chung’s central binomial gcd formula

## Original statement

    Determine exactly which such $n$ satisfy $\gcd B_1(n)\ne np$ by proving the following residue criterion.
    
    For each prime $q\le n$, define
    $$C_q(n,k)=\#\{i\ge 1\mid q^i\le n,\ (k\bmod q^i)+((n-k)\bmod q^i)\ge q^i\},\qquad t_q=\nu_q(n)+\mathbf{1}_{q=p}.$$
    Here $\nu_q(n)$ is the largest integer $a\ge 0$ with $q^a\mid n$. A row is exceptional if and only if some prime $q\le n$ fails the following test. Every admissible $k$ has $C_q(n,k)\ge t_q$, and at least one admissible $k$ has $C_q(n,k)=t_q$.
    
    The test can be run from $n$ by enumerating prime powers up to $n$ and using remainders and coprimality. It requires no binomial coefficient calculations.

## Source or original work

    Chan-Liang Chung, arXiv:2612.11603v1 (7 December 2026), §5, p. 11, first clause of the unnumbered Problem.

## Definitions and assumptions

    Let $n\ge 2$ be even and assume that $n$ is not a prime power. Let $P=p^e$ be the largest prime power at most $n$, with $p$ prime and $e\ge 1$. An index $k$ is admissible if $n-P<k<P$ and $\gcd(n,k)=1$. Set $B_1(n)=\{\binom{n}{k}\mid k\text{ is admissible}\}$, with $\gcd\varnothing=0$.
