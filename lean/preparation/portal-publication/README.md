# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Karp–Sitnik Conjecture 2 on a hypergeometric upper bound in the power-series disk

## Original statement

    For positive real parameter lists $a=(a_1,\ldots,a_q)$ and $b=(b_1,\ldots,b_q)$, write $(t)_n$ for the rising factorial. For real $|z|<1$, set
    
    $$
    H(\sigma,a,b;z)=\sum_{n=0}^\infty
    \frac{(\sigma)_n}{n!}
    \frac{\prod_{i=1}^q(a_i)_n}{\prod_{i=1}^q(b_i)_n}z^n,
    \qquad
    K=\prod_{i=1}^q\frac{\Gamma(a_i)\Gamma(b_i-\sigma)}
    {\Gamma(b_i)\Gamma(a_i-\sigma)}.
    $$
    
    For every pair of such lists with $\sum_{i=1}^q(b_i-a_i)>0$, every $0<\sigma\le\min_i a_i$, and every $0<x<1$ for which the series at $z=-x$ converges and $K>0$, is the following strict upper bound valid?
    
    $$
    H(\sigma,a,b;-x)<\frac{1}{\bigl(1+xK^{1/\sigma}\bigr)^\sigma}.
    $$

## Source or original work

    D. Karp and S. M. Sitnik, Inequalities and monotonicity of ratios for generalized hypergeometric function, arXiv:math/0703084v2 (11 November 2008). §5, Conjecture 2, equation (38), p. 14. Published in Journal of Approximation Theory 161 (2009), 337–352. DOI 10.1016/j.jat.2008.10.002.

## Definitions and assumptions

    The parameter lists have common length $q\ge1$. Lean quantifies over $q\in\mathbb{N}$ and uses $\sigma\le a_i$ for each $i$. The positive sum condition excludes $q=0$. The requirement $K>0$ restricts the product of Gamma quotients to a positive value and makes the base of the real power positive with $x>0$. Lean's totalized Gamma function and division make $K=0$ if any factor in the Gamma product has a pole. The explicit convergence premise keeps $H$ interpreted as the sum of (1).
    
    Conjecture 2 is posed for all $x>0$. The displayed denominator in (38) gives $1/(1+xK)^\sigma$ as the bound. This target restricts to the series disk and uses the form with $K^{1/\sigma}$, which gives the leading coefficient $K^{-1}$ in (16). At $\sigma=1$ the two formulas agree.
