# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Single-defect absorption probability on odd rings

## Original statement

    Let $m\ge 1$ be an integer, let $L=2m+1$, and let $p$ be real with $0<p<1$. Set $q=1-p$. Consider the binary probabilistic cellular automaton on $\mathbb{Z}/L\mathbb{Z}$ at $r=1$. Given the current configuration $x$, all sites update simultaneously and independently conditional on $x$. At site $i$, if $x_{i-1}=x_{i+1}$, copy their common bit. If the neighbors disagree, keep $x_i$ with probability $p$ and flip it with probability $q$.
    
    Start with a one at any single site and zeros at every other site. Let $h$ be the probability of ever reaching the absorbing all-one configuration. Prove that
    $$
    h=\frac{q^{L-1}}{2\sum_{k=0}^{m}q^{2(m-k)}p^{2k}-p^{2m}}.
    $$
    The first-order reduction in the paper gives $\mu(p,L)=2Lh$ for the metastable rate as $r=1-\varepsilon$ with $\varepsilon\downarrow 0$. The identity therefore determines that rate in closed form.

## Source or original work

    Francisco J. Muñoz and Juan Carlos Nuño. Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232. arXiv preprint, 2026. Section Nine, first item. The proposed identity appears in Section Seven, subsection Two, Equation Eleven.

## Definitions and assumptions

    Site indices are taken modulo $L$. By Proposition Seven, the all-zero and all-one configurations are the only recurrent states on the odd ring at $r=1$.
