# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lin and Fu's conjecture on the joint distribution of four statistics for permutations and inversion sequences

## Original statement

    Prove or disprove that for every positive integer $n$, the following two tuples have the same joint distribution.
    
    $$
    \begin{aligned}
    &\bigl(\operatorname{rmin}(\pi),\operatorname{lmin}(\pi),\operatorname{rmax}(\pi),\operatorname{asc}(\pi)\bigr)
       &&(\pi\in P_n),\\
    &\bigl(\operatorname{zero}(e),\operatorname{max}(e),\operatorname{rmin}(e),\operatorname{rep}(e)\bigr)
       &&(e\in I_n).
    \end{aligned}
    $$
    
    Equivalently, for every $(a,b,c,d)\in\mathbb{Z}_{\ge 0}^{4}$, the number of permutations in $P_n$ whose tuple equals $(a,b,c,d)$ is the same as the number of inversion sequences in $I_n$ whose tuple equals $(a,b,c,d)$.

## Source or original work

    Zhicong Lin and Shishuo Fu, On inversion and ascent sequences avoiding the vincular pattern one two zero, preprint first version, 2020. Section Four, Conjecture Four dot Two, page eleven.

## Definitions and assumptions

    Write $[n]=\{1,\ldots,n\}$. Let $P_n$ be the set of permutations $\pi=\pi_1\cdots\pi_n$ of $[n]$ that avoid the vincular pattern $23\text{-}1\text{-}4$. An occurrence consists of indices $i,j,k,\ell\in[n]$ with $j=i+1<k<\ell$ and $\pi_k<\pi_i<\pi_j<\pi_\ell$.
    
    Let $I_n$ be the set of inversion sequences $e=(e_1,\ldots,e_n)$ with $0\le e_i<i$ for each $i\in[n]$ that avoid the classical pattern $110$. An occurrence consists of indices $i<j<k$ in $[n]$ with $e_i=e_j>e_k$.
    
    For a word $w$, $\operatorname{rmin}(w)$ counts entries strictly smaller than all entries to their right. For a permutation $\pi$, $\operatorname{lmin}(\pi)$ counts entries strictly smaller than all entries to their left, $\operatorname{rmax}(\pi)$ counts entries strictly larger than all entries to their right, and $\operatorname{asc}(\pi)$ counts positions $1\le i<n$ with $\pi_i<\pi_{i+1}$.
    
    For an inversion sequence $e$, $\operatorname{zero}(e)$ counts zero entries, $\operatorname{max}(e)$ counts positions $i$ with $e_i=i-1$, and $\operatorname{rep}(e)=n-|\{e_1,\ldots,e_n\}|$.
