# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Elizalde–Rivera–Zhuang Problem 4.2 on big descents for at least three length-three patterns

## Original statement

    For each set $\Pi\subseteq S_3=\{123,132,213,231,312,321\}$ with $|\Pi|\ge3$, let $S_n(\Pi)$ be the permutations of $\{1,\ldots,n\}$ avoiding every member of $\Pi$ as a classical pattern. For $\pi=\pi_1\cdots\pi_n$, let
    $$\operatorname{bdes}(\pi)=|\{i:1\le i<n,\ \pi_i>\pi_{i+1}+1\}|.$$
    Determine the full distribution $b_{n,k}(\Pi)=|\{\pi\in S_n(\Pi):\operatorname{bdes}(\pi)=k\}|$ for every $n,k\ge0$.
    
    The Lean target verifies the following explicit coefficient formula from the fixed TrureTuring solution. Write $[A]$ for the indicator of a condition $A$ and $\delta_k=[k=0]$. Apply the four cases in the order given.
    
    1. If $123,321\in\Pi$, the coefficient is $\delta_k$ for $n=0,1$ and $2\delta_k$ for $n=2$. For $n=3$ it is
    $$\delta_k([132\notin\Pi]+[213\notin\Pi])+[k=1]([231\notin\Pi]+[312\notin\Pi]).$$
    For $n=4$ it is
    $$\delta_k[132,213\notin\Pi]+[k=1][231,312\notin\Pi],$$
    where both listed patterns must be absent in each indicator. For $n\ge5$ it is zero.
    
    2. Otherwise, if $231,312\in\Pi$, put $\bar\Pi=\{(4-p_1)(4-p_2)(4-p_3):p_1p_2p_3\in\Pi\}$, using one-line notation for the complemented pattern. The coefficient is $\delta_k\sum_{j=0}^n C(\bar\Pi,n,j)$, where $C$ is defined below.
    
    3. Otherwise, if $132,213\in\Pi$, the coefficient is $C(\Pi,n,k)$.
    
    4. In every remaining case the coefficient is $\delta_k$ for $n\le1$, and $2\delta_k+(n-2)[k=1]$ for $n\ge2$.
    
    Here is the recurrence defining $C(P,n,k)$. Let $M=\min(n,2)$ if $321\in P$, and $M=n$ otherwise. For each $0\le m\le M$ and each position $0\le i<m$, set the bound $b_i$ equal to $1$ if $(312\in P\text{ and }i>0)$ or $(231\in P\text{ and }i+1<m)$. In all other positions set $b_i=2$ if $123\in P$, and $b_i=n$ otherwise. If $s$ denotes the previous part, with $s=\bot$ when there is no previous part, set $e(\bot,j)=0$ and $e(s,j)=[s+j\ge3]$ for a positive previous part. For a list of bounds $B$, define
    $$W((),N,K,s)=[N=0\text{ and }K=0],$$
    $$W((b,B),N,K,s)=\sum_{\substack{1\le j\le\min(b,N)\\ e(s,j)\le K}}W(B,N-j,K-e(s,j),j).$$
    Then
    $$C(P,n,k)=\sum_{m=0}^{M}W((b_0,\ldots,b_{m-1}),n,k,\bot).$$
    Prove that these coefficients equal $b_{n,k}(\Pi)$ for all eligible $\Pi,n,k$.

## Source or original work

    Sergi Elizalde, Johnny Rivera, Jr., and Yan Zhuang, Counting pattern-avoiding permutations by big descents, arXiv:2408.15111v2 (2024), §4.1, Problem 4.2, printed and PDF p. 27. Definitions in §§1 and 1.2, pp. 2, 4–5. DOI 10.1007/s00026-026-00805-1.

## Definitions and assumptions

    Patterns are classical subsequences with the specified strict relative order. The positions in a pattern occurrence need not be adjacent. Each pattern in $\Pi$ is a permutation of $1,2,3$ and the patterns are distinct as members of a set. Big descents use adjacent entries with a drop of at least two. The convention $S_0=\{\varepsilon\}$ gives $b_{0,0}(\Pi)=1$ and $b_{0,k}(\Pi)=0$ when $k>0$.
