# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrences for arrays with distinct clockwise edge differences

## Original statement

    Hardin’s first empirical recurrence asserts that for every integer $n\ge 3$,
    $$
    T(n,1)=2T(n-2,1).
    $$
    His second asserts that for every integer $k$ with $2\le k\le 7$ and every integer $n\ge 4$,
    $$
    T(n,k)=T(n-1,k)+2T(n-2,k)-2T(n-3,k).
    $$

## Source or original work

    R. H. Hardin, OEIS entry A209727, submitted March 12, 2012. In revision 11, the Formula field labels both recurrences empirical. The Name and Offset fields give the counting rule and index origin.

## Definitions and assumptions

    Let $n,k$ be positive integers. Consider labelled $(n+1)\times(k+1)$ arrays with entries in $\{0,1,2\}$. In each consecutive $2\times2$ block $\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}$, require the four signed integer differences $b-a$, $d-b$, $c-d$ and $a-c$ to be pairwise distinct. Let $T(n,k)$ be the number of such arrays divided by four in $\mathbb{Q}$.
