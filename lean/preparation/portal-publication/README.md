# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229604 recurrence for six-column three-colourings with two defects

## Original statement

    For each positive integer $n$, let $a(n)$ count $n\times6$ rectangular arrays with colours $0,1,2$, exactly two horizontal or vertical adjacent pairs of equal colour, and first appearances forming an initial segment of the list $0,1,2$ when the array is read from top to bottom, left to right within each row. Prove Hardin’s empirical recurrence for every integer $n\ge24$.
    
    $$
    \begin{aligned}
    a(n)&= 90a(n-1) - 3573a(n-2) + 83214a(n-3) \\
    &\quad - 1278486a(n-4) + 13836015a(n-5) - 110021385a(n-6) \\
    &\quad + 661896144a(n-7) - 3076398702a(n-8) + 11214272853a(n-9) \\
    &\quad - 32398609896a(n-10) + 74677395474a(n-11) \\
    &\quad - 137758028106a(n-12) + 203308881255a(n-13) \\
    &\quad - 239066083215a(n-14) + 222060410955a(n-15) \\
    &\quad - 160604595216a(n-16) + 88409012652a(n-17) \\
    &\quad - 35729023024a(n-18) + 9979813584a(n-19) \\
    &\quad - 1718948736a(n-20) + 137388096a(n-21).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229604, FORMULA (empirical recurrence). The AUTHOR field is dated September 26, 2013.

## Definitions and assumptions

    Rows and columns are indexed from zero. The bonds are $(i,j)$–$(i,j+1)$ when $j+1<6$ and $(i,j)$–$(i+1,j)$ when $i+1<n$. Each bond is counted once and the strip has free boundaries. The normalization means that for every cell of colour $c$, each colour $b<c$ occurs in a cell of smaller row-major rank $6i+j$. A colour may be absent. The recurrence is an identity over the integers.
