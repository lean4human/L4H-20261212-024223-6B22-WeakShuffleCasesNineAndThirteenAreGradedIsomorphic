# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Graded isomorphism for weak shuffle cases nine and thirteen

## Original statement

    For each $i\in\{9,13\}$, use the weak shuffle product $\star_i$ on $K\langle X\rangle$. The empty word $1$ is the unit. Define the product by $K$-bilinear extension of the recursion below, for all letters $x,y\in X$ and all words $u,v\in X^*$. Juxtaposition with a letter means prefixing the letter, extended linearly to sums of words.
    
    $$
    (xu)\star_i(yv)
     = f_{1,i}(x,y)\,x\bigl(u\star_i(yv)\bigr)
     + f_{2,i}(x,y)\,y\bigl((xu)\star_i v\bigr).
    $$
    
    For distinct $x,y\in X$, set $f_{2,i}(x,y)=f_{1,i}(y,x)$. Read the coefficient tuples in the order below.
    
    $$
    \bigl(f_{1,i}(a,b), f_{1,i}(b,a), f_{1,i}(b,c), f_{1,i}(c,b), f_{1,i}(a,c), f_{1,i}(c,a),
     f_{1,i}(a,a), f_{2,i}(a,a), f_{1,i}(b,b), f_{2,i}(b,b), f_{1,i}(c,c), f_{2,i}(c,c)\bigr).
    $$
    
    $$
    C_9=(1,0,0,0,0,0,1,1,1,1,0,0),\qquad
    C_{13}=(1,1,0,0,0,0,1,1,1,1,0,0).
    $$
    
    Over an arbitrary such field $K$, does there exist a $K$-algebra isomorphism $(K\langle X\rangle,\star_9)\cong(K\langle X\rangle,\star_{13})$ that preserves the word-length grading?

## Source or original work

    Cécile Mammez, Weak stuffle algebras, arXiv preprint, third version, May 2021. Section Two point Three, end of the proof of Proposition Twenty, first unresolved pair, page 17. The defining tuples are on page 16.

## Definitions and assumptions

    Let $K$ be a field of characteristic zero and let $X=\{a,b,c\}$. Let $K\langle X\rangle$ be the $K$-vector space with basis the finite words on $X$, graded by word length.
