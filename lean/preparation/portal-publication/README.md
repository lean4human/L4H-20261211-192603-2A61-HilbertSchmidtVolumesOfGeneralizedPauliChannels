# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hilbert–Schmidt volumes of generalized Pauli channels

## Original statement

    Compute the Hilbert–Schmidt volumes of the complete positivity regions of trace-preserving generalized Pauli maps as functions of the dimension and the number of mutually unbiased bases. Include the intrinsic volume of the slice where the additional eigenvalue is zero.
    
    For $1\le N\le d$, put $r=d+1-N$. Write $x=(x_1,\ldots,x_N)$ for the basis eigenvalues and $t=\lambda_{N+1}$ for the additional eigenvalue. Define $s(x,t)=\sum_{i=1}^N x_i+rt$ and
    $$
    C_{d,N}=\left\{(x,t)\in\mathbb R^N\times\mathbb R:
    -\frac{1}{d-1}\le s(x,t)\le 1+d\min\{x_1,\ldots,x_N,t\}\right\}.
    $$
    The full volume is $V_{d,N}=\sqrt r\,a^{N+1}\operatorname{Leb}_{N+1}(C_{d,N})$. For $C^0_{d,N}=\{x\in\mathbb R^N:(x,0)\in C_{d,N}\}$, the metric induced on the slice is $a^2\sum_{i=1}^N dx_i^2$, giving $V^0_{d,N}=a^N\operatorname{Leb}_N(C^0_{d,N})$.
    
    For $N=d+1$, the independent coordinates are $x_1,\ldots,x_{d+1}$. The additional eigenvalue is set to zero by convention. In this case put
    $$
    C_{d,d+1}=\left\{x\in\mathbb R^{d+1}:
    -\frac1{d-1}\le\sum_{i=1}^{d+1}x_i\le 1+d\min_{1\le i\le d+1}x_i\right\},
    \qquad
    V_{d,d+1}=a^{d+1}\operatorname{Leb}_{d+1}(C_{d,d+1}).
    $$
    
    Prove the following closed forms for the requested volumes. The first two hold for every $1\le N\le d$, including $N=d$ in the zero slice. The last is the volume when $N=d+1$.
    $$
    \begin{aligned}
    V_{d,N}&=\frac{d}{\sqrt{d+1-N}\,(N+1)!}\left(\frac{1}{\sqrt{d-1}}\right)^{N+1},\\
    V^0_{d,N}&=a^N\frac{d}{(d-1)N!}\sum_{j=0}^{N-1}\left(\frac{N-1}{d-1}\right)^j,\\
    V_{d,d+1}&=\frac{d}{(d+1)!}\left(\frac{1}{\sqrt{d-1}}\right)^{d+1}.
    \end{aligned}
    $$

## Source or original work

    Katarzyna Siudzińska, Geometry of generalized Pauli channels, Physical Review A, 2020. Section Five, Conclusions, final paragraph on page five.

## Definitions and assumptions

    Let $d$ and $N$ be integers with $d\ge 2$ and $1\le N\le d+1$. The question concerns the eigenvalue regions of the paper. Their channel interpretation applies when a family of $N$ mutually unbiased bases exists in $\mathbb C^d$. Write $\operatorname{Leb}_m$ for Lebesgue measure in $m$ real coordinates and put $a=\sqrt{d-1}/d$.
