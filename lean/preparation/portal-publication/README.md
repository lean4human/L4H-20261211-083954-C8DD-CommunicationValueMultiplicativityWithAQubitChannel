# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Multiplicativity of communication value with a qubit channel

## Original statement

    Let $A,B,C,D$ be nonzero finite-dimensional complex Hilbert spaces with $\dim A=\dim B=2$. For every quantum channel $\mathcal{M}:A\to B$ and every quantum channel $\mathcal{N}:C\to D$, does the unassisted communication value satisfy
    $$\operatorname{cv}(\mathcal{M}\otimes\mathcal{N})=\operatorname{cv}(\mathcal{M})\,\operatorname{cv}(\mathcal{N})?$$

## Source or original work

    Eric Chitambar, Ian George, Brian Doolittle, and Marius Junge, The Communication Value of a Quantum Channel, first arXiv version, posted September 23, 2021. Section Five, subsection C, page eleven, the unnumbered conjecture immediately before subsection D.

## Definitions and assumptions

    A quantum channel is a complex-linear map between the matrix algebras of its input and output spaces. It preserves the trace, and tensoring it with the identity map on any finite matrix algebra preserves positive semidefiniteness.
    
    For a channel $\Phi$, let $m,n$ range independently over the positive integers. Each input $\rho_x$ is a density operator, so $\rho_x\succeq 0$ and $\operatorname{Tr}(\rho_x)=1$. The decoding measurement ranges over all output positive operator-valued measures $\{E_y\}_{y=1}^n$, with $E_y\succeq 0$ and $\sum_{y=1}^n E_y=I$. The unassisted communication value is
    $$\operatorname{cv}(\Phi)=\sup_{m,n\ge 1}\ \sup_{\{\rho_x\},\,\{E_y\}}\sum_{y=1}^{n}\max_{1\le x\le m}\operatorname{Tr}\bigl(E_y\,\Phi(\rho_x)\bigr).$$
    
    The tensor-product channel acts from $A\otimes C$ to $B\otimes D$ and is specified on simple tensors by $(\mathcal{M}\otimes\mathcal{N})(X\otimes Y)=\mathcal{M}(X)\otimes\mathcal{N}(Y)$. Its states and measurements range over the full joint input and output spaces, respectively.
