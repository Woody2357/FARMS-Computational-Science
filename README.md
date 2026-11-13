<div align="center">

<img src="website/assets/mark.svg" width="56" alt="FARMS">

# FARMS for Computational Science

### A Verifiable Foundation for Automated Computational Science

**Di Wu · Ling Liang · Haizhao Yang<sup>✉</sup>**

University of Maryland, College Park · The University of Tennessee, Knoxville

<sup>✉</sup> Corresponding author

**[📄 Paper](https://arxiv.org/abs/2610.40560)** &nbsp; · &nbsp; **[🌐 Project Website](https://woody2357.github.io/FARMS-Computational-Science/)** &nbsp; · &nbsp; **[❞ Citation](#citation)**

<img src="website/assets/research-banner.svg" width="100%" alt="Make the mathematics reusable. FARMS connects source context, faithful formal statements and computational use.">

</div>

## Overview

**A formula alone does not tell you when an algorithm can be trusted.** Its guarantee depends on mathematical objects, assumptions, sampling rules and error measures. FARMS brings this context into a formal representation that can be inspected and reused.

**FARMS**—**F**aithful **A**lignment and **R**epresentation of **M**athematical **S**tatements—connects mathematical literature to scientific computing through source preparation, reusable representations and semantic review. Selected statements support computational applications through Lean-checked implications from explicit source premises.

<div align="center">

| Mathematical targets | Sources | Accepted statements | Computational applications |
| :---: | :---: | :---: | :---: |
| **171** | **4** | **154** | **2** |

</div>

Of 171 targets, **154 (90.1%)** meet the final acceptance criteria and **17** are not accepted. Confirmed source inconsistencies are documented and excluded from acceptance. Mean estimated cost per target ranges from **US $0.85 to $2.29** across sources. Acceptance concerns statement construction and source alignment; the source theorem proofs are omitted.

## From literature to reusable mathematics

<a href="website/assets/fig01-framework.pdf"><img src="website/assets/fig01-framework.png" width="100%" alt="FARMS framework: source preparation recovers mathematical context; formalization, compilation and semantic review produce reusable statements across randomized numerical linear algebra and numerical PDEs."></a>

**① Recover context.** Gather the definitions, assumptions and algorithms needed to interpret a source claim.  
**② Preserve meaning.** Make the objects and conditions explicit in Lean, and review the representation against the source. Final acceptance also requires no unresolved review findings or confirmed source inconsistencies.  
**③ Connect to computation.** Use source premises and checked connecting implications to guide numerical accuracy decisions.

[Explore the method and interactive walkthrough →](https://woody2357.github.io/FARMS-Computational-Science/#method)

## Computational applications

<a href="website/assets/fig03-skill.pdf"><img src="website/assets/fig03-skill.png" width="100%" alt="Heat-flow solving and wave-response compression connect source premises to accuracy guarantees through Lean-checked implications."></a>

| | Steady heat flow | Wave-response compression |
| --- | --- | --- |
| **Question** | When is an iterative solve accurate enough? | Can a smaller response library meet a fixed error bound? |
| **Result** | **22 updates** in each of six reported runs | **384 → 128** excitation channels to basis responses |
| **Accuracy** | Relative energy-error target **10⁻⁶** | Absolute energy-error target **0.01** |
| **Mechanism** | A Gaussian sketch supplies a preconditioner; the original system's residual controls stopping. | Energy conservation and a matrix residual bound control error for the prescribed excitation family. |
| **Explore** | [Heat-flow application ↗](https://woody2357.github.io/FARMS-Computational-Science/#heat) | [Wave-response application ↗](https://woody2357.github.io/FARMS-Computational-Science/#wave) |

The wave-response library decreases from **24 to 8.375 MiB** under the stated model assumptions. Connecting proofs establish implications from explicit source premises and application assumptions; they do not supply the omitted proofs of those source statements.

## Formalizations

Browse **all 154 accepted formalizations** with mathematical summaries, assumptions, source locators, exact Lean declarations, and complete downloadable files. The [Formalization Explorer](https://woody2357.github.io/FARMS-Computational-Science/formalizations/) supports text search and filters by domain, source, and statement type.

| Mathematical source | Accepted statements |
| --- | ---: |
| [Drineas–Mahoney](https://woody2357.github.io/FARMS-Computational-Science/formalizations/?source=dm2017) | 27 |
| [Halko–Martinsson–Tropp](https://woody2357.github.io/FARMS-Computational-Science/formalizations/?source=hmt2011) | 31 |
| [Martinsson–Tropp](https://woody2357.github.io/FARMS-Computational-Science/formalizations/?source=mt2020) | 15 |
| [Larsson–Thomée](https://woody2357.github.io/FARMS-Computational-Science/formalizations/?source=larsson_thomee2009) | 81 |

Two statements connect directly to the illustrated applications:

| Statement | Mathematical source | Lean |
| --- | --- | --- |
| [Restricted singular values of Gaussian matrices](https://woody2357.github.io/FARMS-Computational-Science/formalizations/mt2020--thm-rsv-gauss/) | Martinsson–Tropp | [Statement](website/artifacts/mt2020--thm-rsv-gauss.lean) |
| [Energy conservation for the wave equation](https://woody2357.github.io/FARMS-Computational-Science/formalizations/larsson-thomee--thm-11-2/) | Larsson–Thomée, Theorem 11.2 | [Statement](website/artifacts/larsson-thomee--thm-11-2.lean) |

The collection distinguishes definitions from theorem statements with omitted proofs (`sorry`). Four claims with confirmed source inconsistencies are retained separately as [source diagnostics](https://woody2357.github.io/FARMS-Computational-Science/cases/), with explanations and downloadable source claims. They are excluded from the accepted collection; the other nonaccepted outcomes include incomplete or unsuccessful formalizations. Mathematical formulas and Lean files remain readable without JavaScript.

## Why faithfulness matters

**Compilation alone cannot establish that a source claim is true.** The sampling-optimality claim in `basicmult` is false on its stated probability domain. For `A = [1,1]`, `B = [1,−1]ᵀ` and one sample, `AB = 0`:

| Admissible distribution | Sampled product | Expected squared error |
| --- | --- | :---: |
| Norm-proportional `p* = (½,½)` | `+2` or `−2` | **4** |
| Alternative `q = (1,0)` | Always `1` | **1** |

The claimed optimality would require **4 ≤ 1**. The source omits the restriction requiring positive sampling probability for every nonzero matrix contribution. Adding that restriction changes the claim's domain.

Under the same acceptance rule used throughout the collection, this **confirmed source inconsistency blocks acceptance**. The case preserves the source claim for inspection alongside the counterexample.

[Read the counterexample and its Lean representation →](https://woody2357.github.io/FARMS-Computational-Science/cases/sampling-optimality/)

## Citation

[arXiv:2610.40560](https://arxiv.org/abs/2610.40560)

```bibtex
@misc{farms,
  title = {{FARMS}: A Verifiable Foundation for Automated Computational Science},
  author = {Wu, Di and Liang, Ling and Yang, Haizhao},
  archivePrefix = {arXiv},
  eprint = {2610.40560},
  url = {https://arxiv.org/abs/2610.40560}
}
```

[BibTeX](citation.bib) · [Project website](https://woody2357.github.io/FARMS-Computational-Science/)
