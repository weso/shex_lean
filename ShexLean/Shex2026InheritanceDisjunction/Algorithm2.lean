import ShexLean.Shex2026InheritanceDisjunction.Locality
import ShexLean.InheritanceCore.Algorithm2

/-!
§5: the recursive validation algorithm for the 2026 exploration
(disjunctive `extends`), and the proof that it is correct.

> In [4], the authors also present a recursive algorithm that computes only a portion
> of `τmax(G, S)` that is relevant for the validation task.
> This algorithm also works for ShEx with inheritance.

The algorithm and the proof are generic.
They are in `ShexLean/InheritanceCore/Algorithm2.lean`.
They apply to this development through two instances:

* `InheritanceSemantics`, in `ShexLean/Shex2026InheritanceDisjunction/Proposition1.lean`.
* `LocalSemantics`, in `ShexLean/Shex2026InheritanceDisjunction/Locality.lean`.
-/

namespace ShexLean.InheritanceDisjunction

open ShexLean.InheritanceCore hiding Schema

/-- **The recursive validation algorithm is correct.**
`prove S G n z` decides `(n, z) ∈ τ_max(S,σ,G)` (Definition 8).
It does not use the stratification `σ`. -/
theorem prove_correct {S : Schema} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (n : RDFNode) (z : Label) :
    prove S G n z = true ↔ (n, z) ∈ Typing8 G S strat :=
  InheritanceCore.prove_correct hAcyclic hWFExtra hNEF hDClosed strat G n z

/-- The recursive algorithm and Algorithm 1 give the same answer for each pair. -/
theorem prove_eq_algorithm1 {S : Schema} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (n : RDFNode) (z : Label) :
    prove S G n z = true ↔ (n, z) ∈ Algorithm1 G S strat := by
  rw [algorithm1_correct G S strat hAcyclic hWFExtra hNEF hDClosed]
  exact prove_correct hAcyclic hWFExtra hNEF hDClosed strat G n z

end ShexLean.InheritanceDisjunction
