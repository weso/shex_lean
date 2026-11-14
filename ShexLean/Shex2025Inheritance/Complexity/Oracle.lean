import ShexLean.Shex2025Inheritance.Complexity.Certificate
import ShexLean.Shex2025Inheritance.Algorithm1
import ShexLean.InheritanceCore.OracleCalls

/-!
The general case, with `not`: Algorithm 1 decides
validation with a polynomial number of local checks.

`ShexLean/InheritanceCore/OracleCalls.lean` counts the
calls of Algorithm 1 to the local check (Definition 4).
This file states the result for the 2025 paper, in terms
of the size `N` of the input: at most `(2 · N²)²` calls.

Together with `Hardness.lean`, this gives the picture of Proposition 2:

* With no `not` (and no `restr(x)`): NP-complete (`validation_NP_hard`, `validation_in_NP`).
* With `not`: NP-hard and coNP-hard (`validation_coNP_hard`), thus not in NP unless NP = coNP.
  Validation is in `P^C`, where `C` is the complexity
  of one local check (`validation_oracle_calls`).
-/

namespace ShexLean.Inheritance.Complexity

open ShexLean.InheritanceCore hiding Schema

/-- **Validation with polynomially many local checks.**
For a well-formed schema, `Validates G S τ` is
`τ ⊆ Algorithm1 G S strat`, and Algorithm 1 calls the local check
at most `(2 · N²)²` times, where `N` is the size of the input. -/
theorem validation_oracle_calls {S : Schema} (hS : S.WellFormed) (strat : Stratification S)
    (G : Graph) (τ : Typing) :
    (Validates G S τ ↔ τ ⊆ Algorithm1 G S strat) ∧
      oracleCalls G S strat ≤ (2 * inputSize G S τ ^ 2) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [validates_iff hS strat,
      algorithm1_correct G S strat hS.acyclic hS.wfExtra hS.nef hS.dClosed]
  · refine (oracleCalls_le G S strat).trans (Nat.pow_le_pow_left ?_ 2)
    have h1 := nodes_card_le G
    have h2 := card_YX_le_size S
    have hG : G.card ≤ inputSize G S τ := by unfold inputSize; omega
    have hS' : S.size ≤ inputSize G S τ := by unfold inputSize; omega
    calc G.nodes.card * (S.Y ∪ S.X).card ≤ (2 * inputSize G S τ) * inputSize G S τ :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * inputSize G S τ ^ 2 := by ring

end ShexLean.Inheritance.Complexity
