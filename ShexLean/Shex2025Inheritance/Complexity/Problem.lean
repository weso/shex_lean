import ShexLean.Shex2025Inheritance.Lemma2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The validation problem of §5 of the 2025 paper, and the sizes of its inputs.

> The validation problem for ShEx is, given a graph `G`, a schema `S` and a typing `τ`
> of `G` by `S`, determine whether `τ ⊆ τmax(S, G)`.

Proposition 2 of the paper tells that this problem is NP-complete.
The files of this directory study this claim:

* `Hardness.lean`: reductions from Exact Cover.
  Validation is NP-hard, and also coNP-hard when the schema can use `not`.
* `Certificate.lean`: certificates for the fragment with no `not` and no restriction `restr(x)`.
  In this fragment, validation is in NP.
* `Cost.lean`: the cost of the certificate check, in an explicit cost model.
* `Oracle.lean`: for the general case, Algorithm 1 makes
  a polynomial number of calls to the local check.

The sizes count the constructors of the syntax.
An IRI, a label and a node count as one symbol.
-/

namespace ShexLean.Inheritance.Complexity

open ShexLean.InheritanceCore hiding Schema

/-! ### The problem -/

/-- The validation problem: `τ ⊆ τ_max(S,σ,G)` for each stratification `σ` of `S`.
By Lemma 2, one stratification is sufficient (`validates_iff`). -/
def Validates (G : Graph) (S : Schema) (τ : Typing) : Prop :=
  ∀ strat : Stratification S, τ ⊆ Typing8 G S strat

/-- The conditions of the results of this development:
`H_S` is acyclic, the invariant (*), no `extends`
below `not`, and each reachable label is declared. -/
structure _root_.ShexLean.InheritanceCore.Schema.WellFormed (S : Schema) : Prop where
  acyclic : S.ExtAcyclic
  wfExtra : S.WellFormedExtra
  nef : S.NotIsExtendsFree
  dClosed : S.DClosed

/-- For a well-formed schema, validation with one stratification is validation with all of them. -/
theorem validates_iff {S : Schema} (hS : S.WellFormed) (strat : Stratification S) (G : Graph)
    (τ : Typing) : Validates G S τ ↔ τ ⊆ Typing8 G S strat := by
  refine ⟨fun h => h strat, fun h strat' => ?_⟩
  rw [lemma2 hS.acyclic hS.wfExtra hS.nef hS.dClosed strat' strat G]
  exact h

/-! ### Sizes -/

/-- The number of constructors of a triple expression. -/
def _root_.ShexLean.InheritanceCore.TripleExpr.size : TripleExpr → ℕ
  | .empty => 1
  | .tc _ _ => 1
  | .choice e1 e2 => 1 + e1.size + e2.size
  | .seq e1 e2 => 1 + e1.size + e2.size
  | .star e => 1 + e.size

/-- The size of a shape: its triple expression, and its `extra` properties. -/
def _root_.ShexLean.InheritanceCore.Shape.size (h : Shape) : ℕ :=
  1 + h.triples.size + (h.extra.getD ∅).card

/-- The number of constructors of a shape expression, with its shapes and `extends` targets. -/
def _root_.ShexLean.Inheritance.ShapeExpr.size : ShapeExpr → ℕ
  | .ofShape h => 1 + h.size
  | .extends xs h => 1 + xs.card + h.size
  | .constraint _ => 1
  | .or s1 s2 => 1 + s1.size + s2.size
  | .and s1 s2 => 1 + s1.size + s2.size
  | .not s => 1 + s.size

/-- The size of a schema: its labels, and the definitions of its labels. -/
def _root_.ShexLean.InheritanceCore.Schema.size (S : Schema) : ℕ :=
  (S.Y ∪ S.X).card + (S.Y ∪ S.X).sum (fun z => (S.shapeDef z).size)

/-- The size of an input `(G, S, τ)` of the validation problem. -/
def inputSize (G : Graph) (S : Schema) (τ : Typing) : ℕ := G.card + S.size + τ.card

/-! ### Fragments -/

/-- A shape expression with no `not`. -/
def _root_.ShexLean.Inheritance.ShapeExpr.NotFree : ShapeExpr → Prop
  | .ofShape _ => True
  | .extends _ _ => True
  | .constraint _ => True
  | .or s1 s2 => s1.NotFree ∧ s2.NotFree
  | .and s1 s2 => s1.NotFree ∧ s2.NotFree
  | .not _ => False

/-- A schema with no `not` in the definitions of its labels. -/
def _root_.ShexLean.InheritanceCore.Schema.NotFree (S : Schema) : Prop :=
  ∀ z ∈ S.Y ∪ S.X, (S.shapeDef z).NotFree

/-- A schema with no restriction `restr(x)` (the `and u`
of `extends X h and u`) on an extendable label. -/
def _root_.ShexLean.InheritanceCore.Schema.NoRestr (S : Schema) : Prop :=
  ∀ x ∈ S.X, (S.shapeDef x).restrOf = none

end ShexLean.Inheritance.Complexity
