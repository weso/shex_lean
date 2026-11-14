import ShexLean.InheritanceCore.Algorithm1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
The number of local checks that Algorithm 1 does.

Algorithm 1 (`ShexLean/InheritanceCore/Algorithm1.lean`) asks
the local check `S'.locallyCorrect G current p` (Definition
4) for each pair of the current typing, at each step.
Here, the local check is an *oracle*: each call costs `1`.
The pairs with a label of a lower stratum (`p.2 ∈ Lo`) do not call
the oracle, because the test `p.2 ∈ Lo ∨ …` stops at `p.2 ∈ Lo`.

**The result** (`oracleCalls_le`): Algorithm 1 calls the
oracle at most `U²` times, where `U = |Nodes(G)| · |Y ∪ X|`
is the number of possible node-type associations.
The bound does not depend on the number `k` of strata.
The reason is that each step of a stratum asks only about the labels of that stratum.

With `Algorithm1 = τ_max` (`algorithm1_correct`), this tells that
validation is in `P^C`, where `C` is the complexity of the local check.
For the fragment with no `not` and no `restr(x)`, the local check is in NP.
Thus, validation is in `P^NP` in this fragment.
(`ShexLean/Shex2025Inheritance/Complexity/Certificate.lean` proves the stronger result: NP.)
With `not`, the local check is a Boolean combination
of NP checks, if `not` is not below a `restr(x)`.
Thus, validation is in `P^NP` again.
This file proves only the count of the oracle calls.
-/

namespace ShexLean.InheritanceCore

variable {E : Type} [ShapeSyntax E] [InheritanceSemantics E]

/-- The oracle calls of one `refineStep`: one for each pair with a label outside `Lo`. -/
def stepCalls (Lo : Finset Label) (current : Typing) : ℕ :=
  (current.filter (fun p => p.2 ∉ Lo)).card

/-- The oracle calls of one stratum (`refine1`): the calls of each of its iterations. -/
noncomputable def calls1 (S' : Schema E) (G : Graph) (Lo : Finset Label) (T : Typing) : ℕ :=
  ∑ j ∈ Finset.range (bigStart S' G Lo T).card,
    stepCalls Lo ((refineStep S' G Lo)^[j] (bigStart S' G Lo T))

/-- The oracle calls of the strata `1, …, i` (`refineAlg`). -/
noncomputable def callsAlg (S : Schema E) (strat : Label → ℕ) (G : Graph) : ℕ → ℕ
  | 0 => 0
  | i + 1 => callsAlg S strat G i +
      calls1 (S.stratRestrict strat (i + 1)) G (S.stratum strat i) (refineAlg S strat G i)

/-- The oracle calls of Algorithm 1. -/
noncomputable def oracleCalls (G : Graph) (S : Schema E) (strat : Stratification S) : ℕ :=
  callsAlg S strat.strat G strat.k

theorem iterate_refineStep_subset (S' : Schema E) (G : Graph) (Lo : Finset Label)
    (T : Typing) : ∀ j, (refineStep S' G Lo)^[j] T ⊆ T := by
  intro j
  induction j with
  | zero => exact Finset.Subset.refl _
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (refineStep_subset S' G Lo _).trans ih

omit [ShapeSyntax E] [InheritanceSemantics E] in
theorem card_univTyping_filter (S' : Schema E) (G : Graph) (Lo : Finset Label) :
    ((S'.univTyping G).filter (fun p => p.2 ∉ Lo)).card =
      G.nodes.card * ((S'.Y ∪ S'.X) \ Lo).card := by
  have : (S'.univTyping G).filter (fun p => p.2 ∉ Lo) = G.nodes ×ˢ ((S'.Y ∪ S'.X) \ Lo) := by
    ext ⟨n, z⟩
    simp only [Schema.univTyping, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_union]
    tauto
  rw [this, Finset.card_product]

omit [ShapeSyntax E] [InheritanceSemantics E] in
theorem bigStart_subset_univ (S' : Schema E) (G : Graph) (Lo : Finset Label) (T : Typing) :
    bigStart S' G Lo T ⊆ S'.univTyping G :=
  Finset.filter_subset _ _

/-- One stratum calls the oracle at most `|bigStart| · |Nodes(G)| · |new labels|` times. -/
theorem calls1_le (S' : Schema E) (G : Graph) (Lo : Finset Label) (T : Typing) :
    calls1 S' G Lo T ≤
      (S'.univTyping G).card * (G.nodes.card * ((S'.Y ∪ S'.X) \ Lo).card) := by
  unfold calls1
  have hstep : ∀ j ∈ Finset.range (bigStart S' G Lo T).card,
      stepCalls Lo ((refineStep S' G Lo)^[j] (bigStart S' G Lo T)) ≤
        G.nodes.card * ((S'.Y ∪ S'.X) \ Lo).card := by
    intro j _
    unfold stepCalls
    rw [← card_univTyping_filter]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨bigStart_subset_univ S' G Lo T (iterate_refineStep_subset S' G Lo _ j hp1), hp2⟩
  have := Finset.sum_le_card_nsmul _ _ _ hstep
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ (Finset.card_le_card (bigStart_subset_univ S' G Lo T)))

omit [ShapeSyntax E] in
theorem card_univTyping_stratRestrict_le (S : Schema E) (strat : Label → ℕ) (i : ℕ)
    (G : Graph) : ((S.stratRestrict strat i).univTyping G).card ≤
      G.nodes.card * (S.Y ∪ S.X).card := by
  unfold Schema.univTyping
  rw [Finset.card_product, Schema.stratRestrict_YX_eq_stratum]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))

/-- The calls of the strata `1, …, i` are at most `U · |Nodes(G)| · |labels of the strata ≤ i|`. -/
theorem callsAlg_le (S : Schema E) (strat : Label → ℕ) (G : Graph) :
    ∀ i, callsAlg S strat G i ≤
      (G.nodes.card * (S.Y ∪ S.X).card) * (G.nodes.card * (S.stratum strat i).card) := by
  intro i
  induction i with
  | zero => simp [callsAlg]
  | succ i ih =>
      simp only [callsAlg]
      have h1 := calls1_le (S.stratRestrict strat (i + 1)) G (S.stratum strat i)
        (refineAlg S strat G i)
      rw [Schema.stratRestrict_YX_eq_stratum] at h1
      have h2 := card_univTyping_stratRestrict_le S strat (i + 1) G
      have hsub : S.stratum strat i ⊆ S.stratum strat (i + 1) := Schema.stratum_mono (Nat.le_succ i)
      have hcard : (S.stratum strat (i + 1)).card =
          (S.stratum strat i).card + (S.stratum strat (i + 1) \ S.stratum strat i).card := by
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub
        omega
      set U := G.nodes.card * (S.Y ∪ S.X).card
      set N := G.nodes.card
      have h3 : calls1 (S.stratRestrict strat (i + 1)) G (S.stratum strat i) (refineAlg S strat G i)
          ≤ U * (N * (S.stratum strat (i + 1) \ S.stratum strat i).card) :=
        h1.trans (Nat.mul_le_mul_right _ h2)
      rw [hcard, Nat.mul_add, Nat.mul_add]
      omega

/-- **Algorithm 1 calls the local-check oracle at
most `U²` times**, with `U = |Nodes(G)| · |Y ∪ X|`.
The bound does not depend on the number of strata. -/
theorem oracleCalls_le (G : Graph) (S : Schema E) (strat : Stratification S) :
    oracleCalls G S strat ≤ (G.nodes.card * (S.Y ∪ S.X).card) ^ 2 := by
  unfold oracleCalls
  refine (callsAlg_le S strat.strat G strat.k).trans ?_
  have : (S.stratum strat.strat strat.k).card ≤ (S.Y ∪ S.X).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc _ ≤ (G.nodes.card * (S.Y ∪ S.X).card) * (G.nodes.card * (S.Y ∪ S.X).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    _ = _ := (sq _).symm

end ShexLean.InheritanceCore
