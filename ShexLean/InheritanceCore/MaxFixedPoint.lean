import ShexLean.InheritanceCore.Algorithm2

/-!
The maximal typing is a fixed point of the local check.

> `(n, z) ∈ τ_max(S,σ,G)` if and only if `n` is a node of `G`, `z ∈ Y ∪ X`,
> and `(n, z)` is locally correct (Definition 4) for `τ_max(S,σ,G)` itself.

The direction "only if" is Proposition 1.
The direction "if" is the greatest-fixed-point property.
Let `(n, z)` be locally correct for the typing `τ_i` of its stratum `i`.
Then `τ_i ∪ {(n, z)}` is also a correct typing of `S^σ_i`, by local monotonicity.
It agrees with the lower strata, because `z` is at stratum `i`.
Thus, it is a subset of `τ_i`.

The complexity results (`ShexLean/Shex2025Inheritance/Complexity/`) use this lemma.
It reduces the membership in `τ_max` to one local check.
-/

namespace ShexLean.InheritanceCore

variable {E : Type} [ShapeSyntax E] [InheritanceSemantics E] [LocalSemantics E]

/-- The fixed-point property at the stratum of the label. -/
theorem mem_stratTypingSeq_iff_locallyCorrect {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) {n : RDFNode} {z : Label} (hn : n ∈ G.nodes)
    (hz : z ∈ S.Y ∪ S.X) :
    (n, z) ∈ stratTypingSeq S strat.strat G (strat.strat z) ↔
      S.locallyCorrect G (stratTypingSeq S strat.strat G (strat.strat z)) (n, z) := by
  set i := strat.strat z with hi
  have hcorrect := (stratTypingSeq_correct hAcyclic hWFExtra hNEF hDClosed strat G i).2
  constructor
  · intro hmem
    exact (locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hz le_rfl).mp
      (Schema.correctTyping_iff.mp hcorrect (n, z) hmem)
  · intro hLC
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := strat.mem_range z hz; omega⟩
    set T := stratTypingSeq S strat.strat G i ∪ {(n, z)} with hTdef
    have hST : stratTypingSeq S strat.strat G i ⊆ T := Finset.subset_union_left
    have hTneg : ∀ p : Assoc, strat.strat p.2 < i →
        (p ∈ stratTypingSeq S strat.strat G i ↔ p ∈ T) := by
      intro p hp
      refine ⟨fun h => hST h, fun h => ?_⟩
      rcases Finset.mem_union.mp h with h1 | h2
      · exact h1
      · rw [Finset.mem_singleton] at h2
        subst h2
        simp only at hp
        omega
    have hbounds : ∀ {p : Assoc}, p ∈ stratTypingSeq S strat.strat G i →
        p.1 ∈ G.nodes ∧ p.2 ∈ S.Y ∪ S.X ∧ strat.strat p.2 ≤ i :=
      fun h => mem_stratTypingSeq_bounds hAcyclic hWFExtra hNEF hDClosed strat G h
    have hmono : ∀ {p : Assoc}, p.2 ∈ S.Y ∪ S.X → strat.strat p.2 ≤ i →
        S.locallyCorrect G (stratTypingSeq S strat.strat G i) p → S.locallyCorrect G T p := by
      rintro ⟨n', z'⟩ hz'Y hz'i h
      exact locallyCorrect_localMono hAcyclic hWFExtra hNEF hDClosed strat hz'Y hz'i
        (fun p _ hp => hST hp) (fun p _ hp => hTneg p hp) h
    have hCorrect : (S.stratRestrict strat.strat i).CorrectTyping G T := by
      rw [Schema.correctTyping_iff]
      rintro ⟨n', z'⟩ hq
      rcases Finset.mem_union.mp hq with hS | hnew
      · obtain ⟨-, hz'Y, hz'i⟩ := hbounds hS
        rw [locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hz'Y hz'i]
        exact hmono (p := (n', z')) hz'Y hz'i
          ((locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hz'Y hz'i).mp
            (Schema.correctTyping_iff.mp hcorrect (n', z') hS))
      · rw [Finset.mem_singleton] at hnew
        rw [hnew, locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hz le_rfl]
        exact hmono (p := (n, z)) hz le_rfl hLC
    have hSubUniv : T ⊆ (S.stratRestrict strat.strat i).univTyping G := by
      intro p hp
      have hb : p.1 ∈ G.nodes ∧ p.2 ∈ S.Y ∪ S.X ∧ strat.strat p.2 ≤ i := by
        rcases Finset.mem_union.mp hp with hS | hnew
        · exact hbounds hS
        · rw [Finset.mem_singleton] at hnew
          subst hnew
          exact ⟨hn, hz, le_rfl⟩
      exact Finset.mem_product.mpr ⟨hb.1, Schema.mem_stratRestrict_YX.mpr ⟨hb.2.1, hb.2.2⟩⟩
    have hAgree : restrictTyping T (S.stratum strat.strat j) =
        restrictTyping (stratTypingSeq S strat.strat G j) (S.stratum strat.strat j) := by
      ext ⟨n', z'⟩
      rw [mem_restrictTyping, mem_restrictTyping]
      constructor
      · rintro ⟨h, hz'⟩
        have hz'j := (Schema.mem_stratum.mp hz').2
        rcases Finset.mem_union.mp h with hS | hnew
        · exact ⟨(mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G
            (show j ≤ i by omega) (p := (n', z')) hz'j).mp hS, hz'⟩
        · exfalso
          rw [Finset.mem_singleton, Prod.mk.injEq] at hnew
          rw [hnew.2] at hz'j
          omega
      · rintro ⟨h, hz'⟩
        have hz'j := (Schema.mem_stratum.mp hz').2
        exact ⟨Finset.mem_union_left _ ((mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF
          hDClosed strat G (show j ≤ i by omega) (p := (n', z')) hz'j).mpr h), hz'⟩
    have hsub := subset_maxTypingAgreeing hSubUniv hCorrect hAgree
    have hival : stratTypingSeq S strat.strat G i =
        maxTypingAgreeing (S.stratRestrict strat.strat i) G (S.stratum strat.strat j)
          (stratTypingSeq S strat.strat G j) := by
      rw [hj]; rfl
    rw [← hival] at hsub
    exact hsub (Finset.mem_union_right _ (Finset.mem_singleton_self _))

/-- The local check of a label gives the same answer for the
typing of its stratum and for the typing of each later stratum. -/
theorem locallyCorrect_stratTypingSeq_iff {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) {n : RDFNode} {z : Label} (hz : z ∈ S.Y ∪ S.X)
    {j : ℕ} (hzj : strat.strat z ≤ j) :
    S.locallyCorrect G (stratTypingSeq S strat.strat G j) (n, z) ↔
      S.locallyCorrect G (stratTypingSeq S strat.strat G (strat.strat z)) (n, z) := by
  have hiff : ∀ p ∈ depSet S G n z, (p ∈ stratTypingSeq S strat.strat G j ↔
      p ∈ stratTypingSeq S strat.strat G (strat.strat z)) := by
    intro p hp
    exact mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G hzj
      (depSet_bounds hDClosed strat hz hp).2.2
  constructor
  · exact locallyCorrect_localMono hAcyclic hWFExtra hNEF hDClosed strat hz le_rfl
      (fun p hp => (hiff p hp).mp) (fun p hp _ => hiff p hp)
  · exact locallyCorrect_localMono hAcyclic hWFExtra hNEF hDClosed strat hz le_rfl
      (fun p hp => (hiff p hp).mpr) (fun p hp _ => (hiff p hp).symm)

/-- **`τ_max` is a fixed point of the local check.** -/
theorem mem_Typing8_iff {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (n : RDFNode) (z : Label) :
    (n, z) ∈ Typing8 G S strat ↔
      n ∈ G.nodes ∧ z ∈ S.Y ∪ S.X ∧ S.locallyCorrect G (Typing8 G S strat) (n, z) := by
  constructor
  · intro h
    obtain ⟨hn, hz, -⟩ := mem_stratTypingSeq_bounds hAcyclic hWFExtra hNEF hDClosed strat G h
    refine ⟨hn, hz, ?_⟩
    have hk := (strat.mem_range z hz).2
    unfold Typing8 at h ⊢
    rw [locallyCorrect_stratTypingSeq_iff hAcyclic hWFExtra hNEF hDClosed strat G hz hk,
      ← mem_stratTypingSeq_iff_locallyCorrect hAcyclic hWFExtra hNEF hDClosed strat G hn hz]
    exact (mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G hk
      (p := (n, z)) le_rfl).mp h
  · rintro ⟨hn, hz, hLC⟩
    have hk := (strat.mem_range z hz).2
    unfold Typing8 at hLC ⊢
    rw [locallyCorrect_stratTypingSeq_iff hAcyclic hWFExtra hNEF hDClosed strat G hz hk,
      ← mem_stratTypingSeq_iff_locallyCorrect hAcyclic hWFExtra hNEF hDClosed strat G hn hz]
      at hLC
    exact (mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G hk
      (p := (n, z)) le_rfl).mpr hLC

end ShexLean.InheritanceCore
