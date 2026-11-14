import ShexLean.Shex2025Inheritance.Complexity.Hardness
import ShexLean.Shex2017Schemas.Algorithm2
import ShexLean.Shex2017Schemas.Lemma2

/-!
The lower bounds of `Hardness.lean`, for the schemas
of the 2017 paper (Boneva, Labra Gayo, Prud'hommeaux,
"Semantics and Validation of Shapes Schemas for RDF").

The 2017 language has `NOT` (rule se-shape-not) and no `extends`.
Its rule se-neig-descr asks the *full* neighbourhood to match the triple expression.
Thus, a neighbourhood description acts as a closed shape, and the reduction is even simpler:

```
def(Any) = {a}                                          (a ValueDescr)
cover    = q@Any ; (eC₁ | … | eC_k)[0; *]               (a NeigDescr)
def(L)   = cover          (a, L) ∈ MTyping  ↔  the instance is solvable
def(L′)  = NOT cover      (a, L′) ∈ MTyping ↔  the instance is not solvable
```

The schema with `NOT` has the stratification
`str(Any) = 1`, `str(L′) = 2` (Definition 3 of 2017).
Thus, validation for the 2017 schemas is NP-hard (with no `NOT`) and coNP-hard (with `NOT`).

The 2017 paper makes no claim about the complexity of validation.
The problem in Proposition 2 of the 2025 paper does not come from `extends`.
It comes from `NOT`, which is already in the 2017 language.

The proof computes the maximal typing with Algorithm 2 (`prove_correct` of
`ShexLean/Shex2017Schemas/Algorithm2.lean`), which is proved equal to it.
-/

namespace ShexLean.Complexity2017

open ShexLean.Inheritance.Complexity

/-! ### The encoding in the 2017 syntax -/

/-- `p_{j₁}@Any ; … ; p_{jᵣ}@Any ; EMPTY` for the list `[j₁, …, jᵣ]`. -/
def listExpr (L : List ℕ) : TExpr :=
  L.foldr (fun j acc => .eachOf (.tPattern {predOf j} labelAny) acc) .empty

def setExpr (C : Finset ℕ) : TExpr := listExpr (C.sort (· ≤ ·))

/-- `eC₁ | … | eC_k`.
The empty disjunction is `r@Any`, which matches no part of the graph. -/
def choiceExpr : List (Finset ℕ) → TExpr
  | [] => .tPattern {predR} labelAny
  | C :: Cs => .someOf (setExpr C) (choiceExpr Cs)

/-- `q@Any ; (eC₁ | … | eC_k)[0; *]`. -/
def coverExpr (I : ExactCover) : TExpr :=
  .eachOf (.tPattern {predQ} labelAny) (.rep (choiceExpr I.sets) 0 none)

def posBody (I : ExactCover) : ShExpr := .neigDescr (coverExpr I)

def negBody (I : ExactCover) : ShExpr := .not (.neigDescr (coverExpr I))

/-- The value description `{a}`: the node `a` satisfies it. -/
def anyDef : ShExpr := .valueDescr {.iri "a"}

/-- The 2017 schema with the labels `Any` and `L`. -/
def schemaOf (body : ShExpr) : Schema where
  labels := {labelAny, labelL}
  shapeDef := fun ℓ => if ℓ = labelL then body else anyDef

theorem shapeDef_L (body : ShExpr) : (schemaOf body).shapeDef labelL = body := by
  simp [schemaOf]

theorem shapeDef_any (body : ShExpr) : (schemaOf body).shapeDef labelAny = anyDef := by
  simp [schemaOf, labelAny_ne_labelL]

theorem mem_labels {body : ShExpr} {ℓ : Label} :
    ℓ ∈ (schemaOf body).labels ↔ ℓ = labelAny ∨ ℓ = labelL := by
  simp [schemaOf]

/-! ### The dependencies of the encoding -/

/-- Each label that a triple expression refers to is `Any`. -/
def AllAny (e : TExpr) : Prop :=
  ∀ b z, (z ∈ (TExpr.depsAux b e).1 ∨ z ∈ (TExpr.depsAux b e).2) → z = labelAny

theorem allAny_tPattern (P : PropSet) : AllAny (.tPattern P labelAny) := by
  intro b z h
  cases b <;> simpa [TExpr.depsAux] using h

theorem allAny_empty : AllAny .empty := by
  intro b z h
  simp at h

theorem allAny_eachOf {e1 e2 : TExpr} (h1 : AllAny e1) (h2 : AllAny e2) :
    AllAny (.eachOf e1 e2) := by
  intro b z h
  simp only [Finset.mem_union] at h
  rcases h with (h | h) | (h | h)
  · exact h1 b z (Or.inl h)
  · exact h2 b z (Or.inl h)
  · exact h1 b z (Or.inr h)
  · exact h2 b z (Or.inr h)

theorem allAny_someOf {e1 e2 : TExpr} (h1 : AllAny e1) (h2 : AllAny e2) :
    AllAny (.someOf e1 e2) := by
  intro b z h
  simp only [Finset.mem_union] at h
  rcases h with (h | h) | (h | h)
  · exact h1 b z (Or.inl h)
  · exact h2 b z (Or.inl h)
  · exact h1 b z (Or.inr h)
  · exact h2 b z (Or.inr h)

theorem allAny_rep {e : TExpr} (h : AllAny e) (m : ℕ) (M : Option ℕ) : AllAny (.rep e m M) := by
  intro b z hz
  exact h b z (by simpa [TExpr.depsAux] using hz)

theorem allAny_listExpr : ∀ L : List ℕ, AllAny (listExpr L)
  | [] => allAny_empty
  | _ :: L => allAny_eachOf (allAny_tPattern _) (allAny_listExpr L)

theorem allAny_choiceExpr : ∀ Cs : List (Finset ℕ), AllAny (choiceExpr Cs)
  | [] => allAny_tPattern _
  | _ :: Cs => allAny_someOf (allAny_listExpr _) (allAny_choiceExpr Cs)

theorem allAny_coverExpr (I : ExactCover) : AllAny (coverExpr I) :=
  allAny_eachOf (allAny_tPattern _) (allAny_rep (allAny_choiceExpr _) _ _)

theorem subset_of_allAny {e : TExpr} (h : AllAny e) (b : Bool) :
    (TExpr.depsAux b e).1 ∪ (TExpr.depsAux b e).2 ⊆ {labelAny} := by
  intro z hz
  rw [Finset.mem_union] at hz
  exact Finset.mem_singleton.mpr (h b z hz)

/-- The definitions refer only to `Any`. -/
theorem deps_subset (body : ShExpr) (hb : body.posDeps ∪ body.negDeps ⊆ {labelAny}) (ℓ : Label) :
    ((schemaOf body).shapeDef ℓ).posDeps ∪ ((schemaOf body).shapeDef ℓ).negDeps ⊆ {labelAny} := by
  simp only [schemaOf]
  split_ifs
  · exact hb
  · simp [anyDef]

theorem posBody_deps (I : ExactCover) : (posBody I).posDeps ∪ (posBody I).negDeps ⊆ {labelAny} :=
  subset_of_allAny (allAny_coverExpr I) false

theorem negBody_deps (I : ExactCover) : (negBody I).posDeps ∪ (negBody I).negDeps ⊆ {labelAny} :=
  subset_of_allAny (allAny_coverExpr I) true

theorem Any_mem_deps (body : ShExpr) (h : labelAny ∈ body.posDeps ∪ body.negDeps) :
    labelAny ∈ ((schemaOf body).shapeDef labelL).posDeps ∪ ((schemaOf body).shapeDef labelL).negDeps := by
  rw [shapeDef_L]; exact h

theorem posBody_Any (I : ExactCover) : labelAny ∈ (posBody I).posDeps ∪ (posBody I).negDeps := by
  simp [posBody, coverExpr, ShExpr.posDeps, ShExpr.negDeps, ShExpr.depsAux, TExpr.depsAux]

theorem negBody_Any (I : ExactCover) : labelAny ∈ (negBody I).posDeps ∪ (negBody I).negDeps := by
  simp [negBody, coverExpr, ShExpr.posDeps, ShExpr.negDeps, ShExpr.depsAux, TExpr.depsAux]

/-! ### The schema is closed and stratified -/

theorem closed (body : ShExpr) (hb : body.posDeps ∪ body.negDeps ⊆ {labelAny}) :
    (schemaOf body).Closed := by
  intro ℓ _ z hz
  have := Finset.mem_singleton.mp (deps_subset body hb ℓ hz)
  rw [this]
  exact mem_labels.mpr (Or.inl rfl)

/-- The stratification `str(Any) = 1`, `str(L) = 2` (Definition 3 of 2017). -/
def stratOf (body : ShExpr) (hb : body.posDeps ∪ body.negDeps ⊆ {labelAny}) :
    Strat (schemaOf body) where
  k := 2
  str := fun ℓ => if ℓ = labelL then 2 else 1
  mem_range := by
    intro ℓ _
    split_ifs <;> omega
  neg_strict := by
    intro L1 _ L2 h
    have hL2 : L2 = labelAny :=
      Finset.mem_singleton.mp (deps_subset body hb L1 (Finset.mem_union_right _ h))
    subst hL2
    by_cases hL1 : L1 = labelL
    · simp [hL1, labelAny_ne_labelL]
    · exfalso
      have hdef : (schemaOf body).shapeDef L1 = anyDef := by simp [schemaOf, hL1]
      unfold DepNeg at h
      rw [hdef] at h
      simp [anyDef, ShExpr.negDeps, ShExpr.depsAux] at h
  pos_le := by
    intro L1 _ L2 h
    have hL2 : L2 = labelAny :=
      Finset.mem_singleton.mp (deps_subset body hb L1 (Finset.mem_union_left _ h))
    subst hL2
    simp only [labelAny_ne_labelL, ↓reduceIte]
    split_ifs <;> omega

/-! ### Matching `cover` -/

section Matching

variable {G : Graph} {τ : Typing}

theorem matches_listExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    ∀ L : List ℕ, L.Nodup → ∀ N ⊆ elemTriples I,
      (Matches G τ N (listExpr L) ↔ N = (L.map tripleOf).toFinset) := by
  intro L
  induction L with
  | nil =>
      intro _ N _
      simp [listExpr, Matches]
  | cons j L ih =>
      intro hnd N hN
      have hjL : j ∉ L := (List.nodup_cons.mp hnd).1
      have hnd' : L.Nodup := (List.nodup_cons.mp hnd).2
      simp only [listExpr, List.foldr_cons, Matches]
      rw [show L.foldr (fun j acc => TExpr.eachOf (.tPattern {predOf j} labelAny) acc) .empty =
        listExpr L from rfl]
      constructor
      · rintro ⟨N1, N2, ⟨hdisj, hunion⟩, ⟨s, p, o, hN1, hp, _⟩, h2⟩
        rw [Finset.mem_singleton] at hp
        subst hp
        have hN2 : N2 ⊆ elemTriples I := by
          rw [hunion] at hN; exact Finset.union_subset_right hN
        have hmem : (⟨s, predOf j, o⟩ : Triple) ∈ elemTriples I := by
          rw [hunion] at hN
          exact Finset.union_subset_left hN (by rw [hN1]; exact Finset.mem_singleton_self _)
        obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem
        have hjj : j' = j := predOf_injective (congrArg Triple.pred hj')
        subst hjj
        rw [hunion, hN1, ← hj', (ih hnd' N2 hN2).mp h2, List.map_cons, List.toFinset_cons,
          Finset.insert_eq]
      · intro hNeq
        refine ⟨{tripleOf j}, (L.map tripleOf).toFinset, ⟨?_, ?_⟩,
          ⟨subjA, predOf j, nodeA, rfl, Finset.mem_singleton_self _, hτ⟩, ?_⟩
        · rw [Finset.disjoint_singleton_left]
          intro h
          obtain ⟨j', hj', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
          exact hjL (tripleOf_injective heq ▸ hj')
        · rw [hNeq, List.map_cons, List.toFinset_cons, Finset.insert_eq]
        · have hsub : (L.map tripleOf).toFinset ⊆ elemTriples I := by
            intro t ht
            apply hN
            rw [hNeq, List.map_cons, List.toFinset_cons]
            exact Finset.mem_insert_of_mem ht
          exact (ih hnd' _ hsub).mpr rfl

theorem matches_setExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) (C : Finset ℕ)
    {N : Finset Triple} (hN : N ⊆ elemTriples I) :
    Matches G τ N (setExpr C) ↔ N = C.image tripleOf := by
  unfold setExpr
  have h : ((C.sort (· ≤ ·)).map tripleOf).toFinset = C.image tripleOf := by
    ext t; simp [Finset.mem_sort]
  rw [matches_listExpr hτ I _ (Finset.sort_nodup _ _) N hN, h]

theorem matches_choiceExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    ∀ Cs : List (Finset ℕ), ∀ {N : Finset Triple}, N ⊆ elemTriples I →
      (Matches G τ N (choiceExpr Cs) ↔ ∃ C ∈ Cs, N = C.image tripleOf) := by
  intro Cs
  induction Cs with
  | nil =>
      intro N hN
      simp only [choiceExpr, Matches, List.not_mem_nil, false_and, exists_false, iff_false]
      rintro ⟨s, p, o, hN1, hp, _⟩
      rw [Finset.mem_singleton] at hp
      subst hp
      have hmem : (⟨s, predR, o⟩ : Triple) ∈ elemTriples I :=
        hN (by rw [hN1]; exact Finset.mem_singleton_self _)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact predOf_ne_predR j (congrArg Triple.pred hj)
  | cons C Cs ih =>
      intro N hN
      simp only [choiceExpr, Matches, List.mem_cons]
      rw [matches_setExpr hτ I C hN, ih hN]
      constructor
      · rintro (h | ⟨C', hC', h⟩)
        · exact ⟨C, Or.inl rfl, h⟩
        · exact ⟨C', Or.inr hC', h⟩
      · rintro ⟨C', hC' | hC', h⟩
        · subst hC'; exact Or.inl h
        · exact Or.inr ⟨C', hC', h⟩

theorem matches_rep_iff (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    Matches G τ (elemTriples I) (.rep (choiceExpr I.sets) 0 none) ↔ I.Solvable := by
  simp only [Matches]
  constructor
  · rintro ⟨Ns, ⟨hpw, hunion⟩, -, -, hall⟩
    have hparts : ∀ Ni ∈ Ns, ∃ C, C ∈ I.sets ∧ Ni = C.image tripleOf := by
      intro Ni hNi
      have hsub : Ni ⊆ elemTriples I :=
        InheritanceCore.DisjointUnionList.subset_of_mem ⟨hpw, hunion⟩ hNi
      obtain ⟨C, hC, h⟩ := (matches_choiceExpr hτ I I.sets hsub).mp (hall Ni hNi)
      exact ⟨C, hC, h⟩
    obtain ⟨sel, hsel, rfl⟩ := exists_list_of_forall _ _ Ns hparts
    refine ⟨sel, hsel, ?_, ?_⟩
    · refine List.Pairwise.of_map (Finset.image tripleOf) ?_ hpw
      intro a b h
      exact (Finset.disjoint_image tripleOf_injective).mp h
    · rw [foldr_union_map_image] at hunion
      exact Finset.image_injective tripleOf_injective hunion.symm
  · rintro ⟨sel, hsel, hpw, hunion⟩
    refine Matches.rep_of G τ (sel.map (Finset.image tripleOf)) ?_ ?_ ?_ (Nat.zero_le _)
      (fun _ h => by cases h)
    rotate_left
    · refine List.Pairwise.map _ ?_ hpw
      intro a b h
      exact (Finset.disjoint_image tripleOf_injective).mpr h
    · rw [foldr_union_map_image, hunion]; rfl
    · intro Ni hNi
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hNi
      have hCsub : C ⊆ Finset.range I.m := hunion ▸ subset_foldr_union (α := ℕ) hC
      have hsub : C.image tripleOf ⊆ elemTriples I := Finset.image_subset_image hCsub
      exact (matches_choiceExpr hτ I I.sets hsub).mpr ⟨C, hsel C hC, rfl⟩

/-- **The key lemma.**
The neighbourhood of `a` matches `cover` if and only if the instance is solvable. -/
theorem matches_cover_iff (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    Matches G τ (graphOf I) (coverExpr I) ↔ I.Solvable := by
  rw [← matches_rep_iff (G := G) hτ I]
  simp only [coverExpr]
  conv_lhs => simp only [Matches]
  constructor
  · rintro ⟨M1, M2, ⟨hdisj, hunion⟩, ⟨s, p, o, hM1, hp, _⟩, h2⟩
    rw [Finset.mem_singleton] at hp
    subst hp
    have hmem : (⟨s, predQ, o⟩ : Triple) ∈ graphOf I := by
      rw [hunion, hM1]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hQ : (⟨s, predQ, o⟩ : Triple) = tripleQ := by
      rcases mem_graphOf.mp hmem with h | ⟨j, -, hj⟩
      · exact h
      · exact absurd (congrArg Triple.pred hj).symm (predOf_ne_predQ j)
    rw [hQ] at hM1
    have hnot : tripleQ ∉ M2 := Finset.disjoint_singleton_left.mp (hM1 ▸ hdisj)
    have hM2 : M2 = elemTriples I := by
      have h := hunion
      rw [graphOf_eq, hM1] at h
      ext t
      constructor
      · intro ht
        have : t ∈ insert tripleQ (elemTriples I) := by
          rw [h]; exact Finset.mem_union_right _ ht
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact absurd ht hnot
        · exact h'
      · intro ht
        have : t ∈ ({tripleQ} : Finset Triple) ∪ M2 := by
          rw [← h]; exact Finset.mem_insert_of_mem ht
        rcases Finset.mem_union.mp this with h' | h'
        · rw [Finset.mem_singleton] at h'
          subst h'
          exact absurd ht (tripleQ_not_mem_image _)
        · exact h'
    rw [← hM2]
    exact h2
  · intro h
    refine ⟨{tripleQ}, elemTriples I, ⟨?_, ?_⟩,
      ⟨subjA, predQ, nodeA, rfl, Finset.mem_singleton_self _, hτ⟩, h⟩
    · exact Finset.disjoint_singleton_left.mpr (tripleQ_not_mem_image _)
    · rw [graphOf_eq, Finset.insert_eq]

end Matching

/-! ### The maximal typing, computed with Algorithm 2 -/

theorem objsOf_neigh_graphOf (I : ExactCover) : objsOf (neigh (graphOf I) nodeA) = {nodeA} := by
  rw [neigh_graphOf]
  ext o
  unfold objsOf
  rw [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact obj_of_mem_graphOf ht
  · rintro rfl; exact ⟨tripleQ, Finset.mem_insert_self _ _, rfl⟩

/-- `(a, L) ∈ MTyping` if and only if `a` satisfies
`def(L)` for a typing `τ₀` that contains `(a, Any)`.
Algorithm 2 computes this: the only dependency of `(a, L)` is `(a, Any)`, and `a ∈ {a}`. -/
theorem L_mem_MTyping_iff (body : ShExpr) (hb : body.posDeps ∪ body.negDeps ⊆ {labelAny})
    (hAny : labelAny ∈ body.posDeps ∪ body.negDeps) (I : ExactCover) :
    ∃ τ₀ : Typing, (nodeA, labelAny) ∈ τ₀ ∧
      ((nodeA, labelL) ∈ MTyping (graphOf I) (schemaOf body) (stratOf body hb) ↔
        Satisfies (graphOf I) τ₀ nodeA body) := by
  set S := schemaOf body
  set G := graphOf I
  set U := G.nodes ×ˢ S.labels with hU
  have hLU : (nodeA, labelL) ∈ U :=
    Finset.mem_product.mpr ⟨nodeA_mem_nodes I, mem_labels.mpr (Or.inr rfl)⟩
  have hAU : (nodeA, labelAny) ∈ U :=
    Finset.mem_product.mpr ⟨nodeA_mem_nodes I, mem_labels.mpr (Or.inl rfl)⟩
  have hne : (nodeA, labelAny) ∉ insert (nodeA, labelL) (∅ : Finset Assoc) := by
    simp [labelAny_ne_labelL]
  refine ⟨proveDep S G U nodeA labelL ∅ ∪ insert (nodeA, labelL) ∅, ?_, ?_⟩
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_, hAU⟩, hne⟩
      unfold depSet
      refine Finset.mem_product.mpr ⟨?_, Any_mem_deps body hAny⟩
      rw [objsOf_neigh_graphOf]
      exact Finset.mem_singleton_self _
    · rw [proveAux_unfold hne hAU, shapeDef_any]
      simp [anyDef, Satisfies, nodeA]
  · rw [← prove_correct S (stratOf body hb) (closed body hb) G nodeA labelL
      (mem_labels.mpr (Or.inr rfl))]
    unfold prove
    rw [proveAux_unfold (Finset.notMem_empty _) hLU, shapeDef_L]

/-- **Reduction 1, 2017.**
With `def(L) = cover`, `(a, L) ∈ MTyping` if and only if the instance is solvable. -/
theorem pos_correct (I : ExactCover) :
    (nodeA, labelL) ∈ MTyping (graphOf I) (schemaOf (posBody I)) (stratOf _ (posBody_deps I)) ↔
      I.Solvable := by
  obtain ⟨τ₀, hτ, hiff⟩ := L_mem_MTyping_iff _ (posBody_deps I) (posBody_Any I) I
  rw [hiff]
  show Matches (graphOf I) τ₀ (neigh (graphOf I) nodeA) (coverExpr I) ↔ _
  rw [neigh_graphOf]
  exact matches_cover_iff hτ I

/-- **Reduction 2, 2017.**
With `def(L) = NOT cover`, `(a, L) ∈ MTyping` if and only if the instance is not solvable. -/
theorem neg_correct (I : ExactCover) :
    (nodeA, labelL) ∈ MTyping (graphOf I) (schemaOf (negBody I)) (stratOf _ (negBody_deps I)) ↔
      ¬ I.Solvable := by
  obtain ⟨τ₀, hτ, hiff⟩ := L_mem_MTyping_iff _ (negBody_deps I) (negBody_Any I) I
  rw [hiff]
  show ¬ Matches (graphOf I) τ₀ (neigh (graphOf I) nodeA) (coverExpr I) ↔ _
  rw [neigh_graphOf]
  exact not_congr (matches_cover_iff hτ I)

/-- **Validation for the 2017 schemas is NP-hard** (with no `NOT`), for each stratification. -/
theorem validation2017_NP_hard (I : ExactCover) :
    (∀ str : Strat (schemaOf (posBody I)), query ⊆ MTyping (graphOf I) (schemaOf (posBody I)) str) ↔
      I.Solvable := by
  constructor
  · intro h
    exact (pos_correct I).mp (Finset.singleton_subset_iff.mp (h _))
  · intro h str
    rw [lemma2 _ (closed _ (posBody_deps I)) str (stratOf _ (posBody_deps I))]
    exact Finset.singleton_subset_iff.mpr ((pos_correct I).mpr h)

/-- **Validation for the 2017 schemas is coNP-hard** (with `NOT`), for each stratification. -/
theorem validation2017_coNP_hard (I : ExactCover) :
    (∀ str : Strat (schemaOf (negBody I)), query ⊆ MTyping (graphOf I) (schemaOf (negBody I)) str) ↔
      ¬ I.Solvable := by
  constructor
  · intro h
    exact (neg_correct I).mp (Finset.singleton_subset_iff.mp (h _))
  · intro h str
    rw [lemma2 _ (closed _ (negBody_deps I)) str (stratOf _ (negBody_deps I))]
    exact Finset.singleton_subset_iff.mpr ((neg_correct I).mpr h)

end ShexLean.Complexity2017
