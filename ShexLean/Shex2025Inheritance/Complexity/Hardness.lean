import ShexLean.Shex2025Inheritance.Complexity.Problem
import ShexLean.Shex2025Inheritance.Locality
import ShexLean.InheritanceCore.MaxFixedPoint
import Mathlib.Data.Finset.Sort

/-!
Lower bounds for the validation problem: two reductions from Exact Cover.

An instance of Exact Cover is a number `m` and a list of sets `C₁, …, C_k ⊆ ℕ`.
It is solvable if some of the sets are pairwise disjoint and their union is `{0, …, m-1}`.
Exact Cover is NP-complete (Karp, 1972).
This file does not prove that fact.

The reduction makes one node `a`, and one triple `(a, pⱼ, a)` for each element `j < m`.
A last triple `(a, q, a)` makes sure that `a` is a node of the graph, also when `m = 0`.
The label `Any` has the constraint `True`.
For each set `C`, the triple expression `eC` is the
sequence of the triple constraints `pⱼ @Any` for `j ∈ C`.
The shape `cover` is `closed ⟨q @Any ; (eC₁ | … | eC_k)*⟩`.
A neighbourhood matches `cover` if and only if the sets of its parts are an exact cover.

* `def(L) := cover` gives `(a, L) ∈ τ_max` if and only if the instance is solvable.
  Thus, validation is NP-hard (`validation_NP_hard`).
* `def(L) := not cover` gives `(a, L) ∈ τ_max` if and only if the instance is not solvable.
  Thus, validation is coNP-hard (`validation_coNP_hard`).
  This schema is well formed and stratified, with `σ(Any) = 1 < σ(L) = 2`.

If validation were in NP, then coNP ⊆ NP, and thus NP = coNP.
Thus, Proposition 2 of the paper ("NP-complete") needs a restriction on `not`, unless NP = coNP.
`Certificate.lean` proves that the fragment with no `not` (and no `restr(x)`) is in NP.

The two reductions do not use `extends`.
Thus, the lower bounds are also true for the schemas of the 2017 paper.
The sizes of the reductions are linear (`size_reduction_le`).
The IRIs `pⱼ` are written in unary, and an IRI counts as one symbol.
-/

namespace ShexLean.Inheritance.Complexity

open ShexLean.InheritanceCore hiding Schema

/-! ### Exact Cover -/

/-- An instance of Exact Cover: the universe `{0, …, m-1}` and a list of sets. -/
structure ExactCover where
  m : ℕ
  sets : List (Finset ℕ)

/-- Some of the sets are pairwise disjoint, and their union is the universe. -/
def ExactCover.Solvable (I : ExactCover) : Prop :=
  ∃ sel : List (Finset ℕ), (∀ C ∈ sel, C ∈ I.sets) ∧ sel.Pairwise Disjoint ∧
    sel.foldr (· ∪ ·) ∅ = Finset.range I.m

/-- The size of an instance: the universe, and each set with its elements. -/
def ExactCover.size (I : ExactCover) : ℕ := I.m + (I.sets.map (fun C => C.card + 1)).sum

/-! ### The encoding -/

/-- The IRI `pⱼ` of the element `j`, in unary. -/
def predOf (j : ℕ) : IRI := String.ofList (List.replicate (j + 1) 'p')

def predQ : IRI := "q"

/-- An IRI that is not in the graph.
The empty disjunction uses it. -/
def predR : IRI := "r"

def nodeA : RDFNode := .iri "a"

def subjA : Subject := .iri "a"

/-- The triple `(a, pⱼ, a)` of the element `j`. -/
def tripleOf (j : ℕ) : Triple := ⟨subjA, predOf j, nodeA⟩

def tripleQ : Triple := ⟨subjA, predQ, nodeA⟩

def labelAny : Label := "Any"

def labelL : Label := "L"

/-- `pⱼ₁ @Any ; … ; pⱼᵣ @Any ; ε` for the list `[j₁, …, jᵣ]`. -/
def listExpr (L : List ℕ) : TripleExpr :=
  L.foldr (fun j acc => .seq (.tc (predOf j) labelAny) acc) .empty

/-- The triple expression `eC` of a set.
The elements are in increasing order. -/
def setExpr (C : Finset ℕ) : TripleExpr := listExpr (C.sort (· ≤ ·))

/-- `eC₁ | … | eC_k`.
The empty disjunction is `r @Any`, which matches no part of the graph. -/
def choiceExpr : List (Finset ℕ) → TripleExpr
  | [] => .tc predR labelAny
  | C :: Cs => .choice (setExpr C) (choiceExpr Cs)

def coverExpr (I : ExactCover) : TripleExpr :=
  .seq (.tc predQ labelAny) (.star (choiceExpr I.sets))

/-- `closed ⟨q @Any ; (eC₁ | … | eC_k)*⟩`. -/
def coverShape (I : ExactCover) : Shape := ⟨true, none, coverExpr I⟩

def graphOf (I : ExactCover) : Graph := insert tripleQ ((Finset.range I.m).image tripleOf)

/-- The schema with the labels `Any` (constraint `True`) and `L` (definition `body`). -/
def schemaOf (body : ShapeExpr) : Schema where
  Y := {labelAny, labelL}
  X := ∅
  A := ∅
  disjointYX := Finset.disjoint_empty_right _
  A_subX := Finset.Subset.refl _
  shapeDef := fun ℓ => if ℓ = labelL then body else .constraint (fun _ => True)

def posBody (I : ExactCover) : ShapeExpr := .ofShape (coverShape I)

def negBody (I : ExactCover) : ShapeExpr := .not (.ofShape (coverShape I))

/-- The input typing: the one pair `(a, L)`. -/
def query : Typing := {(nodeA, labelL)}

/-! ### Basic facts about the encoding -/

theorem predOf_injective : Function.Injective predOf := by
  intro j j' h
  have h1 := String.ofList_injective h
  have h2 := List.replicate_left_injective 'p' h1
  omega

theorem predOf_ne_predQ (j : ℕ) : predOf j ≠ predQ := by
  intro h
  have h1 : List.replicate (j + 1) 'p' = ['q'] := String.ofList_injective h
  simp [List.replicate_succ] at h1

theorem predOf_ne_predR (j : ℕ) : predOf j ≠ predR := by
  intro h
  have h1 : List.replicate (j + 1) 'p' = ['r'] := String.ofList_injective h
  simp [List.replicate_succ] at h1

theorem predQ_ne_predR : predQ ≠ predR := by decide

theorem labelAny_ne_labelL : labelAny ≠ labelL := by decide

theorem tripleOf_injective : Function.Injective tripleOf := by
  intro j j' h
  exact predOf_injective (congrArg Triple.pred h)

theorem tripleQ_not_mem_image (s : Finset ℕ) : tripleQ ∉ s.image tripleOf := by
  intro h
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
  exact predOf_ne_predQ j (congrArg Triple.pred hj)

theorem mem_graphOf {I : ExactCover} {t : Triple} :
    t ∈ graphOf I ↔ t = tripleQ ∨ ∃ j < I.m, t = tripleOf j := by
  unfold graphOf
  rw [Finset.mem_insert, Finset.mem_image]
  simp only [Finset.mem_range]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, rfl⟩

theorem obj_of_mem_graphOf {I : ExactCover} {t : Triple} (ht : t ∈ graphOf I) :
    t.obj = nodeA := by
  rcases mem_graphOf.mp ht with rfl | ⟨j, -, rfl⟩ <;> rfl

theorem neigh_graphOf (I : ExactCover) : neigh (graphOf I) nodeA = graphOf I := by
  unfold neigh
  apply Finset.filter_true_of_mem
  intro t ht
  rcases mem_graphOf.mp ht with rfl | ⟨j, -, rfl⟩ <;> rfl

theorem nodeA_mem_nodes (I : ExactCover) : nodeA ∈ (graphOf I).nodes := by
  unfold Graph.nodes
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tripleQ, ?_, rfl⟩)
  exact Finset.mem_insert_self _ _

/-! ### The triple constraints of the encoding -/

theorem listExpr_tcs (L : List ℕ) :
    ∀ pz ∈ (listExpr L).tcs, pz.2 = labelAny ∧ ∃ j ∈ L, pz.1 = predOf j := by
  induction L with
  | nil => simp [listExpr, TripleExpr.tcs]
  | cons j L ih =>
      intro pz hpz
      simp only [listExpr, List.foldr_cons, TripleExpr.tcs, Finset.mem_union,
        Finset.mem_singleton] at hpz
      rcases hpz with rfl | hpz
      · exact ⟨rfl, j, List.mem_cons_self, rfl⟩
      · obtain ⟨h1, j', hj', h2⟩ := ih pz hpz
        exact ⟨h1, j', List.mem_cons_of_mem _ hj', h2⟩

theorem mem_listExpr_tcs {L : List ℕ} {j : ℕ} (hj : j ∈ L) :
    (predOf j, labelAny) ∈ (listExpr L).tcs := by
  induction L with
  | nil => simp at hj
  | cons j' L ih =>
      simp only [listExpr, List.foldr_cons, TripleExpr.tcs, Finset.mem_union,
        Finset.mem_singleton]
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl rfl
      · exact Or.inr (ih hj)

theorem choiceExpr_tcs (Cs : List (Finset ℕ)) :
    ∀ pz ∈ (choiceExpr Cs).tcs, pz.2 = labelAny := by
  induction Cs with
  | nil => simp [choiceExpr, TripleExpr.tcs]
  | cons C Cs ih =>
      intro pz hpz
      simp only [choiceExpr, TripleExpr.tcs, Finset.mem_union] at hpz
      rcases hpz with h | h
      · exact (listExpr_tcs _ pz h).1
      · exact ih pz h

theorem mem_choiceExpr_tcs {Cs : List (Finset ℕ)} {C : Finset ℕ} (hC : C ∈ Cs) {j : ℕ}
    (hj : j ∈ C) : (predOf j, labelAny) ∈ (choiceExpr Cs).tcs := by
  induction Cs with
  | nil => simp at hC
  | cons C' Cs ih =>
      simp only [choiceExpr, TripleExpr.tcs, Finset.mem_union]
      rcases List.mem_cons.mp hC with rfl | hC
      · exact Or.inl (mem_listExpr_tcs (by rwa [Finset.mem_sort]))
      · exact Or.inr (ih hC)

theorem coverExpr_tcs (I : ExactCover) : ∀ pz ∈ (coverExpr I).tcs, pz.2 = labelAny := by
  intro pz hpz
  simp only [coverExpr, TripleExpr.tcs, Finset.mem_union, Finset.mem_singleton] at hpz
  rcases hpz with rfl | h
  · rfl
  · exact choiceExpr_tcs _ pz h

/-! ### The schemas are well formed and stratified -/

theorem shapeDef_schemaOf (body : ShapeExpr) (ℓ : Label) :
    (schemaOf body).shapeDef ℓ = if ℓ = labelL then body else .constraint (fun _ => True) :=
  rfl

theorem shapeDef_L (body : ShapeExpr) : (schemaOf body).shapeDef labelL = body := by
  simp [schemaOf]

theorem shapeDef_any (body : ShapeExpr) :
    (schemaOf body).shapeDef labelAny = .constraint (fun _ => True) := by
  simp [schemaOf, labelAny_ne_labelL]

theorem refs_posBody (I : ExactCover) : ((posBody I).depsAux false).refs ⊆ {labelAny} := by
  intro z hz
  simp only [posBody, ShapeExpr.depsAux, Shape.depInfo, Finset.mem_image] at hz
  obtain ⟨pz, hpz, rfl⟩ := hz
  rw [Finset.mem_singleton]
  exact coverExpr_tcs I pz hpz

theorem refs_negBody (I : ExactCover) : ((negBody I).depsAux false).refs ⊆ {labelAny} := by
  intro z hz
  simp only [negBody, ShapeExpr.depsAux, Shape.depInfo, Finset.mem_image] at hz
  obtain ⟨pz, hpz, rfl⟩ := hz
  rw [Finset.mem_singleton]
  exact coverExpr_tcs I pz hpz

/-- The conditions on the definition of `L` that the stratification and well-formedness need. -/
structure GoodBody (body : ShapeExpr) : Prop where
  refs : (body.depsAux false).refs ⊆ {labelAny}
  noExt : body.extendsTargets = ∅
  wfExtra : body.WellFormedExtra
  nef : body.NotIsExtendsFree

theorem goodBody_pos (I : ExactCover) : GoodBody (posBody I) where
  refs := refs_posBody I
  noExt := rfl
  wfExtra := by simp [posBody, ShapeExpr.WellFormedExtra, Shape.WellFormedExtra, coverShape]
  nef := trivial

theorem goodBody_neg (I : ExactCover) : GoodBody (negBody I) where
  refs := refs_negBody I
  noExt := rfl
  wfExtra := by
    simp [negBody, ShapeExpr.WellFormedExtra, Shape.WellFormedExtra, coverShape]
  nef := trivial

theorem extEdge_schemaOf {body : ShapeExpr} (hb : GoodBody body) (x y : Label) :
    ¬ (schemaOf body).extEdge x y := by
  intro h
  simp only [Schema.extEdge, shapeDef_schemaOf] at h
  split_ifs at h with hx
  · rw [show ShapeSyntax.extendsTargets body = body.extendsTargets from rfl, hb.noExt] at h
    simp at h
  · simp [ShapeSyntax.extendsTargets, ShapeExpr.extendsTargets] at h

theorem DEdge_schemaOf {body : ShapeExpr} (hb : GoodBody body) {z z' : Label}
    (h : (schemaOf body).DEdge z z') : z = labelL ∧ z' = labelAny := by
  rcases h with h | h
  · simp only [Schema.dep, shapeDef_schemaOf] at h
    split_ifs at h with hz
    · exact ⟨hz, Finset.mem_singleton.mp (hb.refs h)⟩
    · simp [ShapeExpr.depsAux] at h
  · rcases h with h | h
    · exact absurd h (extEdge_schemaOf hb z z')
    · exact absurd h (extEdge_schemaOf hb z' z)

theorem mem_YX_schemaOf {body : ShapeExpr} {z : Label} :
    z ∈ (schemaOf body).Y ∪ (schemaOf body).X ↔ z = labelAny ∨ z = labelL := by
  simp [schemaOf]

/-- The stratification `σ(Any) = 1`, `σ(L) = 2`. -/
def stratOf (body : ShapeExpr) (hb : GoodBody body) : Stratification (schemaOf body) where
  k := 2
  strat := fun ℓ => if ℓ = labelL then 2 else 1
  mem_range := by
    intro z _
    split_ifs <;> omega
  dep_le := by
    intro z _ z' hedge
    obtain ⟨rfl, -⟩ := DEdge_schemaOf hb hedge
    split_ifs <;> simp_all
  negDep_lt := by
    intro z _ z' hneg
    obtain ⟨rfl, rfl⟩ := DEdge_schemaOf hb ((schemaOf body).DEdge_of_DNegEdge hneg)
    simp [labelAny_ne_labelL]

theorem wellFormed_schemaOf {body : ShapeExpr} (hb : GoodBody body) :
    (schemaOf body).WellFormed where
  acyclic := by intro x hx; simp [schemaOf] at hx
  wfExtra := by
    intro ℓ
    simp only [shapeDef_schemaOf]
    split_ifs
    · exact hb.wfExtra
    · trivial
  nef := by
    intro ℓ
    simp only [shapeDef_schemaOf]
    split_ifs
    · exact hb.nef
    · trivial
  dClosed := by
    intro z _ z' hedge
    obtain ⟨-, rfl⟩ := DEdge_schemaOf hb hedge
    exact mem_YX_schemaOf.mpr (Or.inl rfl)

/-! ### The satisfaction relation on the encoding -/

theorem satisfies_constraint (S : Schema) (G : Graph) (τ : Typing) (n : RDFNode)
    (c : NodeConstraint) : Inheritance.Satisfies S G τ n (.constraint c) ↔ c n := by
  unfold Inheritance.Satisfies SatisfiesFuel
  simp only [SatisfiesAt]

theorem satisfies_ofShape (S : Schema) (G : Graph) (τ : Typing) (n : RDFNode) (h : Shape) :
    Inheritance.Satisfies S G τ n (.ofShape h) ↔ SatisfiesShape τ (neigh G n) h := by
  unfold Inheritance.Satisfies SatisfiesFuel
  simp only [SatisfiesAt]
  obtain ⟨er, her⟩ := SatisfiesMFuel_eq S.fuelBound S τ
  rw [her]
  simp only [SatisfiesMAt]

theorem satisfies_not (S : Schema) (G : Graph) (τ : Typing) (n : RDFNode) (s : ShapeExpr) :
    Inheritance.Satisfies S G τ n (.not s) ↔ ¬ Inheritance.Satisfies S G τ n s := by
  unfold Inheritance.Satisfies SatisfiesFuel
  simp only [SatisfiesAt]

/-- With no abstract label, the local check is `Satisfies` on the definition. -/
theorem locallyCorrect_schemaOf {body : ShapeExpr} {G : Graph} {τ : Typing} {n : RDFNode}
    {z : Label} :
    (schemaOf body).locallyCorrect G τ (n, z) ↔
      Inheritance.Satisfies (schemaOf body) G τ n ((schemaOf body).shapeDef z) := by
  unfold Schema.locallyCorrect
  have hA : z ∉ (schemaOf body).A := by simp [schemaOf]
  exact ⟨fun h => h.1 hA, fun h => ⟨fun _ => h, fun h' => absurd h' hA⟩⟩

/-- `(a, Any)` is in `τ_max`. -/
theorem any_mem_Typing8 {body : ShapeExpr} (hb : GoodBody body) (I : ExactCover) :
    (nodeA, labelAny) ∈ Typing8 (graphOf I) (schemaOf body) (stratOf body hb) := by
  have hwf := wellFormed_schemaOf hb
  rw [mem_Typing8_iff hwf.acyclic hwf.wfExtra hwf.nef hwf.dClosed]
  refine ⟨nodeA_mem_nodes I, mem_YX_schemaOf.mpr (Or.inl rfl), ?_⟩
  rw [locallyCorrect_schemaOf, shapeDef_any, satisfies_constraint]
  trivial

/-- `(a, L)` is in `τ_max` if and only if `a` satisfies `body` for `τ_max`. -/
theorem L_mem_Typing8_iff {body : ShapeExpr} (hb : GoodBody body) (I : ExactCover) :
    (nodeA, labelL) ∈ Typing8 (graphOf I) (schemaOf body) (stratOf body hb) ↔
      Inheritance.Satisfies (schemaOf body) (graphOf I)
        (Typing8 (graphOf I) (schemaOf body) (stratOf body hb)) nodeA body := by
  have hwf := wellFormed_schemaOf hb
  rw [mem_Typing8_iff hwf.acyclic hwf.wfExtra hwf.nef hwf.dClosed, locallyCorrect_schemaOf,
    shapeDef_L]
  exact ⟨fun h => h.2.2, fun h => ⟨nodeA_mem_nodes I, mem_YX_schemaOf.mpr (Or.inr rfl), h⟩⟩

/-! ### Matching the shape `cover` -/

section Matching

variable {τ : Typing}

/-- The triples of the elements. -/
def elemTriples (I : ExactCover) : Finset Triple := (Finset.range I.m).image tripleOf

theorem graphOf_eq (I : ExactCover) : graphOf I = insert tripleQ (elemTriples I) := rfl

/-- A sequence of triple constraints matches exactly the triples of its elements. -/
theorem satisfiesE_listExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    ∀ L : List ℕ, L.Nodup → ∀ N ⊆ elemTriples I,
      (SatisfiesE τ N (listExpr L) ↔ N = (L.map tripleOf).toFinset) := by
  intro L
  induction L with
  | nil =>
      intro _ N _
      simp [listExpr, SatisfiesE]
  | cons j L ih =>
      intro hnd N hN
      have hjL : j ∉ L := (List.nodup_cons.mp hnd).1
      have hnd' : L.Nodup := (List.nodup_cons.mp hnd).2
      simp only [listExpr, List.foldr_cons, SatisfiesE]
      rw [show L.foldr (fun j acc => TripleExpr.seq (.tc (predOf j) labelAny) acc) .empty =
        listExpr L from rfl]
      constructor
      · rintro ⟨N1, N2, ⟨hdisj, hunion⟩, ⟨n', o', hN1, _⟩, h2⟩
        have hN2 : N2 ⊆ elemTriples I := by
          rw [hunion] at hN; exact Finset.union_subset_right hN
        have hmem : (⟨n', predOf j, o'⟩ : Triple) ∈ elemTriples I := by
          rw [hunion] at hN
          exact Finset.union_subset_left hN (by rw [hN1]; exact Finset.mem_singleton_self _)
        obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem
        have hjj : j' = j := predOf_injective (congrArg Triple.pred hj')
        subst hjj
        rw [hunion, hN1, ← hj', (ih hnd' N2 hN2).mp h2, List.map_cons, List.toFinset_cons,
          Finset.insert_eq]
      · intro hNeq
        refine ⟨{tripleOf j}, (L.map tripleOf).toFinset, ⟨?_, ?_⟩,
          ⟨subjA, nodeA, rfl, hτ⟩, ?_⟩
        · rw [Finset.disjoint_singleton_left]
          intro h
          obtain ⟨j', hj', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
          exact hjL (tripleOf_injective heq ▸ hj')
        · rw [hNeq, List.map_cons, List.toFinset_cons, Finset.insert_eq]
        · have hsub : (L.map tripleOf).toFinset ⊆ elemTriples I := by
            intro t ht
            apply hN
            rw [hNeq]
            simp only [List.map_cons, List.toFinset_cons]
            exact Finset.mem_insert_of_mem ht
          exact (ih hnd' _ hsub).mpr rfl

theorem satisfiesE_setExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) (C : Finset ℕ)
    {N : Finset Triple} (hN : N ⊆ elemTriples I) :
    SatisfiesE τ N (setExpr C) ↔ N = C.image tripleOf := by
  unfold setExpr
  have h : ((C.sort (· ≤ ·)).map tripleOf).toFinset = C.image tripleOf := by
    ext t; simp [Finset.mem_sort]
  rw [satisfiesE_listExpr hτ I _ (Finset.sort_nodup _ _) N hN, h]

/-- A part matches the disjunction if and only if it is the set of triples of one of the sets. -/
theorem satisfiesE_choiceExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    ∀ Cs : List (Finset ℕ), ∀ {N : Finset Triple}, N ⊆ elemTriples I →
      (SatisfiesE τ N (choiceExpr Cs) ↔ ∃ C ∈ Cs, N = C.image tripleOf) := by
  intro Cs
  induction Cs with
  | nil =>
      intro N hN
      simp only [choiceExpr, SatisfiesE, List.not_mem_nil, false_and, exists_false, iff_false]
      rintro ⟨n', o', hN1, _⟩
      have hmem : (⟨n', predR, o'⟩ : Triple) ∈ elemTriples I :=
        hN (by rw [hN1]; exact Finset.mem_singleton_self _)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact predOf_ne_predR j (congrArg Triple.pred hj)
  | cons C Cs ih =>
      intro N hN
      simp only [choiceExpr, SatisfiesE, List.mem_cons]
      rw [satisfiesE_setExpr hτ I C hN, ih hN]
      constructor
      · rintro (h | ⟨C', hC', h⟩)
        · exact ⟨C, Or.inl rfl, h⟩
        · exact ⟨C', Or.inr hC', h⟩
      · rintro ⟨C', hC' | hC', h⟩
        · subst hC'; exact Or.inl h
        · exact Or.inr ⟨C', hC', h⟩

theorem foldr_union_map_image (sel : List (Finset ℕ)) :
    (sel.map (Finset.image tripleOf)).foldr (· ∪ ·) ∅ =
      (sel.foldr (· ∪ ·) ∅).image tripleOf := by
  induction sel with
  | nil => simp
  | cons C sel ih => simp [ih, Finset.image_union]

theorem subset_foldr_union {α : Type*} [DecidableEq α] {sel : List (Finset α)} {C : Finset α}
    (hC : C ∈ sel) : C ⊆ sel.foldr (· ∪ ·) ∅ := by
  induction sel with
  | nil => simp at hC
  | cons C' sel ih =>
      rcases List.mem_cons.mp hC with rfl | hC
      · exact Finset.subset_union_left
      · exact (ih hC).trans Finset.subset_union_right

theorem mem_foldr_union {α : Type*} [DecidableEq α] {sel : List (Finset α)} {a : α}
    (ha : a ∈ sel.foldr (· ∪ ·) ∅) : ∃ C ∈ sel, a ∈ C := by
  induction sel with
  | nil => simp at ha
  | cons C sel ih =>
      rcases Finset.mem_union.mp ha with h | h
      · exact ⟨C, List.mem_cons_self, h⟩
      · obtain ⟨C', hC', h'⟩ := ih h
        exact ⟨C', List.mem_cons_of_mem _ hC', h'⟩

theorem exists_list_of_forall {α β : Type*} (P : β → Prop) (g : β → α) :
    ∀ l : List α, (∀ x ∈ l, ∃ y, P y ∧ x = g y) → ∃ l' : List β, (∀ y ∈ l', P y) ∧ l = l'.map g
  | [], _ => ⟨[], by simp, rfl⟩
  | x :: l, h => by
      obtain ⟨y, hy, rfl⟩ := h x List.mem_cons_self
      obtain ⟨l', hl', rfl⟩ := exists_list_of_forall P g l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact ⟨y :: l', by simpa using ⟨hy, hl'⟩, rfl⟩

/-- The star of the disjunction matches the triples of
the elements if and only if the instance is solvable. -/
theorem satisfiesE_star_iff (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    SatisfiesE τ (elemTriples I) (.star (choiceExpr I.sets)) ↔ I.Solvable := by
  simp only [SatisfiesE]
  constructor
  · rintro ⟨Ns, ⟨hpw, hunion⟩, hall⟩
    have hparts : ∀ Ni ∈ Ns, ∃ C, C ∈ I.sets ∧ Ni = C.image tripleOf := by
      intro Ni hNi
      have hsub : Ni ⊆ elemTriples I := DisjointUnionList.subset_of_mem ⟨hpw, hunion⟩ hNi
      obtain ⟨C, hC, h⟩ := (satisfiesE_choiceExpr hτ I I.sets hsub).mp (hall Ni hNi)
      exact ⟨C, hC, h⟩
    obtain ⟨sel, hsel, rfl⟩ := exists_list_of_forall _ _ Ns hparts
    refine ⟨sel, hsel, ?_, ?_⟩
    · refine List.Pairwise.of_map (Finset.image tripleOf) ?_ hpw
      intro a b h
      exact (Finset.disjoint_image tripleOf_injective).mp h
    · rw [foldr_union_map_image] at hunion
      exact Finset.image_injective tripleOf_injective hunion.symm
  · rintro ⟨sel, hsel, hpw, hunion⟩
    refine ⟨sel.map (Finset.image tripleOf), ⟨?_, ?_⟩, ?_⟩
    · refine List.Pairwise.map _ ?_ hpw
      intro a b h
      exact (Finset.disjoint_image tripleOf_injective).mpr h
    · rw [foldr_union_map_image, hunion]; rfl
    · intro Ni hNi
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hNi
      have hCsub : C ⊆ Finset.range I.m := hunion ▸ subset_foldr_union (α := ℕ) hC
      have hsub : C.image tripleOf ⊆ elemTriples I := Finset.image_subset_image hCsub
      exact (satisfiesE_choiceExpr hτ I I.sets hsub).mpr ⟨C, hsel C hC, rfl⟩

/-- The full triple expression matches the graph if and only if the instance is solvable. -/
theorem satisfiesE_coverExpr_iff (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    SatisfiesE τ (graphOf I) (coverExpr I) ↔ I.Solvable := by
  rw [← satisfiesE_star_iff hτ I]
  simp only [coverExpr, SatisfiesE]
  constructor
  · rintro ⟨M1, M2, ⟨hdisj, hunion⟩, ⟨n', o', hM1, _⟩, h2⟩
    have hmem : (⟨n', predQ, o'⟩ : Triple) ∈ graphOf I := by
      rw [hunion, hM1]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hQ : (⟨n', predQ, o'⟩ : Triple) = tripleQ := by
      rcases mem_graphOf.mp hmem with h | ⟨j, -, hj⟩
      · exact h
      · exact absurd (congrArg Triple.pred hj).symm (predOf_ne_predQ j)
    rw [hQ] at hM1
    have hM2 : M2 = elemTriples I := by
      have h := hunion
      rw [graphOf_eq, hM1] at h
      have hnot : tripleQ ∉ M2 := Finset.disjoint_singleton_left.mp (hM1 ▸ hdisj)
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
    refine ⟨{tripleQ}, elemTriples I, ⟨?_, ?_⟩, ⟨subjA, nodeA, rfl, hτ⟩, h⟩
    · exact Finset.disjoint_singleton_left.mpr (tripleQ_not_mem_image _)
    · rw [graphOf_eq, Finset.insert_eq]

/-- Each triple of the graph matches a triple constraint
of `cover` (with `τ`), if its IRI occurs in `cover`. -/
theorem Me_coverExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    Me τ (graphOf I) (coverExpr I) = (graphOf I).filter (fun t => t.pred ∈ (coverExpr I).props) := by
  ext t
  rw [mem_Me, Finset.mem_filter]
  refine and_congr_right fun ht => ?_
  unfold TripleExpr.props
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, -⟩
    exact ⟨(t.pred, z), hz, rfl⟩
  · rintro ⟨pz, hpz, hpred⟩
    have hz := coverExpr_tcs I pz hpz
    refine ⟨labelAny, ?_, ?_⟩
    · rw [← hpred, ← hz]; exact hpz
    · show (t.obj, labelAny) ∈ τ
      rw [obj_of_mem_graphOf ht]; exact hτ

theorem Mnotin_coverExpr (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    Mnotin τ (graphOf I) (coverExpr I) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  unfold Mnotin at ht
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ht
  apply h2
  rw [Me_coverExpr hτ I]
  simp only [Finset.mem_filter] at h1 ⊢
  exact h1

/-- **The key lemma.**
The graph satisfies the shape `cover` if and only if the instance is solvable. -/
theorem satisfiesShape_cover_iff (hτ : (nodeA, labelAny) ∈ τ) (I : ExactCover) :
    SatisfiesShape τ (graphOf I) (coverShape I) ↔ I.Solvable := by
  unfold SatisfiesShape
  simp only [coverShape, Option.getD_none, Finset.union_empty, forall_const]
  rw [Mnotin_coverExpr hτ I, Me_coverExpr hτ I]
  constructor
  · rintro ⟨hE, -, hclosed⟩
    have hfilter : (graphOf I).filter (fun t => t.pred ∈ (coverExpr I).props) = graphOf I :=
      Finset.filter_true_of_mem fun t ht => hclosed (Finset.mem_image_of_mem _ ht)
    rw [hfilter] at hE
    exact (satisfiesE_coverExpr_iff hτ I).mp hE
  · intro hsol
    have hprops : props (graphOf I) ⊆ (coverExpr I).props := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      unfold TripleExpr.props
      rw [Finset.mem_image]
      rcases mem_graphOf.mp ht with rfl | ⟨j, hj, rfl⟩
      · exact ⟨(predQ, labelAny), by simp [coverExpr, TripleExpr.tcs], rfl⟩
      · obtain ⟨sel, hsel, -, hunion⟩ := hsol
        have hjmem : j ∈ sel.foldr (· ∪ ·) ∅ := by rw [hunion]; exact Finset.mem_range.mpr hj
        obtain ⟨C, hC, hjC⟩ := mem_foldr_union hjmem
        refine ⟨(predOf j, labelAny), ?_, rfl⟩
        simp only [coverExpr, TripleExpr.tcs, Finset.mem_union]
        exact Or.inr (mem_choiceExpr_tcs (hsel C hC) hjC)
    have hfilter : (graphOf I).filter (fun t => t.pred ∈ (coverExpr I).props) = graphOf I :=
      Finset.filter_true_of_mem fun t ht => hprops (Finset.mem_image_of_mem _ ht)
    rw [hfilter]
    refine ⟨(satisfiesE_coverExpr_iff hτ I).mpr hsol, by simp [props], hprops⟩

end Matching

/-! ### The two reductions -/

/-- **Reduction 1.**
`(a, L) ∈ τ_max` for `def(L) = cover` if and only if the instance is solvable. -/
theorem pos_correct (I : ExactCover) :
    (nodeA, labelL) ∈ Typing8 (graphOf I) (schemaOf (posBody I)) (stratOf _ (goodBody_pos I)) ↔
      I.Solvable := by
  refine (L_mem_Typing8_iff (goodBody_pos I) I).trans ?_
  refine (satisfies_ofShape _ _ _ nodeA (coverShape I)).trans ?_
  rw [neigh_graphOf]
  exact satisfiesShape_cover_iff (any_mem_Typing8 (goodBody_pos I) I) I

/-- **Reduction 2.**
`(a, L) ∈ τ_max` for `def(L) = not cover` if and only if the instance is not solvable. -/
theorem neg_correct (I : ExactCover) :
    (nodeA, labelL) ∈ Typing8 (graphOf I) (schemaOf (negBody I)) (stratOf _ (goodBody_neg I)) ↔
      ¬ I.Solvable := by
  refine (L_mem_Typing8_iff (goodBody_neg I) I).trans ?_
  refine (satisfies_not _ _ _ nodeA (.ofShape (coverShape I))).trans (not_congr ?_)
  refine (satisfies_ofShape _ _ _ nodeA (coverShape I)).trans ?_
  rw [neigh_graphOf]
  exact satisfiesShape_cover_iff (any_mem_Typing8 (goodBody_neg I) I) I

/-- **Validation is NP-hard.**
Exact Cover reduces to it, with the schema `def(L) = cover` and the input typing `{(a, L)}`.
The schema has no `not` and no `extends`. -/
theorem validation_NP_hard (I : ExactCover) :
    Validates (graphOf I) (schemaOf (posBody I)) query ↔ I.Solvable := by
  rw [validates_iff (wellFormed_schemaOf (goodBody_pos I)) (stratOf _ (goodBody_pos I)),
    query, Finset.singleton_subset_iff]
  exact pos_correct I

/-- **Validation is coNP-hard**, if the schema can use `not`.
The complement of Exact Cover reduces to it, with `def(L) = not cover`. -/
theorem validation_coNP_hard (I : ExactCover) :
    Validates (graphOf I) (schemaOf (negBody I)) query ↔ ¬ I.Solvable := by
  rw [validates_iff (wellFormed_schemaOf (goodBody_neg I)) (stratOf _ (goodBody_neg I)),
    query, Finset.singleton_subset_iff]
  exact neg_correct I

/-- The negated schema is in the fragment of the paper: it is well formed and has a stratification. -/
theorem negSchema_wellFormed (I : ExactCover) : (schemaOf (negBody I)).WellFormed :=
  wellFormed_schemaOf (goodBody_neg I)

/-! ### The sizes of the reductions are linear -/

theorem listExpr_size (L : List ℕ) : (listExpr L).size = 2 * L.length + 1 := by
  induction L with
  | nil => rfl
  | cons j L ih =>
      simp only [listExpr, List.foldr_cons, TripleExpr.size, List.length_cons] at ih ⊢
      omega

theorem setExpr_size (C : Finset ℕ) : (setExpr C).size = 2 * C.card + 1 := by
  rw [setExpr, listExpr_size, Finset.length_sort]

theorem choiceExpr_size (Cs : List (Finset ℕ)) :
    (choiceExpr Cs).size = 1 + 2 * (Cs.map (fun C => C.card + 1)).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
      simp only [choiceExpr, TripleExpr.size, setExpr_size, ih, List.map_cons, List.sum_cons]
      omega

theorem graphOf_card_le (I : ExactCover) : (graphOf I).card ≤ I.m + 1 := by
  unfold graphOf
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := Finset.range I.m) (f := tripleOf)
  rw [Finset.card_range] at this
  omega

theorem schemaOf_size (body : ShapeExpr) : (schemaOf body).size = 3 + body.size := by
  have hYX : (schemaOf body).Y ∪ (schemaOf body).X = {labelAny, labelL} := by simp [schemaOf]
  unfold Schema.size
  rw [hYX, Finset.card_pair labelAny_ne_labelL, Finset.sum_pair labelAny_ne_labelL,
    shapeDef_any, shapeDef_L]
  simp only [ShapeExpr.size]
  omega

theorem posBody_size (I : ExactCover) :
    (posBody I).size = 6 + 2 * (I.sets.map (fun C => C.card + 1)).sum := by
  simp only [posBody, coverShape, coverExpr, ShapeExpr.size, Shape.size, TripleExpr.size,
    choiceExpr_size, Option.getD_none, Finset.card_empty]
  omega

/-- **The NP-hardness reduction has a linear size.** -/
theorem inputSize_pos_le (I : ExactCover) :
    inputSize (graphOf I) (schemaOf (posBody I)) query ≤ 3 * I.size + 12 := by
  unfold inputSize ExactCover.size
  rw [schemaOf_size, posBody_size, query, Finset.card_singleton]
  have := graphOf_card_le I
  omega

/-- **The coNP-hardness reduction has a linear size.** -/
theorem inputSize_neg_le (I : ExactCover) :
    inputSize (graphOf I) (schemaOf (negBody I)) query ≤ 3 * I.size + 13 := by
  unfold inputSize ExactCover.size
  rw [schemaOf_size, query, Finset.card_singleton]
  have h1 : (negBody I).size = 1 + (posBody I).size := rfl
  rw [h1, posBody_size]
  have := graphOf_card_le I
  omega

end ShexLean.Inheritance.Complexity
