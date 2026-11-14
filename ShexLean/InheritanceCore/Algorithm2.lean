import ShexLean.InheritanceCore.Locality
import ShexLean.InheritanceCore.Algorithm1

/-!
§5 of the 2025 paper: the recursive validation algorithm, and the proof that it is correct.

> In [4], the authors also present a recursive algorithm that computes only a portion
> of `τmax(G, S)` that is relevant for the validation task.
> This algorithm also works for ShEx with inheritance.

The paper gives no more detail.
This file adapts Algorithm 2 of the 2017 paper
(`ShexLean/Shex2017Schemas/Algorithm2.lean`) to inheritance,
and proves that it decides `τ_max(S,σ,G)` (Definition 8).

```
Input: n: node in G, z: label in Y ∪ X, Hyp: a set of node-type associations
Output: true if n has label z, false otherwise
1  Hyp' = Hyp ∪ {(n, z)};
2  Dep = ∅;
3  foreach (n', z') in dep(n, z) \ Hyp' do
4    if prove(n', z', Hyp') then
5      Dep = Dep ∪ {(n', z')};
6  return (n, z) is locally correct for the typing Dep ∪ Hyp';
```

Two changes from 2017 are necessary for inheritance:

* **The dependency set.**
  In 2017, `dep(n, L)` has the labels that `def(L)` refers to directly.
  With inheritance, rule 18 also evaluates `ext-te(x)` and `restr(x)` of each ancestor `x`.
  An abstract label also needs its descendants (Definition 4).
  Here, `dep(n, z)` has the labels that `z` reaches in `D_S` (`Schema.reach`).
  This set contains all these labels, because
  `dep-extends` has the two directions of each `H_S` edge.
* **The local check.**
  Line 6 uses `Schema.locallyCorrect` (the two bullets of Definition 4), not `n ⊨ def(z)`.
  For an abstract label, it asks for a descendant that is not abstract and that `n` satisfies.
  Algorithm 1 (`ShexLean/InheritanceCore/Algorithm1.lean`) uses the same check.

The algorithm does not use a stratification.
The proof uses one, as in 2017: it goes stratum by stratum.
Two new facts make the 2017 proof work for any development:

* **Node locality** (`LocalSemantics`): `n ⊨ s` uses `τ` only at the neighbours of `n`.
* **Label locality** (`satisfies_transfer` and `satisfies_stratMono` of `InheritanceSemantics`).

Together they give a local form of agreement and monotonicity (`locallyCorrect_localMono`).
This is the only part of the semantics that the proof uses.
-/

namespace ShexLean.InheritanceCore

variable {E : Type} [ShapeSyntax E]

/-! ### The labels that a label reaches in `D_S` -/

/-- The labels of `Y ∪ X` that `z` reaches in `D_S` (with a path that can be empty).
If `S` is `DClosed`, this set is `D_S`-closed. -/
noncomputable def Schema.reach (S : Schema E) (z : Label) : Finset Label :=
  haveI := Classical.decPred (Relation.ReflTransGen S.DEdge z)
  (S.Y ∪ S.X).filter (Relation.ReflTransGen S.DEdge z)

theorem Schema.mem_reach {S : Schema E} {z y : Label} :
    y ∈ S.reach z ↔ y ∈ S.Y ∪ S.X ∧ Relation.ReflTransGen S.DEdge z y := by
  unfold Schema.reach; simp only [Finset.mem_filter]

theorem Schema.mem_reach_self {S : Schema E} {z : Label} (hz : z ∈ S.Y ∪ S.X) :
    z ∈ S.reach z :=
  Schema.mem_reach.mpr ⟨hz, Relation.ReflTransGen.refl⟩

theorem Schema.reach_subset_YX {S : Schema E} {z : Label} : S.reach z ⊆ S.Y ∪ S.X :=
  fun _ hy => (Schema.mem_reach.mp hy).1

theorem Schema.reach_DClosedOn {S : Schema E} (hDClosed : S.DClosed) (z : Label) :
    S.DClosedOn (S.reach z) := by
  intro y hy y' hedge
  obtain ⟨hyY, hpath⟩ := Schema.mem_reach.mp hy
  exact Schema.mem_reach.mpr ⟨hDClosed y hyY y' hedge, hpath.tail hedge⟩

/-- A label that `z` reaches has a stratum `≤` the stratum of `z` (Definition 7). -/
theorem Schema.strat_le_of_mem_reach {S : Schema E} (hDClosed : S.DClosed)
    (strat : Stratification S) {z y : Label} (hz : z ∈ S.Y ∪ S.X) (hy : y ∈ S.reach z) :
    strat.strat y ≤ strat.strat z :=
  strat.le_of_path hDClosed hz (Schema.mem_reach.mp hy).2

/-- `z` reaches each of its descendants in `D_S`.
The reason is that `dep-extends` has the two directions of each edge of `H_S`. -/
theorem Schema.reachPath_of_mem_desc {S : Schema E} {z x : Label} (hx : x ∈ S.desc z) :
    Relation.ReflTransGen S.DEdge z x := by
  have hpath := (Schema.mem_desc.mp hx).2
  clear hx
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (Or.inr (Or.inr hstep)) ih

theorem Schema.mem_reach_of_mem_desc {S : Schema E} {z x : Label} (hx : x ∈ S.desc z) :
    x ∈ S.reach z :=
  Schema.mem_reach.mpr
    ⟨Finset.mem_union_right _ (Schema.mem_desc.mp hx).1, Schema.reachPath_of_mem_desc hx⟩

/-- The labels with a stratum `< i`.
On these labels, the local monotonicity needs exact agreement (they can be below a `not`). -/
def Schema.below (S : Schema E) (strat : Label → ℕ) (i : ℕ) : Finset Label :=
  (S.Y ∪ S.X).filter (fun z => strat z < i)

omit [ShapeSyntax E] in
theorem Schema.mem_below {S : Schema E} {strat : Label → ℕ} {i : ℕ} {z : Label} :
    z ∈ S.below strat i ↔ z ∈ S.Y ∪ S.X ∧ strat z < i := by
  simp only [Schema.below, Finset.mem_filter]

variable [InheritanceSemantics E]

/-! ### Local agreement and local monotonicity -/

/-- The part of `τ` at the nodes `N` and the labels `Z`. -/
def localPart (τ : Typing) (N : Finset RDFNode) (Z : Finset Label) : Typing :=
  τ.filter (fun p => p.1 ∈ N ∧ p.2 ∈ Z)

theorem mem_localPart {τ : Typing} {N : Finset RDFNode} {Z : Finset Label} {p : Assoc} :
    p ∈ localPart τ N Z ↔ p ∈ τ ∧ p.1 ∈ N ∧ p.2 ∈ Z := by
  simp only [localPart, Finset.mem_filter]

/-- `n ⊨ s` with `τ` is the same as `n ⊨ s` with the part of `τ` at the
neighbours of `n` and at the labels of a `D_S`-closed `Z` that `s` reaches.
This combines node locality and label locality. -/
theorem Satisfies_iff_localPart [LocalSemantics E] {S : Schema E} (hAcyclic : S.ExtAcyclic)
    {G : Graph} {τ : Typing} {n : RDFNode} {Z : Finset Label} (hZ : S.DClosedOn Z) {s : E}
    (hdeps : depsIn s Z) :
    Satisfies S G τ n s ↔ Satisfies S G (localPart τ (neighObjs G n) Z) n s := by
  have hN : Satisfies S G τ n s ↔
      Satisfies S G (τ.filter (fun p => p.1 ∈ neighObjs G n)) n s := by
    apply satisfies_nodeLocal
    apply nodeAgree_neigh
    intro o z ho
    simp only [Finset.mem_filter, ho, and_true]
  rw [hN]
  apply Satisfies.agree hAcyclic hZ _ hdeps n
  intro o z hz
  simp only [Finset.mem_filter, mem_localPart, hz, and_true]

/-- **Local monotonicity.**
Let `τ ⊆ τ'` at the neighbours of `n` and the labels of `Z`.
Let them also agree there on the labels of `Lo`.
Then `n ⊨ s` goes from `τ` to `τ'`, with the conditions of `satisfies_stratMono`. -/
theorem Satisfies_localMono [LocalSemantics E] {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree)
    {G : Graph} {τ τ' : Typing} {n : RDFNode} {Z Lo : Finset Label} (hZ : S.DClosedOn Z)
    (hsub : ∀ p : Assoc, p.1 ∈ neighObjs G n → p.2 ∈ Z → p ∈ τ → p ∈ τ')
    (hagree : ∀ p : Assoc, p.1 ∈ neighObjs G n → p.2 ∈ Z → p.2 ∈ Lo → (p ∈ τ ↔ p ∈ τ'))
    (hLo : ∀ z ∈ Z, (ShapeSyntax.deps (S.shapeDef z)).negRefs ⊆ Lo)
    {s : E} (hdeps : depsIn s Z) (hWF : InheritanceSemantics.WellFormedExtra s)
    (hNEF' : InheritanceSemantics.NotIsExtendsFree s)
    (hneg : (ShapeSyntax.deps s).negRefs ⊆ Lo) :
    Satisfies S G τ n s → Satisfies S G τ' n s := by
  rw [Satisfies_iff_localPart (τ := τ) hAcyclic hZ hdeps,
    Satisfies_iff_localPart (τ := τ') hAcyclic hZ hdeps]
  refine satisfies_stratMono hAcyclic hWFExtra hNEF hZ ?_ ?_ hLo n hdeps hWF hNEF' hneg
  · intro p hp
    obtain ⟨hpτ, hp1, hp2⟩ := mem_localPart.mp hp
    exact mem_localPart.mpr ⟨hsub p hp1 hp2 hpτ, hp1, hp2⟩
  · intro o z hz
    rw [mem_localPart, mem_localPart]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨(hagree (o, z) h1 h2 hz).mp h, h1, h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨(hagree (o, z) h1 h2 hz).mpr h, h1, h2⟩

/-! ### The dependency set, and local monotonicity of the local check -/

/-- `dep(n, z)`: the neighbours of `n`, with the labels that `z` reaches in `D_S`. -/
noncomputable def depSet (S : Schema E) (G : Graph) (n : RDFNode) (z : Label) : Finset Assoc :=
  neighObjs G n ×ˢ S.reach z

omit [InheritanceSemantics E] in
theorem mem_depSet {S : Schema E} {G : Graph} {n : RDFNode} {z : Label} {p : Assoc} :
    p ∈ depSet S G n z ↔ p.1 ∈ neighObjs G n ∧ p.2 ∈ S.reach z :=
  Finset.mem_product

/-- **Local monotonicity of the local check**, for the labels of strata `≤ i`.
Let `τ ⊆ τ'` on `dep(n, z)`, with exact agreement on the labels of strata `< i`.
Then if `(n, z)` is locally correct for `τ`, it is also locally correct for `τ'`.
For an abstract `z`, the same descendant is the witness. -/
theorem locallyCorrect_localMono [LocalSemantics E] {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) {G : Graph} {τ τ' : Typing} {n : RDFNode} {z : Label}
    (hz : z ∈ S.Y ∪ S.X) {i : ℕ} (hzi : strat.strat z ≤ i)
    (hsub : ∀ p ∈ depSet S G n z, p ∈ τ → p ∈ τ')
    (hneg : ∀ p ∈ depSet S G n z, strat.strat p.2 < i → (p ∈ τ ↔ p ∈ τ')) :
    S.locallyCorrect G τ (n, z) → S.locallyCorrect G τ' (n, z) := by
  have hZ := Schema.reach_DClosedOn hDClosed z
  have hLo : ∀ y ∈ S.reach z,
      (ShapeSyntax.deps (S.shapeDef y)).negRefs ⊆ S.below strat.strat i := by
    intro y hy y' hy'
    have hyY := Schema.reach_subset_YX hy
    have hDNeg : S.DNegEdge y y' := Or.inl hy'
    have hlt := strat.negDep_lt y hyY y' hDNeg
    have hle := Schema.strat_le_of_mem_reach hDClosed strat hz hy
    exact Schema.mem_below.mpr ⟨hDClosed y hyY y' (S.DEdge_of_DNegEdge hDNeg), by omega⟩
  have key : ∀ x ∈ S.reach z, Satisfies S G τ n (S.shapeDef x) →
      Satisfies S G τ' n (S.shapeDef x) := by
    intro x hx
    refine Satisfies_localMono hAcyclic hWFExtra hNEF hZ ?_ ?_ hLo
      (S.shapeDef_depsIn hZ hx) (hWFExtra x) (hNEF x) (hLo x hx)
    · intro p hp1 hp2 hpτ
      exact hsub p (mem_depSet.mpr ⟨hp1, hp2⟩) hpτ
    · intro p hp1 hp2 hp3
      exact hneg p (mem_depSet.mpr ⟨hp1, hp2⟩) (Schema.mem_below.mp hp3).2
  rintro ⟨hplain, habs⟩
  refine ⟨fun hzA => key z (Schema.mem_reach_self hz) (hplain hzA), fun hzA => ?_⟩
  obtain ⟨x, hx, hsat⟩ := habs hzA
  exact ⟨x, hx, key x (Schema.mem_reach_of_mem_desc (Finset.mem_sdiff.mp hx).1) hsat⟩

/-! ### From the full schema to the schema of a stratum -/

/-- `Satisfies` with `S^σ_i` and `Satisfies` with `S`
agree on the definition of a label of a stratum `≤ i`. -/
theorem Satisfies_stratRestrict_iff {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hDClosed : S.DClosed) (strat : Stratification S) {i : ℕ} {x : Label}
    (hxY : x ∈ S.Y ∪ S.X) (hxi : strat.strat x ≤ i) {G : Graph} {τ : Typing} {n : RDFNode} :
    Satisfies (S.stratRestrict strat.strat i) G τ n (S.shapeDef x) ↔
      Satisfies S G τ n (S.shapeDef x) := by
  have hk : strat.strat x ≤ strat.k := (strat.mem_range x hxY).2
  have h1 := Satisfies_stratRestrict_agree (G := G) (τ := τ) (n := n)
    hAcyclic hDClosed strat hxi hxY le_rfl
  have h2 := Satisfies_stratRestrict_agree (G := G) (τ := τ) (n := n)
    hAcyclic hDClosed strat hk hxY le_rfl
  rw [Schema.stratRestrict_top] at h2
  exact h1.symm.trans h2

omit [InheritanceSemantics E] in
/-- The descendants of a label of a stratum `≤ i` are the same in `S^σ_i` and in `S`.
Each descendant has the same stratum as the label. -/
theorem Schema.stratRestrict_desc_eq {S : Schema E} (hDClosed : S.DClosed)
    (strat : Stratification S) {z : Label} (hz : z ∈ S.Y ∪ S.X) {i : ℕ}
    (hzi : strat.strat z ≤ i) : (S.stratRestrict strat.strat i).desc z = S.desc z := by
  ext y
  rw [Schema.mem_desc, Schema.mem_desc, Schema.mem_stratRestrict_X]
  constructor
  · rintro ⟨⟨hyX, _⟩, hpath⟩
    exact ⟨hyX, hpath⟩
  · rintro ⟨hyX, hpath⟩
    have hydesc : y ∈ S.desc z := Schema.mem_desc.mpr ⟨hyX, hpath⟩
    have hle := Schema.strat_le_of_mem_reach hDClosed strat hz
      (Schema.mem_reach_of_mem_desc hydesc)
    exact ⟨⟨hyX, hle.trans hzi⟩, hpath⟩

/-- The local check with `S^σ_i` and with `S` agree on a label of a stratum `≤ i`. -/
theorem locallyCorrect_stratRestrict_iff {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hDClosed : S.DClosed) (strat : Stratification S) {i : ℕ} {G : Graph} {τ : Typing}
    {n : RDFNode} {z : Label} (hz : z ∈ S.Y ∪ S.X) (hzi : strat.strat z ≤ i) :
    (S.stratRestrict strat.strat i).locallyCorrect G τ (n, z) ↔ S.locallyCorrect G τ (n, z) := by
  have hA : ∀ y, strat.strat y ≤ i → (y ∈ (S.stratRestrict strat.strat i).A ↔ y ∈ S.A) := by
    intro y hy
    rw [Schema.mem_stratRestrict_A]
    exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
  have hdescStrat : ∀ x ∈ S.desc z, x ∈ S.Y ∪ S.X ∧ strat.strat x ≤ i := by
    intro x hx
    exact ⟨Finset.mem_union_right _ (Schema.mem_desc.mp hx).1,
      (Schema.strat_le_of_mem_reach hDClosed strat hz (Schema.mem_reach_of_mem_desc hx)).trans hzi⟩
  unfold Schema.locallyCorrect
  rw [Schema.stratRestrict_desc_eq hDClosed strat hz hzi]
  constructor
  · rintro ⟨hplain, habs⟩
    refine ⟨fun hzA => (Satisfies_stratRestrict_iff hAcyclic hDClosed strat hz hzi).mp
      (hplain fun h => hzA ((hA z hzi).mp h)), fun hzA => ?_⟩
    obtain ⟨x, hx, hsat⟩ := habs ((hA z hzi).mpr hzA)
    obtain ⟨hxdesc, hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxY, hxi⟩ := hdescStrat x hxdesc
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxdesc, fun h => hxA ((hA x hxi).mpr h)⟩,
      (Satisfies_stratRestrict_iff hAcyclic hDClosed strat hxY hxi).mp hsat⟩
  · rintro ⟨hplain, habs⟩
    refine ⟨fun hzA => (Satisfies_stratRestrict_iff hAcyclic hDClosed strat hz hzi).mpr
      (hplain fun h => hzA ((hA z hzi).mpr h)), fun hzA => ?_⟩
    obtain ⟨x, hx, hsat⟩ := habs ((hA z hzi).mp hzA)
    obtain ⟨hxdesc, hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxY, hxi⟩ := hdescStrat x hxdesc
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxdesc, fun h => hxA ((hA x hxi).mp h)⟩,
      (Satisfies_stratRestrict_iff hAcyclic hDClosed strat hxY hxi).mpr hsat⟩

/-- Definition 4, written with the local check. -/
theorem Schema.correctTyping_iff {S' : Schema E} {G : Graph} {τ : Typing} :
    S'.CorrectTyping G τ ↔ ∀ p ∈ τ, S'.locallyCorrect G τ p :=
  ⟨fun h p hp => h p.1 p.2 hp, fun h n z hz => h (n, z) hz⟩

/-! ### Stability of the strata of Definition 8 -/

/-- The typing of stratum `m` is a subset of the universe
of `S^σ_{m+1}`, and a correct typing for it. -/
theorem stratTypingSeq_correct_succ {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (m : ℕ) :
    stratTypingSeq S strat.strat G m ⊆ (S.stratRestrict strat.strat (m + 1)).univTyping G ∧
    (S.stratRestrict strat.strat (m + 1)).CorrectTyping G (stratTypingSeq S strat.strat G m) := by
  obtain ⟨hsub, hcorrect⟩ := stratTypingSeq_correct hAcyclic hWFExtra hNEF hDClosed strat G m
  refine ⟨?_, Schema.correctTyping_stratRestrict_mono hAcyclic hDClosed strat (Nat.le_succ m)
    hsub hcorrect⟩
  intro p hp
  have hp' := Finset.mem_product.mp (hsub hp)
  refine Finset.mem_product.mpr ⟨hp'.1, ?_⟩
  obtain ⟨hpY, hpi⟩ := Schema.mem_stratRestrict_YX.mp hp'.2
  exact Schema.mem_stratRestrict_YX.mpr ⟨hpY, hpi.trans (Nat.le_succ m)⟩

/-- Each pair of the typing of stratum `i` has a node of
`G`, and a label of `Y ∪ X` with a stratum `≤ i`. -/
theorem mem_stratTypingSeq_bounds {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) {i : ℕ} {p : Assoc}
    (hp : p ∈ stratTypingSeq S strat.strat G i) :
    p.1 ∈ G.nodes ∧ p.2 ∈ S.Y ∪ S.X ∧ strat.strat p.2 ≤ i := by
  have h := Finset.mem_product.mp
    ((stratTypingSeq_correct hAcyclic hWFExtra hNEF hDClosed strat G i).1 hp)
  obtain ⟨hY, hi⟩ := Schema.mem_stratRestrict_YX.mp h.2
  exact ⟨h.1, hY, hi⟩

/-- One step of Definition 8 does not change the labels of the strata that are already fixed. -/
theorem mem_stratTypingSeq_succ_iff {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (m : ℕ) {p : Assoc} (hp : strat.strat p.2 ≤ m) :
    p ∈ stratTypingSeq S strat.strat G (m + 1) ↔ p ∈ stratTypingSeq S strat.strat G m := by
  obtain ⟨n, z⟩ := p
  by_cases hzY : z ∈ S.Y ∪ S.X
  · obtain ⟨hsub, hcorrect⟩ :=
      stratTypingSeq_correct_succ hAcyclic hWFExtra hNEF hDClosed strat G m
    have hres := maxTypingAgreeing_restrictTo (Lo := S.stratum strat.strat m) hsub hcorrect
    have hzm : z ∈ S.stratum strat.strat m := Schema.mem_stratum.mpr ⟨hzY, hp⟩
    have h1 : (n, z) ∈ restrictTyping (stratTypingSeq S strat.strat G (m + 1))
        (S.stratum strat.strat m) ↔
        (n, z) ∈ restrictTyping (stratTypingSeq S strat.strat G m) (S.stratum strat.strat m) :=
      Iff.of_eq (congrArg (fun t => (n, z) ∈ t) hres)
    rw [mem_restrictTyping, mem_restrictTyping] at h1
    exact ⟨fun h => (h1.mp ⟨h, hzm⟩).1, fun h => (h1.mpr ⟨h, hzm⟩).1⟩
  · constructor
    · intro h
      exact absurd (mem_stratTypingSeq_bounds hAcyclic hWFExtra hNEF hDClosed strat G h).2.1 hzY
    · intro h
      exact absurd (mem_stratTypingSeq_bounds hAcyclic hWFExtra hNEF hDClosed strat G h).2.1 hzY

/-- The typing of a later stratum `j ≥ i` agrees with the
typing of stratum `i` on the labels of strata `≤ i`. -/
theorem mem_stratTypingSeq_stable {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) {i j : ℕ} (hij : i ≤ j) {p : Assoc}
    (hp : strat.strat p.2 ≤ i) :
    p ∈ stratTypingSeq S strat.strat G j ↔ p ∈ stratTypingSeq S strat.strat G i := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  clear hij
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
      exact (mem_stratTypingSeq_succ_iff hAcyclic hWFExtra hNEF hDClosed strat G (i + k)
        (by omega)).trans ih

/-! ### The algorithm -/

/-- `prove(n, z, Hyp)`: the recursive validation algorithm.
`U` is a fixed finite superset of each pair that the recursion can reach.
The termination measure is the part of `U` that is not yet in `Hyp`, as in 2017.

The local check of line 6 is decided with classical logic.
The proofs about `proveAux` must use the same `Decidable` instance as the definition.
(`refineStep` in `ShexLean/InheritanceCore/Algorithm1.lean` has the same property.) -/
noncomputable def proveAux (S : Schema E) (G : Graph) (U : Finset Assoc) :
    RDFNode → Label → Finset Assoc → Bool
  | n, z, Hyp =>
    if (n, z) ∈ Hyp then true
    else if (n, z) ∉ U then false
    else
      let Hyp' := insert (n, z) Hyp
      let cand := (depSet S G n z ∩ U) \ Hyp'
      let Dep := cand.filter (fun p => proveAux S G U p.1 p.2 Hyp' = true)
      haveI := Classical.propDecidable (S.locallyCorrect G (Dep ∪ Hyp') (n, z))
      decide (S.locallyCorrect G (Dep ∪ Hyp') (n, z))
  termination_by _n _z Hyp => (U \ Hyp).card
  decreasing_by
    all_goals (
      rename_i h1 h2
      simp only [not_not] at h2
      have hmem : (n, z) ∈ U \ Hyp := Finset.mem_sdiff.mpr ⟨h2, h1⟩
      have heq : U \ insert (n, z) Hyp = (U \ Hyp).erase (n, z) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [heq]
      exact Finset.card_erase_lt_of_mem hmem
    )

/-- `prove(n, z, ∅)`, with the universe `Nodes(G) × (Y ∪ X)` of Definition 8.
The algorithm does not use a stratification. -/
noncomputable def prove (S : Schema E) (G : Graph) (n : RDFNode) (z : Label) : Bool :=
  proveAux S G (G.nodes ×ˢ (S.Y ∪ S.X)) n z ∅

/-- `Dep` (lines 3–5), with a name. -/
noncomputable def proveDep (S : Schema E) (G : Graph) (U : Finset Assoc) (n : RDFNode)
    (z : Label) (Hyp : Finset Assoc) : Finset Assoc :=
  ((depSet S G n z ∩ U) \ insert (n, z) Hyp).filter
    (fun p => proveAux S G U p.1 p.2 (insert (n, z) Hyp) = true)

theorem proveAux_of_mem {S : Schema E} {G : Graph} {U : Finset Assoc} {n : RDFNode}
    {z : Label} {Hyp : Finset Assoc} (h : (n, z) ∈ Hyp) :
    proveAux S G U n z Hyp = true := by
  rw [proveAux.eq_1]; simp [h]

/-- One unfolding step of `proveAux`, in the recursive case.
As in 2017, the proof uses `rw` with the equation lemma, not `unfold`.
`unfold` also unfolds the nested call, with a second `Decidable` instance. -/
theorem proveAux_unfold {S : Schema E} {G : Graph} {U : Finset Assoc} {n : RDFNode}
    {z : Label} {Hyp : Finset Assoc} (h1 : (n, z) ∉ Hyp) (h2 : (n, z) ∈ U) :
    proveAux S G U n z Hyp = true ↔
      S.locallyCorrect G (proveDep S G U n z Hyp ∪ insert (n, z) Hyp) (n, z) := by
  rw [proveAux.eq_1]
  simp only [h1, h2, ite_eq_right, not_false_eq_true, not_true_eq_false, decide_eq_true_eq,
    proveDep]

theorem card_sdiff_insert_lt {U Hyp : Finset Assoc} {p : Assoc} (h1 : p ∉ Hyp) (h2 : p ∈ U)
    {k : ℕ} (hk : (U \ Hyp).card ≤ k) : (U \ insert p Hyp).card < k := by
  have hmem : p ∈ U \ Hyp := Finset.mem_sdiff.mpr ⟨h2, h1⟩
  have heq : U \ insert p Hyp = (U \ Hyp).erase p := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq]
  exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem hmem) hk

/-! ### The support of a computation -/

/-- The pairs that `proveAux` commits to when it
computes `proveAux S G U n z Hyp`: `(n, z)` and,
transitively, each pair that `Dep` confirms.
The soundness proof uses it to make a witness typing, as in 2017. -/
noncomputable def provSupp (S : Schema E) (G : Graph) (U : Finset Assoc) :
    RDFNode → Label → Finset Assoc → Finset Assoc
  | n, z, Hyp =>
    if (n, z) ∈ Hyp then ∅
    else if (n, z) ∉ U then ∅
    else
      let Dep := proveDep S G U n z Hyp
      insert (n, z) (Dep ∪ Dep.biUnion (fun p => provSupp S G U p.1 p.2 (insert (n, z) Hyp)))
  termination_by _n _z Hyp => (U \ Hyp).card
  decreasing_by
    all_goals (
      rename_i h1 h2
      simp only [not_not] at h2
      exact card_sdiff_insert_lt h1 h2 le_rfl
    )

theorem provSupp_unfold {S : Schema E} {G : Graph} {U : Finset Assoc} {n : RDFNode}
    {z : Label} {Hyp : Finset Assoc} (h1 : (n, z) ∉ Hyp) (h2 : (n, z) ∈ U) :
    provSupp S G U n z Hyp =
      insert (n, z) (proveDep S G U n z Hyp ∪
        (proveDep S G U n z Hyp).biUnion (fun p => provSupp S G U p.1 p.2 (insert (n, z) Hyp))) := by
  rw [provSupp.eq_1]
  simp only [h1, h2, ite_eq_right, not_false_eq_true, not_true_eq_false]

theorem provSupp_of_mem {S : Schema E} {G : Graph} {U : Finset Assoc} {n : RDFNode}
    {z : Label} {Hyp : Finset Assoc} (h : (n, z) ∈ Hyp) : provSupp S G U n z Hyp = ∅ := by
  rw [provSupp.eq_1]; simp [h]

theorem provSupp_of_not_mem_U {S : Schema E} {G : Graph} {U : Finset Assoc} {n : RDFNode}
    {z : Label} {Hyp : Finset Assoc} (h1 : (n, z) ∉ Hyp) (h2 : (n, z) ∉ U) :
    provSupp S G U n z Hyp = ∅ := by
  rw [provSupp.eq_1]; simp [h1, h2]

theorem mem_provSupp_self {S : Schema E} {G : Graph} {U : Finset Assoc} {n : RDFNode}
    {z : Label} {Hyp : Finset Assoc} (h1 : (n, z) ∉ Hyp) (h2 : (n, z) ∈ U) :
    (n, z) ∈ provSupp S G U n z Hyp := by
  rw [provSupp_unfold h1 h2]; exact Finset.mem_insert_self _ _

theorem dep_subset_provSupp {S : Schema E} {G : Graph} {U : Finset Assoc} {n : RDFNode}
    {z : Label} {Hyp : Finset Assoc} (h1 : (n, z) ∉ Hyp) (h2 : (n, z) ∈ U) :
    proveDep S G U n z Hyp ⊆ provSupp S G U n z Hyp := by
  rw [provSupp_unfold h1 h2]
  exact Finset.subset_union_left.trans (Finset.subset_insert _ _)

theorem provSupp_subset_of_mem_dep {S : Schema E} {G : Graph} {U : Finset Assoc}
    {n : RDFNode} {z : Label} {Hyp : Finset Assoc} (h1 : (n, z) ∉ Hyp) (h2 : (n, z) ∈ U)
    {p : Assoc} (hp : p ∈ proveDep S G U n z Hyp) :
    provSupp S G U p.1 p.2 (insert (n, z) Hyp) ⊆ provSupp S G U n z Hyp := by
  rw [provSupp_unfold h1 h2]
  refine Finset.Subset.trans ?_ (Finset.subset_insert _ _)
  exact Finset.Subset.trans
    (Finset.subset_biUnion_of_mem (fun p => provSupp S G U p.1 p.2 (insert (n, z) Hyp)) hp)
    Finset.subset_union_right

omit [InheritanceSemantics E] in
/-- A pair of `dep(n, z)` is a node of `G` with a label
of `Y ∪ X`, at a stratum `≤` the stratum of `z`. -/
theorem depSet_bounds {S : Schema E} (hDClosed : S.DClosed) (strat : Stratification S)
    {G : Graph} {n : RDFNode} {z : Label} (hz : z ∈ S.Y ∪ S.X) {p : Assoc}
    (hp : p ∈ depSet S G n z) :
    p.1 ∈ G.nodes ∧ p.2 ∈ S.Y ∪ S.X ∧ strat.strat p.2 ≤ strat.strat z := by
  obtain ⟨hp1, hp2⟩ := mem_depSet.mp hp
  exact ⟨neighObjs_subset_nodes G n hp1, Schema.reach_subset_YX hp2,
    Schema.strat_le_of_mem_reach hDClosed strat hz hp2⟩

/-- Each pair of the support of `(n, z)` is a node of `G`
with a label of `Y ∪ X`, at a stratum `≤` the stratum of `z`.
The bound stays true at each recursion depth. -/
theorem provSupp_bounds {S : Schema E} (hDClosed : S.DClosed) (strat : Stratification S)
    (G : Graph) (U : Finset Assoc) :
    ∀ k : ℕ, ∀ Hyp : Finset Assoc, (U \ Hyp).card ≤ k →
      ∀ n z, z ∈ S.Y ∪ S.X → n ∈ G.nodes → ∀ q ∈ provSupp S G U n z Hyp,
        strat.strat q.2 ≤ strat.strat z ∧ q.2 ∈ S.Y ∪ S.X ∧ q.1 ∈ G.nodes := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Hyp hk n z hzY hn q hq
    by_cases hinHyp : (n, z) ∈ Hyp
    · rw [provSupp_of_mem hinHyp] at hq; simp at hq
    by_cases hinU : (n, z) ∈ U
    · rw [provSupp_unfold hinHyp hinU] at hq
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion] at hq
      rcases hq with rfl | hqDep | ⟨p, hpDep, hqSup⟩
      · exact ⟨le_refl _, hzY, hn⟩
      · obtain ⟨h1, h2, h3⟩ := depSet_bounds hDClosed strat hzY
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqDep).1).1).1
        exact ⟨h3, h2, h1⟩
      · obtain ⟨hp1, hp2, hp3⟩ := depSet_bounds hDClosed strat hzY
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpDep).1).1).1
        have hres := ih _ (card_sdiff_insert_lt hinHyp hinU hk) (insert (n, z) Hyp) le_rfl
          p.1 p.2 hp2 hp1 q hqSup
        exact ⟨hres.1.trans hp3, hres.2⟩
    · rw [provSupp_of_not_mem_U hinHyp hinU] at hq
      simp at hq

/-! ### Correctness, stratum by stratum -/

/-- The statement to prove at stratum `i`.
Let `Hyp` be a set whose part at strata `≤ i` is already known to be correct.
Then `proveAux` decides the membership in the typing
of stratum `i`, for each label at stratum `i`. -/
def MainProp (S : Schema E) (strat : Stratification S) (G : Graph) (U : Finset Assoc)
    (i : ℕ) : Prop :=
  ∀ Hyp : Finset Assoc,
    (∀ p ∈ Hyp, p.2 ∈ S.stratum strat.strat i → p ∈ stratTypingSeq S strat.strat G i) →
    ∀ n z, strat.strat z = i → z ∈ S.Y ∪ S.X →
      (proveAux S G U n z Hyp = true ↔ (n, z) ∈ stratTypingSeq S strat.strat G i)

/-- The invariant on `Hyp` goes down to a lower stratum `j < i`.
`T` is a typing that is correct on the strata `< i`.
(In the completeness proof, `T` is the typing of stratum `i`.
In the soundness proof, it is the witness typing.) -/
theorem hyp_down {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) {i j : ℕ} (hji : j < i) {Hyp : Finset Assoc}
    {n : RDFNode} {z : Label} (hzi : strat.strat z = i) {T : Typing}
    (hHyp : ∀ p ∈ Hyp, p.2 ∈ S.stratum strat.strat i → p ∈ T)
    (hTneg : ∀ p : Assoc, strat.strat p.2 < i → p ∈ T → p ∈ stratTypingSeq S strat.strat G i) :
    ∀ p ∈ insert (n, z) Hyp, p.2 ∈ S.stratum strat.strat j →
      p ∈ stratTypingSeq S strat.strat G j := by
  intro p hp hpj
  obtain ⟨hpY, hple⟩ := Schema.mem_stratum.mp hpj
  rcases Finset.mem_insert.mp hp with rfl | hpHyp
  · exfalso; simp only at hple; omega
  · have hpT := hHyp p hpHyp (Schema.mem_stratum.mpr ⟨hpY, by omega⟩)
    exact (mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G hji.le hple).mp
      (hTneg p (by omega) hpT)

/-- For a label at a lower stratum, the recursive call
decides the membership in the typing of stratum `i`.
This uses the induction hypothesis on the strata, and stability. -/
theorem lower_iff {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (U : Finset Assoc) {i : ℕ}
    (outerIH : ∀ j < i, MainProp S strat G U j) {Hyp : Finset Assoc} {n : RDFNode} {z : Label}
    (hzi : strat.strat z = i) {T : Typing}
    (hHyp : ∀ p ∈ Hyp, p.2 ∈ S.stratum strat.strat i → p ∈ T)
    (hTneg : ∀ p : Assoc, strat.strat p.2 < i → p ∈ T → p ∈ stratTypingSeq S strat.strat G i)
    {p : Assoc} (hpY : p.2 ∈ S.Y ∪ S.X) (hplt : strat.strat p.2 < i) :
    proveAux S G U p.1 p.2 (insert (n, z) Hyp) = true ↔
      p ∈ stratTypingSeq S strat.strat G i := by
  rw [outerIH _ hplt (insert (n, z) Hyp)
    (hyp_down hAcyclic hWFExtra hNEF hDClosed strat G hplt hzi hHyp hTneg) p.1 p.2 rfl hpY]
  exact (mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G hplt.le le_rfl).symm

/-- Completeness at stratum `i`: if `(n, z)` is in the
typing of stratum `i`, then `proveAux` confirms it.
The proof is an induction on the termination measure.
It applies local monotonicity from the typing of stratum `i` to `Dep ∪ Hyp'`. -/
theorem completeness_step [LocalSemantics E] {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (U : Finset Assoc)
    (hU : U = G.nodes ×ˢ (S.Y ∪ S.X)) (i : ℕ) (outerIH : ∀ j < i, MainProp S strat G U j) :
    ∀ Hyp : Finset Assoc,
      (∀ p ∈ Hyp, p.2 ∈ S.stratum strat.strat i → p ∈ stratTypingSeq S strat.strat G i) →
      ∀ n z, strat.strat z = i → z ∈ S.Y ∪ S.X → (n, z) ∈ stratTypingSeq S strat.strat G i →
      proveAux S G U n z Hyp = true := by
  have key : ∀ k : ℕ, ∀ Hyp : Finset Assoc, (U \ Hyp).card ≤ k →
      (∀ p ∈ Hyp, p.2 ∈ S.stratum strat.strat i → p ∈ stratTypingSeq S strat.strat G i) →
      ∀ n z, strat.strat z = i → z ∈ S.Y ∪ S.X → (n, z) ∈ stratTypingSeq S strat.strat G i →
      proveAux S G U n z Hyp = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k innerIH =>
      intro Hyp hk hHyp n z hzi hzY hmem
      by_cases hinHyp : (n, z) ∈ Hyp
      · exact proveAux_of_mem hinHyp
      obtain ⟨hn, -, -⟩ := mem_stratTypingSeq_bounds hAcyclic hWFExtra hNEF hDClosed strat G hmem
      have hzU : (n, z) ∈ U := hU ▸ Finset.mem_product.mpr ⟨hn, hzY⟩
      have hLC : S.locallyCorrect G (stratTypingSeq S strat.strat G i) (n, z) :=
        (locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hzY hzi.le).mp
          (Schema.correctTyping_iff.mp
            (stratTypingSeq_correct hAcyclic hWFExtra hNEF hDClosed strat G i).2 (n, z) hmem)
      have hcard := card_sdiff_insert_lt hinHyp hzU hk
      have hHyp' : ∀ p ∈ insert (n, z) Hyp, p.2 ∈ S.stratum strat.strat i →
          p ∈ stratTypingSeq S strat.strat G i := by
        intro p hp hp2
        rcases Finset.mem_insert.mp hp with rfl | hpHyp
        · exact hmem
        · exact hHyp p hpHyp hp2
      have hrec : ∀ p ∈ depSet S G n z, p ∈ stratTypingSeq S strat.strat G i →
          proveAux S G U p.1 p.2 (insert (n, z) Hyp) = true := by
        intro p hp hpmem
        obtain ⟨-, hpY, hple⟩ := depSet_bounds hDClosed strat hzY hp
        by_cases hpHyp : p ∈ insert (n, z) Hyp
        · exact proveAux_of_mem hpHyp
        rcases eq_or_lt_of_le (hzi ▸ hple) with heq | hlt
        · exact innerIH _ hcard (insert (n, z) Hyp) le_rfl hHyp' p.1 p.2 heq hpY hpmem
        · exact (lower_iff hAcyclic hWFExtra hNEF hDClosed strat G U outerIH hzi hHyp
            (fun _ _ h => h) hpY hlt).mpr hpmem
      have hinDep : ∀ p ∈ depSet S G n z, proveAux S G U p.1 p.2 (insert (n, z) Hyp) = true →
          p ∈ proveDep S G U n z Hyp ∪ insert (n, z) Hyp := by
        intro p hp htrue
        by_cases hpHyp : p ∈ insert (n, z) Hyp
        · exact Finset.mem_union_right _ hpHyp
        · obtain ⟨hp1, hp2, -⟩ := depSet_bounds hDClosed strat hzY hp
          have hpU : p ∈ U := hU ▸ Finset.mem_product.mpr ⟨hp1, hp2⟩
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hp, hpU⟩, hpHyp⟩, htrue⟩)
      rw [proveAux_unfold hinHyp hzU]
      refine locallyCorrect_localMono hAcyclic hWFExtra hNEF hDClosed strat hzY hzi.le ?_ ?_ hLC
      · intro p hp hpmem
        exact hinDep p hp (hrec p hp hpmem)
      · intro p hp hplt
        obtain ⟨-, hpY, -⟩ := depSet_bounds hDClosed strat hzY hp
        constructor
        · intro hpmem
          exact hinDep p hp (hrec p hp hpmem)
        · intro hpin
          rcases Finset.mem_union.mp hpin with hd | hh
          · exact (lower_iff hAcyclic hWFExtra hNEF hDClosed strat G U outerIH hzi hHyp
              (fun _ _ h => h) hpY hplt).mp (Finset.mem_filter.mp hd).2
          · rcases Finset.mem_insert.mp hh with rfl | hpHyp
            · exfalso; simp only at hplt; omega
            · exact hHyp p hpHyp (Schema.mem_stratum.mpr ⟨hpY, hplt.le⟩)
  exact fun Hyp hHyp n z hzi hzY hmem => key _ Hyp le_rfl hHyp n z hzi hzY hmem

/-- Soundness at stratum `i`: if `proveAux` confirms
`(n, z)`, then `(n, z)` is in the typing of stratum `i`.

As in 2017, the proof makes an explicit witness:
`T := (typing of stratum i) ∪ (the support of the computation, at stratum i)`.
It shows that `T` is a correct typing of `S^σ_i` that agrees with the lower strata.
Thus, `T` is a subset of the typing of stratum `i`
(`subset_maxTypingAgreeing`), and `(n, z) ∈ T`.
`T` is fixed one time, before the induction on the termination measure.
Thus, a pair that is in progress on the call stack is in `T` by hypothesis. -/
theorem soundness_step [LocalSemantics E] {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (U : Finset Assoc)
    (hU : U = G.nodes ×ˢ (S.Y ∪ S.X)) (i : ℕ) (outerIH : ∀ j < i, MainProp S strat G U j) :
    ∀ Hyp : Finset Assoc,
      (∀ p ∈ Hyp, p.2 ∈ S.stratum strat.strat i → p ∈ stratTypingSeq S strat.strat G i) →
      ∀ n z, strat.strat z = i → z ∈ S.Y ∪ S.X → proveAux S G U n z Hyp = true →
      (n, z) ∈ stratTypingSeq S strat.strat G i := by
  have key : ∀ (T : Typing), stratTypingSeq S strat.strat G i ⊆ T →
      (∀ p : Assoc, strat.strat p.2 < i → (p ∈ T ↔ p ∈ stratTypingSeq S strat.strat G i)) →
      ∀ k : ℕ, ∀ Hyp : Finset Assoc, (U \ Hyp).card ≤ k →
      (∀ p ∈ Hyp, p.2 ∈ S.stratum strat.strat i → p ∈ T) →
      ∀ n z, strat.strat z = i → z ∈ S.Y ∪ S.X → (n, z) ∉ Hyp → (n, z) ∈ U →
      proveAux S G U n z Hyp = true →
      (provSupp S G U n z Hyp).filter (fun q => strat.strat q.2 = i) ⊆ T →
      ∀ q ∈ (provSupp S G U n z Hyp).filter (fun q => strat.strat q.2 = i),
        S.locallyCorrect G T q := by
    intro T hST hTneg k
    have hTneg' : ∀ p : Assoc, strat.strat p.2 < i → p ∈ T →
        p ∈ stratTypingSeq S strat.strat G i := fun p hp h => (hTneg p hp).mp h
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro Hyp hk hHyp n z hzi hzY hinHyp hinU htrue hWsub q hq
      have hnzT : (n, z) ∈ T :=
        hWsub (Finset.mem_filter.mpr ⟨mem_provSupp_self hinHyp hinU, hzi⟩)
      have hcard := card_sdiff_insert_lt hinHyp hinU hk
      have hHyp' : ∀ r ∈ insert (n, z) Hyp, r.2 ∈ S.stratum strat.strat i → r ∈ T := by
        intro r hr hr2
        rcases Finset.mem_insert.mp hr with rfl | hrHyp
        · exact hnzT
        · exact hHyp r hrHyp hr2
      have hcandOf : ∀ p ∈ depSet S G n z, p ∉ insert (n, z) Hyp →
          proveAux S G U p.1 p.2 (insert (n, z) Hyp) = true → p ∈ proveDep S G U n z Hyp := by
        intro p hp hpHyp htr
        obtain ⟨hp1, hp2, -⟩ := depSet_bounds hDClosed strat hzY hp
        have hpU : p ∈ U := hU ▸ Finset.mem_product.mpr ⟨hp1, hp2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hp, hpU⟩, hpHyp⟩, htr⟩
      have hrecT : ∀ p ∈ depSet S G n z,
          proveAux S G U p.1 p.2 (insert (n, z) Hyp) = true → p ∈ T := by
        intro p hp hptrue
        obtain ⟨-, hpY, hple⟩ := depSet_bounds hDClosed strat hzY hp
        by_cases hpHyp : p ∈ insert (n, z) Hyp
        · exact hHyp' p hpHyp (Schema.mem_stratum.mpr ⟨hpY, hzi ▸ hple⟩)
        rcases eq_or_lt_of_le (hzi ▸ hple) with heq | hlt
        · exact hWsub (Finset.mem_filter.mpr
            ⟨dep_subset_provSupp hinHyp hinU (hcandOf p hp hpHyp hptrue), heq⟩)
        · exact hST ((lower_iff hAcyclic hWFExtra hNEF hDClosed strat G U outerIH hzi hHyp
            hTneg' hpY hlt).mp hptrue)
      have handleP : ∀ p ∈ proveDep S G U n z Hyp,
          ∀ q' ∈ provSupp S G U p.1 p.2 (insert (n, z) Hyp), strat.strat q'.2 = i →
          S.locallyCorrect G T q' := by
        intro p hpDep q' hq' hq'i
        obtain ⟨hpcand, hptrue⟩ := Finset.mem_filter.mp hpDep
        obtain ⟨hpdepU, hpnotHyp⟩ := Finset.mem_sdiff.mp hpcand
        obtain ⟨hpdep, hpU⟩ := Finset.mem_inter.mp hpdepU
        obtain ⟨hpn, hpY, hple⟩ := depSet_bounds hDClosed strat hzY hpdep
        have hp2eq : strat.strat p.2 = i := by
          have hb := (provSupp_bounds hDClosed strat G U _ (insert (n, z) Hyp) le_rfl
            p.1 p.2 hpY hpn q' hq').1
          omega
        have hWsub' : (provSupp S G U p.1 p.2 (insert (n, z) Hyp)).filter
            (fun r => strat.strat r.2 = i) ⊆ T := by
          intro r hr
          obtain ⟨hrmem, hri⟩ := Finset.mem_filter.mp hr
          exact hWsub (Finset.mem_filter.mpr
            ⟨provSupp_subset_of_mem_dep hinHyp hinU hpDep hrmem, hri⟩)
        exact ih _ hcard (insert (n, z) Hyp) le_rfl hHyp' p.1 p.2 hp2eq hpY hpnotHyp hpU hptrue
          hWsub' q' (Finset.mem_filter.mpr ⟨hq', hq'i⟩)
      rw [provSupp_unfold hinHyp hinU] at hq
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
        at hq
      obtain ⟨hqcase, hqi⟩ := hq
      rcases hqcase with rfl | hqDep | ⟨p, hpDep, hqSup⟩
      · rw [proveAux_unfold hinHyp hinU] at htrue
        have hfwd : ∀ p ∈ depSet S G n z,
            p ∈ proveDep S G U n z Hyp ∪ insert (n, z) Hyp → p ∈ T := by
          intro p hp hpin
          obtain ⟨-, hpY, hple⟩ := depSet_bounds hDClosed strat hzY hp
          rcases Finset.mem_union.mp hpin with hd | hh
          · exact hrecT p hp (Finset.mem_filter.mp hd).2
          · exact hHyp' p hh (Schema.mem_stratum.mpr ⟨hpY, hzi ▸ hple⟩)
        refine locallyCorrect_localMono hAcyclic hWFExtra hNEF hDClosed strat hzY hzi.le
          hfwd ?_ htrue
        intro p hp hplt
        obtain ⟨-, hpY, -⟩ := depSet_bounds hDClosed strat hzY hp
        refine ⟨hfwd p hp, fun hpT => ?_⟩
        by_cases hpHyp : p ∈ insert (n, z) Hyp
        · exact Finset.mem_union_right _ hpHyp
        · exact Finset.mem_union_left _ (hcandOf p hp hpHyp
            ((lower_iff hAcyclic hWFExtra hNEF hDClosed strat G U outerIH hzi hHyp hTneg'
              hpY hplt).mpr (hTneg' p hplt hpT)))
      · obtain ⟨hqcand, _⟩ := Finset.mem_filter.mp hqDep
        obtain ⟨hqdU, hqnotHyp⟩ := Finset.mem_sdiff.mp hqcand
        exact handleP q hqDep q (mem_provSupp_self hqnotHyp (Finset.mem_inter.mp hqdU).2) hqi
      · exact handleP p hpDep q hqSup hqi
  intro Hyp hHyp n z hzi hzY htrue
  by_cases hinHyp : (n, z) ∈ Hyp
  · exact hHyp (n, z) hinHyp (Schema.mem_stratum.mpr ⟨hzY, hzi.le⟩)
  by_cases hinU : (n, z) ∈ U
  swap
  · exfalso
    rw [proveAux.eq_1] at htrue
    simp [hinHyp, hinU] at htrue
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := strat.mem_range z hzY; omega⟩
  have hn : n ∈ G.nodes := (Finset.mem_product.mp (hU ▸ hinU)).1
  have hbounds : ∀ {p : Assoc}, p ∈ stratTypingSeq S strat.strat G i →
      p.1 ∈ G.nodes ∧ p.2 ∈ S.Y ∪ S.X ∧ strat.strat p.2 ≤ i :=
    fun h => mem_stratTypingSeq_bounds hAcyclic hWFExtra hNEF hDClosed strat G h
  set W := (provSupp S G U n z Hyp).filter (fun q => strat.strat q.2 = i) with hWdef
  set T0 := stratTypingSeq S strat.strat G i ∪ W with hT0def
  have hST : stratTypingSeq S strat.strat G i ⊆ T0 := Finset.subset_union_left
  have hTneg0 : ∀ p : Assoc, strat.strat p.2 < i →
      (p ∈ T0 ↔ p ∈ stratTypingSeq S strat.strat G i) := by
    intro p hp
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact h1
      · exact absurd (Finset.mem_filter.mp h2).2 (by omega)
    · exact fun h => Finset.mem_union_left _ h
  have hWsub : W ⊆ T0 := Finset.subset_union_right
  have hmemT0 : (n, z) ∈ T0 :=
    hWsub (Finset.mem_filter.mpr ⟨mem_provSupp_self hinHyp hinU, hzi⟩)
  have hWbounds : ∀ q ∈ W, q.1 ∈ G.nodes ∧ q.2 ∈ S.Y ∪ S.X ∧ strat.strat q.2 = i := by
    intro q hq
    obtain ⟨hqmem, hqi⟩ := Finset.mem_filter.mp hq
    have hb := provSupp_bounds hDClosed strat G U _ Hyp le_rfl n z hzY hn q hqmem
    exact ⟨hb.2.2, hb.2.1, hqi⟩
  have hCorrect : (S.stratRestrict strat.strat i).CorrectTyping G T0 := by
    rw [Schema.correctTyping_iff]
    rintro ⟨n', z'⟩ hq
    rcases Finset.mem_union.mp hq with hS | hW
    · obtain ⟨-, hz'Y, hz'i⟩ := hbounds hS
      rw [locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hz'Y hz'i]
      have hLC : S.locallyCorrect G (stratTypingSeq S strat.strat G i) (n', z') :=
        (locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hz'Y hz'i).mp
          (Schema.correctTyping_iff.mp
            (stratTypingSeq_correct hAcyclic hWFExtra hNEF hDClosed strat G i).2 (n', z') hS)
      exact locallyCorrect_localMono hAcyclic hWFExtra hNEF hDClosed strat hz'Y hz'i
        (fun p _ hp => hST hp) (fun p _ hp => (hTneg0 p hp).symm) hLC
    · obtain ⟨-, hz'Y, hz'i⟩ := hWbounds _ hW
      rw [locallyCorrect_stratRestrict_iff hAcyclic hDClosed strat hz'Y hz'i.le]
      exact key T0 hST hTneg0 _ Hyp le_rfl (fun p hp hp2 => hST (hHyp p hp hp2)) n z hzi hzY
        hinHyp hinU htrue hWsub (n', z') hW
  have hSubUniv : T0 ⊆ (S.stratRestrict strat.strat i).univTyping G := by
    intro p hp
    have hb : p.1 ∈ G.nodes ∧ p.2 ∈ S.Y ∪ S.X ∧ strat.strat p.2 ≤ i := by
      rcases Finset.mem_union.mp hp with hS | hW
      · exact hbounds hS
      · obtain ⟨h1, h2, h3⟩ := hWbounds p hW
        exact ⟨h1, h2, h3.le⟩
    exact Finset.mem_product.mpr ⟨hb.1, Schema.mem_stratRestrict_YX.mpr ⟨hb.2.1, hb.2.2⟩⟩
  have hAgree : restrictTyping T0 (S.stratum strat.strat j) =
      restrictTyping (stratTypingSeq S strat.strat G j) (S.stratum strat.strat j) := by
    ext ⟨n', z'⟩
    rw [mem_restrictTyping, mem_restrictTyping]
    constructor
    · rintro ⟨h, hz'⟩
      have hz'j := (Schema.mem_stratum.mp hz').2
      rcases Finset.mem_union.mp h with hS | hW
      · exact ⟨(mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G
          (show j ≤ i by omega) (p := (n', z')) hz'j).mp hS, hz'⟩
      · exfalso
        have := (Finset.mem_filter.mp hW).2
        simp only at this
        omega
    · rintro ⟨h, hz'⟩
      have hz'j := (Schema.mem_stratum.mp hz').2
      exact ⟨Finset.mem_union_left _ ((mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed
        strat G (show j ≤ i by omega) (p := (n', z')) hz'j).mpr h), hz'⟩
  have hsub := subset_maxTypingAgreeing hSubUniv hCorrect hAgree
  have hival : stratTypingSeq S strat.strat G i =
      maxTypingAgreeing (S.stratRestrict strat.strat i) G (S.stratum strat.strat j)
        (stratTypingSeq S strat.strat G j) := by
    subst hj; rfl
  rw [← hival] at hsub
  exact hsub hmemT0

/-- `MainProp` is true at each stratum. -/
theorem mainThm [LocalSemantics E] {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (U : Finset Assoc)
    (hU : U = G.nodes ×ˢ (S.Y ∪ S.X)) : ∀ i : ℕ, MainProp S strat G U i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i outerIH =>
    intro Hyp hHyp n z hzi hzY
    exact ⟨soundness_step hAcyclic hWFExtra hNEF hDClosed strat G U hU i outerIH Hyp hHyp n z
        hzi hzY,
      completeness_step hAcyclic hWFExtra hNEF hDClosed strat G U hU i outerIH Hyp hHyp n z
        hzi hzY⟩

/-- **The recursive validation algorithm is correct.**
`prove S G n z` decides `(n, z) ∈ τ_max(S,σ,G)`
(Definition 8), for each node `n` and each label `z`.
The algorithm does not use `σ`.
Thus, this theorem also gives a second proof that
`τ_max(S,σ,G)` does not depend on `σ` (Lemma 2). -/
theorem prove_correct [LocalSemantics E] {S : Schema E} (hAcyclic : S.ExtAcyclic)
    (hWFExtra : S.WellFormedExtra) (hNEF : S.NotIsExtendsFree) (hDClosed : S.DClosed)
    (strat : Stratification S) (G : Graph) (n : RDFNode) (z : Label) :
    prove S G n z = true ↔ (n, z) ∈ Typing8 G S strat := by
  by_cases hzY : z ∈ S.Y ∪ S.X
  · have hmain := mainThm hAcyclic hWFExtra hNEF hDClosed strat G (G.nodes ×ˢ (S.Y ∪ S.X)) rfl
      (strat.strat z) ∅ (by simp) n z rfl hzY
    unfold prove Typing8
    rw [hmain]
    exact (mem_stratTypingSeq_stable hAcyclic hWFExtra hNEF hDClosed strat G
      (strat.mem_range z hzY).2 (p := (n, z)) le_rfl).symm
  · have hnot : (n, z) ∉ Typing8 G S strat := fun h =>
      hzY (mem_stratTypingSeq_bounds hAcyclic hWFExtra hNEF hDClosed strat G h).2.1
    have hfalse : prove S G n z = false := by
      have hU : (n, z) ∉ G.nodes ×ˢ (S.Y ∪ S.X) := fun h => hzY (Finset.mem_product.mp h).2
      unfold prove
      have hE : (n, z) ∉ (∅ : Finset Assoc) := Finset.notMem_empty _
      rw [proveAux.eq_1]
      simp only [hE, hU, not_false_eq_true, ↓reduceIte]
    simp [hfalse, hnot]

end ShexLean.InheritanceCore
