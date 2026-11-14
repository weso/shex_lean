import ShexLean.InheritanceCore.MaxTyping
import ShexLean.InheritanceCore.TripleMatch

/-!
Node locality of the satisfaction relation.
The recursive validation algorithm (`ShexLean/InheritanceCore/Algorithm2.lean`) needs this fact.

`satisfies_transfer` of `InheritanceSemantics` is about labels.
It tells that `Satisfies` depends on `τ` only through
the labels that the shape expression can reach.
But it asks for agreement at all the nodes of the graph.
The recursive algorithm keeps only the node-type
associations of the neighbours of the current node.
Thus, it needs a second fact, about nodes:

> `n, τ ⊨_S s` depends on `τ` only at the objects of the triples of `neigh_G(n)`.

In Tables 1–3, each lookup in `τ` is `τ.has o z`, where
`o` is the object of a triple of a part of `neigh_G(n)`.
Thus, this fact is true for each development.
The class `LocalSemantics` records it.
This file also proves the part of the fact that the developments share: Table 1 and rule 17.
-/

namespace ShexLean.InheritanceCore

/-- The objects of the triples of `neigh_G(n)`.
These are the only nodes at which `n, τ ⊨_S s` uses `τ`. -/
def neighObjs (G : Graph) (n : RDFNode) : Finset RDFNode := (neigh G n).image Triple.obj

theorem mem_neighObjs {G : Graph} {n o : RDFNode} :
    o ∈ neighObjs G n ↔ ∃ t ∈ neigh G n, t.obj = o :=
  Finset.mem_image

/-- The neighbours of a node are nodes of the graph. -/
theorem neighObjs_subset_nodes (G : Graph) (n : RDFNode) : neighObjs G n ⊆ G.nodes := by
  intro o ho
  obtain ⟨t, ht, rfl⟩ := mem_neighObjs.mp ho
  have htG : t ∈ G := (Finset.mem_filter.mp ht).1
  unfold Graph.nodes
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ htG)

/-- `τ1` and `τ2` give the same labels to the object of each triple of `M`. -/
def NodeAgree (τ1 τ2 : Typing) (M : Finset Triple) : Prop :=
  ∀ t ∈ M, ∀ z, (t.obj, z) ∈ τ1 ↔ (t.obj, z) ∈ τ2

theorem NodeAgree.mono {τ1 τ2 : Typing} {M M' : Finset Triple} (h : NodeAgree τ1 τ2 M)
    (hM : M' ⊆ M) : NodeAgree τ1 τ2 M' :=
  fun t ht => h t (hM ht)

/-- `NodeAgree` on `neigh_G(n)` follows from agreement at the neighbours of `n`. -/
theorem nodeAgree_neigh {τ1 τ2 : Typing} {G : Graph} {n : RDFNode}
    (h : ∀ o z, o ∈ neighObjs G n → ((o, z) ∈ τ1 ↔ (o, z) ∈ τ2)) :
    NodeAgree τ1 τ2 (neigh G n) :=
  fun t ht z => h t.obj z (mem_neighObjs.mpr ⟨t, ht, rfl⟩)

/-! ### The parts of a disjoint union are subsets -/

theorem DisjointUnion.subset_left {N N1 N2 : Finset Triple} (h : DisjointUnion N N1 N2) :
    N1 ⊆ N := by
  rw [h.2]; exact Finset.subset_union_left

theorem DisjointUnion.subset_right {N N1 N2 : Finset Triple} (h : DisjointUnion N N1 N2) :
    N2 ⊆ N := by
  rw [h.2]; exact Finset.subset_union_right

theorem DisjointUnionList.subset_of_mem {N : Finset Triple} {Ns : List (Finset Triple)}
    (h : DisjointUnionList N Ns) {Ni : Finset Triple} (hNi : Ni ∈ Ns) : Ni ⊆ N := by
  rw [h.2]
  clear h
  induction Ns with
  | nil => simp at hNi
  | cons N0 Ns ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hNi with rfl | hNi'
      · exact Finset.subset_union_left
      · exact (ih hNi').trans Finset.subset_union_right

theorem DisjointUnionOn.subset_left {M M' : Finset Triple} {Idx : Finset Label}
    {Mx : Label → Finset Triple} (h : DisjointUnionOn M M' Idx Mx) : M' ⊆ M := by
  rw [h.2.2]; exact Finset.subset_union_left

theorem DisjointUnionOn.subset_part {M M' : Finset Triple} {Idx : Finset Label}
    {Mx : Label → Finset Triple} (h : DisjointUnionOn M M' Idx Mx) {x : Label} (hx : x ∈ Idx) :
    Mx x ⊆ M := by
  rw [h.2.2]
  exact (Finset.subset_biUnion_of_mem Mx hx).trans Finset.subset_union_right

/-- An ancestor of a member of `anc(X)` is also in `anc(X)`.
Thus, in rule 18, the argument `⋃_{z ∈ anc(x)} Mx z` of `restr(x)` is a subset of `M`. -/
theorem Schema.mem_ancSet_of_mem_anc {E : Type} [ShapeSyntax E] {S : Schema E}
    {xs : Finset Label} {x y : Label} (hx : x ∈ S.ancSet xs) (hy : y ∈ S.anc x) :
    y ∈ S.ancSet xs := by
  obtain ⟨x0, hx0, hx0x⟩ := Schema.mem_ancSet.mp hx
  obtain ⟨_, hpath⟩ := Schema.mem_anc.mp hx0x
  obtain ⟨hyX, hpath'⟩ := Schema.mem_anc.mp hy
  exact Schema.mem_ancSet.mpr ⟨x0, hx0, Schema.mem_anc.mpr ⟨hyX, hpath.trans hpath'⟩⟩

theorem DisjointUnionOn.biUnion_anc_subset {E : Type} [ShapeSyntax E] {S : Schema E}
    {M M' : Finset Triple} {xs : Finset Label} {Mx : Label → Finset Triple}
    (h : DisjointUnionOn M M' (S.ancSet xs) Mx) {x : Label} (hx : x ∈ S.ancSet xs) :
    (S.anc x).biUnion Mx ⊆ M :=
  Finset.biUnion_subset.mpr fun _ hy => h.subset_part (Schema.mem_ancSet_of_mem_anc hx hy)

/-! ### Table 1 and rule 17 -/

/-- Table 1 uses `τ` only at the objects of the triples of `M`. -/
theorem SatisfiesE_nodeAgree {τ1 τ2 : Typing} :
    ∀ (e : TripleExpr) (M : Finset Triple), NodeAgree τ1 τ2 M →
      (SatisfiesE τ1 M e ↔ SatisfiesE τ2 M e) := by
  intro e
  induction e with
  | empty => intro _ _; exact Iff.rfl
  | tc p z =>
      intro M hM
      simp only [SatisfiesE]
      refine exists₂_congr fun n o => ?_
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, (hM _ (Finset.mem_singleton_self _) z).mp h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, (hM _ (Finset.mem_singleton_self _) z).mpr h⟩
  | choice e1 e2 ih1 ih2 =>
      intro M hM
      exact or_congr (ih1 M hM) (ih2 M hM)
  | seq e1 e2 ih1 ih2 =>
      intro M hM
      simp only [SatisfiesE]
      refine exists₂_congr fun M1 M2 => ?_
      constructor
      · rintro ⟨hdu, h1, h2⟩
        exact ⟨hdu, (ih1 M1 (hM.mono (DisjointUnion.subset_left hdu))).mp h1,
          (ih2 M2 (hM.mono (DisjointUnion.subset_right hdu))).mp h2⟩
      · rintro ⟨hdu, h1, h2⟩
        exact ⟨hdu, (ih1 M1 (hM.mono (DisjointUnion.subset_left hdu))).mpr h1,
          (ih2 M2 (hM.mono (DisjointUnion.subset_right hdu))).mpr h2⟩
  | star e ih =>
      intro M hM
      simp only [SatisfiesE]
      refine exists_congr fun Ns => ?_
      constructor
      · rintro ⟨hdu, hall⟩
        exact ⟨hdu, fun Ni hNi => (ih Ni (hM.mono (DisjointUnionList.subset_of_mem hdu hNi))).mp (hall Ni hNi)⟩
      · rintro ⟨hdu, hall⟩
        exact ⟨hdu, fun Ni hNi => (ih Ni (hM.mono (DisjointUnionList.subset_of_mem hdu hNi))).mpr (hall Ni hNi)⟩

theorem Me_subset (τ : Typing) (M : Finset Triple) (e : TripleExpr) : Me τ M e ⊆ M := by
  intro t ht
  exact (mem_Me.mp ht).1

theorem Me_nodeAgree {τ1 τ2 : Typing} {M : Finset Triple} (hM : NodeAgree τ1 τ2 M)
    (e : TripleExpr) : Me τ1 M e = Me τ2 M e := by
  ext t
  rw [mem_Me, mem_Me]
  constructor
  · rintro ⟨ht, z, hz, hty⟩
    exact ⟨ht, z, hz, (hM t ht z).mp hty⟩
  · rintro ⟨ht, z, hz, hty⟩
    exact ⟨ht, z, hz, (hM t ht z).mpr hty⟩

theorem Mnotin_nodeAgree {τ1 τ2 : Typing} {M : Finset Triple} (hM : NodeAgree τ1 τ2 M)
    (e : TripleExpr) : Mnotin τ1 M e = Mnotin τ2 M e := by
  unfold Mnotin
  rw [Me_nodeAgree hM e]

/-- Rule 17 uses `τ` only at the objects of the triples of `M`. -/
theorem SatisfiesShape_nodeAgree {τ1 τ2 : Typing} {M : Finset Triple} (hM : NodeAgree τ1 τ2 M)
    (h : Shape) : SatisfiesShape τ1 M h ↔ SatisfiesShape τ2 M h := by
  unfold SatisfiesShape
  rw [Me_nodeAgree hM, Mnotin_nodeAgree hM,
    SatisfiesE_nodeAgree h.triples _ (hM.mono (Me_subset τ2 M h.triples))]

/-! ### The class -/

/-- A development whose satisfaction relation is node-local.
`n, τ ⊨_S s` depends on `τ` only at the objects of the triples of `neigh_G(n)`.
The recursive validation algorithm needs this fact,
in addition to those of `InheritanceSemantics`. -/
class LocalSemantics (E : Type) [ShapeSyntax E] [InheritanceSemantics E] : Prop where
  satisfies_nodeLocal {S : Schema E} {G : Graph} {τ1 τ2 : Typing} {n : RDFNode} {s : E} :
    NodeAgree τ1 τ2 (neigh G n) → (Satisfies S G τ1 n s ↔ Satisfies S G τ2 n s)

export LocalSemantics (satisfies_nodeLocal)

end ShexLean.InheritanceCore
