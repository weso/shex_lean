import ShexLean.Shex2025Inheritance.Complexity.Hardness
import ShexLean.InheritanceCore.Decidable
import ShexLean.InheritanceCore.SchemaDecidable
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
Upper bound: validation is in NP for the fragment with no `not` and no restriction `restr(x)`.

A certificate for an input `(G, S, τ)` is a typing `T ⊇ τ`, and one witness for each pair of `T`.
A witness gives the choices of the existentials of Tables 1–3:

* the part `M1` of a `;` (rule 4),
* the parts of a `*` (rule 5),
* the side of an `|` or an `or`,
* the parts `Mx x` of rule 18,
* the descendant of an abstract label (Definition 4).

`check` is a computable function.
It verifies the certificate without a search.
The constraints `c` of the schema are the only part that it does not
compute: `check` takes a function `evalC` that evaluates them (an
oracle for the node constraints, for example the datatype tests).

The results:

* `check_sound`: if `check` accepts a certificate, then `Validates G S τ`.
* `exists_cert`: if `Validates G S τ`, then `check` accepts a certificate
  whose size is at most `8 · (N + 1)^7`, where `N` is the size of the input.
* `validation_in_NP`: the two facts together.

**The fragment.**
The schema is well formed, it has no `not`
(`Schema.NotFree`), and no `restr(x)` (`Schema.NoRestr`).
Each `extends` target is an extendable label (`Schema.TargetsInX`).
Without `not`, the schema has the stratification `σ ≡ 1`.
Thus, `τ_max` is the union of all the correct typings.
Thus, a correct typing `T ⊇ τ` is a certificate for `τ ⊆ τ_max`.

**Why `restr(x)` is excluded.**
Rule 18 evaluates `restr(x)` on a union of parts, with a new existential.
This existential is inside the existential of the
rule-18 partition, and the nesting depth is up to `|X|`.
A witness for each evaluation can then have a size that is exponential in `|X|`.
This file does not decide if a smaller certificate exists.
(With `not` in `restr(x)`, rule 18 is `∃ partition. ¬ ∃ match`, a `Σ₂` pattern.)
-/

namespace ShexLean.Inheritance.Complexity

open ShexLean.InheritanceCore hiding Schema

/-! ### Witnesses for Table 1 -/

/-- A witness for `M,τ ⊨ e` (Table 1).
A `*` is a chain of parts: `starCons N w rest` takes
the part `N` with the witness `w`, and `rest` is the
witness for the star on the triples that remain. -/
inductive EW where
  | leaf : EW
  | left : EW → EW
  | right : EW → EW
  | seq : Finset Triple → EW → EW → EW
  | starNil : EW
  | starCons : Finset Triple → EW → EW → EW

instance : Inhabited EW := ⟨.leaf⟩

/-- The size of a witness: its constructors and the triples of its parts. -/
def EW.size : EW → ℕ
  | .leaf => 1
  | .left w => 1 + w.size
  | .right w => 1 + w.size
  | .seq M1 w1 w2 => 1 + M1.card + w1.size + w2.size
  | .starNil => 1
  | .starCons N w rest => 1 + N.card + w.size + rest.size

/-- The check of a Table 1 witness.
Each case does only `Finset` operations. -/
def checkE (τ : Typing) : EW → TripleExpr → Finset Triple → Bool
  | .leaf, .empty, M => decide (M = ∅)
  | .leaf, .tc p z, M => decide (∃ t ∈ M, M = {t} ∧ t.pred = p ∧ (t.obj, z) ∈ τ)
  | .left w, .choice e1 _, M => checkE τ w e1 M
  | .right w, .choice _ e2, M => checkE τ w e2 M
  | .seq M1 w1 w2, .seq e1 e2, M =>
      decide (M1 ⊆ M) && checkE τ w1 e1 M1 && checkE τ w2 e2 (M \ M1)
  | .starNil, .star _, M => decide (M = ∅)
  | .starCons N w rest, .star e, M =>
      decide (N ⊆ M) && decide N.Nonempty && checkE τ w e N && checkE τ rest (.star e) (M \ N)
  | _, _, _ => false

theorem satisfiesE_tc_iff {τ : Typing} {M : Finset Triple} {p : IRI} {z : Label} :
    SatisfiesE τ M (.tc p z) ↔ ∃ t ∈ M, M = {t} ∧ t.pred = p ∧ (t.obj, z) ∈ τ := by
  simp only [SatisfiesE]
  constructor
  · rintro ⟨n, o, rfl, h⟩
    exact ⟨⟨n, p, o⟩, Finset.mem_singleton_self _, rfl, rfl, h⟩
  · rintro ⟨⟨n, p', o⟩, -, rfl, rfl, h⟩
    exact ⟨n, o, rfl, h⟩

/-- **Soundness for Table 1.** -/
theorem checkE_sound {τ : Typing} :
    ∀ (w : EW) (e : TripleExpr) (M : Finset Triple), checkE τ w e M = true → SatisfiesE τ M e := by
  intro w
  induction w with
  | leaf =>
      intro e M h
      cases e with
      | empty => simpa [checkE, SatisfiesE] using h
      | tc p z => exact satisfiesE_tc_iff.mpr (by simpa [checkE] using h)
      | _ => simp [checkE] at h
  | left w ih =>
      intro e M h
      cases e with
      | choice e1 e2 => exact Or.inl (ih e1 M (by simpa [checkE] using h))
      | _ => simp [checkE] at h
  | right w ih =>
      intro e M h
      cases e with
      | choice e1 e2 => exact Or.inr (ih e2 M (by simpa [checkE] using h))
      | _ => simp [checkE] at h
  | seq M1 w1 w2 ih1 ih2 =>
      intro e M h
      cases e with
      | seq e1 e2 =>
          simp only [checkE, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hsub, h1⟩, h2⟩ := h
          refine ⟨M1, M \ M1, ⟨Finset.disjoint_sdiff, ?_⟩, ih1 e1 M1 h1, ih2 e2 _ h2⟩
          exact (Finset.union_sdiff_of_subset hsub).symm
      | _ => simp [checkE] at h
  | starNil =>
      intro e M h
      cases e with
      | star e =>
          simp only [checkE, decide_eq_true_eq] at h
          exact ⟨[], ⟨List.Pairwise.nil, by simp [h]⟩, by simp⟩
      | _ => simp [checkE] at h
  | starCons N w rest ihw ihr =>
      intro e M h
      cases e with
      | star e =>
          simp only [checkE, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨hsub, -⟩, hw⟩, hrest⟩ := h
          obtain ⟨Ns, ⟨hpw, hunion⟩, hall⟩ := ihr (.star e) (M \ N) hrest
          refine ⟨N :: Ns, ⟨?_, ?_⟩, ?_⟩
          · refine List.Pairwise.cons (fun N' hN' => ?_) hpw
            have : N' ⊆ M \ N := DisjointUnionList.subset_of_mem ⟨hpw, hunion⟩ hN'
            exact Finset.disjoint_of_subset_right this Finset.disjoint_sdiff
          · simp only [List.foldr_cons]
            rw [← hunion]
            exact (Finset.union_sdiff_of_subset hsub).symm
          · intro Ni hNi
            rcases List.mem_cons.mp hNi with rfl | hNi
            · exact ihw e Ni hw
            · exact hall Ni hNi
      | _ => simp [checkE] at h

/-! ### Completeness for Table 1, with a size bound -/

/-- The cardinality of a disjoint union of a list of sets is the sum of the cardinalities. -/
theorem card_foldr_union {Ns : List (Finset Triple)} (hpw : Ns.Pairwise Disjoint) :
    (Ns.foldr (· ∪ ·) ∅).card = (Ns.map Finset.card).sum := by
  induction Ns with
  | nil => simp
  | cons N Ns ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint, ih (List.pairwise_cons.mp hpw).2]
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      obtain ⟨N', hN', haN'⟩ := mem_foldr_union hb
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hpw).1 N' hN') ha haN'

/-- `∑ (aᵢ + 1)² ≤ (∑ aᵢ + 1)²` if each `aᵢ ≥ 1`. -/
theorem sum_sq_le (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
    (l.map (fun a => (a + 1) ^ 2)).sum ≤ (l.sum + 1) ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hl a List.mem_cons_self
      have ih' := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      cases l with
      | nil => simp
      | cons b l' =>
          have hb : 1 ≤ (b :: l').sum := by
            simp only [List.sum_cons]
            have := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
            omega
          nlinarith

/-- The parts of a star witness can be nonempty. -/
theorem disjointUnionList_filter_nonempty {M : Finset Triple} {Ns : List (Finset Triple)}
    (h : DisjointUnionList M Ns) : DisjointUnionList M (Ns.filter (fun N => N.Nonempty)) := by
  obtain ⟨hpw, hunion⟩ := h
  refine ⟨hpw.filter _, ?_⟩
  rw [hunion]
  clear hunion hpw
  induction Ns with
  | nil => rfl
  | cons N Ns ih =>
      by_cases hN : N.Nonempty
      · simp [hN, ih]
      · rw [Finset.not_nonempty_iff_eq_empty] at hN
        subst hN
        simp [ih]

/-- A chain witness for the star, from a list of nonempty parts. -/
theorem exists_starChain {τ : Typing} {e : TripleExpr}
    (ihe : ∀ N, SatisfiesE τ N e → ∃ w, checkE τ w e N = true ∧ w.size ≤ e.size * (N.card + 1) ^ 2) :
    ∀ Ns : List (Finset Triple), Ns.Pairwise Disjoint → (∀ N ∈ Ns, N.Nonempty) →
      (∀ N ∈ Ns, SatisfiesE τ N e) →
      ∃ w, checkE τ w (.star e) (Ns.foldr (· ∪ ·) ∅) = true ∧
        w.size ≤ 1 + 2 * (Ns.foldr (· ∪ ·) ∅).card +
          e.size * (Ns.map (fun N => (N.card + 1) ^ 2)).sum := by
  intro Ns
  induction Ns with
  | nil =>
      intro _ _ _
      exact ⟨.starNil, by simp [checkE], by simp [EW.size]⟩
  | cons N Ns ih =>
      intro hpw hne hall
      have hpw' := (List.pairwise_cons.mp hpw).2
      obtain ⟨wr, hwr, hwrs⟩ := ih hpw' (fun N' h => hne N' (List.mem_cons_of_mem _ h))
        (fun N' h => hall N' (List.mem_cons_of_mem _ h))
      obtain ⟨w, hw, hws⟩ := ihe N (hall N List.mem_cons_self)
      have hdisj : Disjoint N (Ns.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb hab
        subst hab
        obtain ⟨N', hN', haN'⟩ := mem_foldr_union hb
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hpw).1 N' hN') ha haN'
      have hNne := hne N List.mem_cons_self
      refine ⟨.starCons N w wr, ?_, ?_⟩
      · simp only [checkE, List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨?_, ?_⟩, hw⟩, ?_⟩
        all_goals first
          | exact decide_eq_true Finset.subset_union_left
          | exact Finset.subset_union_left
          | exact decide_eq_true hNne
          | exact hNne
          | skip
        rw [Finset.union_sdiff_cancel_left hdisj]
        exact hwr
      · simp only [EW.size, List.foldr_cons, List.map_cons, List.sum_cons]
        rw [Finset.card_union_of_disjoint hdisj]
        have h1 := Finset.card_pos.mpr hNne
        nlinarith

/-- **Completeness for Table 1.**
A witness exists, with a size at most `|e| · (|M| + 1)²`. -/
theorem exists_checkE {τ : Typing} :
    ∀ (e : TripleExpr) (M : Finset Triple), SatisfiesE τ M e →
      ∃ w, checkE τ w e M = true ∧ w.size ≤ e.size * (M.card + 1) ^ 2 := by
  intro e
  induction e with
  | empty =>
      intro M h
      refine ⟨.leaf, by simpa [checkE, SatisfiesE] using h, ?_⟩
      simp only [EW.size, TripleExpr.size, one_mul]
      exact Nat.one_le_pow _ _ (by omega)
  | tc p z =>
      intro M h
      refine ⟨.leaf, by simpa [checkE] using satisfiesE_tc_iff.mp h, ?_⟩
      simp only [EW.size, TripleExpr.size, one_mul]
      exact Nat.one_le_pow _ _ (by omega)
  | choice e1 e2 ih1 ih2 =>
      intro M h
      rcases h with h | h
      · obtain ⟨w, hw, hs⟩ := ih1 M h
        refine ⟨.left w, by simpa [checkE] using hw, ?_⟩
        simp only [EW.size, TripleExpr.size]
        have hg : 1 ≤ (M.card + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        generalize (M.card + 1) ^ 2 = g at hg hs ⊢
        nlinarith
      · obtain ⟨w, hw, hs⟩ := ih2 M h
        refine ⟨.right w, by simpa [checkE] using hw, ?_⟩
        simp only [EW.size, TripleExpr.size]
        have hg : 1 ≤ (M.card + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        generalize (M.card + 1) ^ 2 = g at hg hs ⊢
        nlinarith
  | seq e1 e2 ih1 ih2 =>
      intro M h
      obtain ⟨M1, M2, ⟨hdisj, hunion⟩, h1, h2⟩ := h
      obtain ⟨w1, hw1, hs1⟩ := ih1 M1 h1
      obtain ⟨w2, hw2, hs2⟩ := ih2 M2 h2
      have hM2 : M \ M1 = M2 := by rw [hunion, Finset.union_sdiff_cancel_left hdisj]
      refine ⟨.seq M1 w1 w2, ?_, ?_⟩
      · simp only [checkE, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hunion ▸ Finset.subset_union_left, hw1⟩, hM2 ▸ hw2⟩
      · have hc : M.card = M1.card + M2.card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        simp only [EW.size, TripleExpr.size]
        have hb1 : (M1.card + 1) ^ 2 ≤ (M.card + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hb2 : (M2.card + 1) ^ 2 ≤ (M.card + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have : e1.size * (M1.card + 1) ^ 2 ≤ e1.size * (M.card + 1) ^ 2 :=
          Nat.mul_le_mul_left _ hb1
        have : e2.size * (M2.card + 1) ^ 2 ≤ e2.size * (M.card + 1) ^ 2 :=
          Nat.mul_le_mul_left _ hb2
        nlinarith
  | star e ih =>
      intro M h
      obtain ⟨Ns, hdu, hall⟩ := h
      have hdu' := disjointUnionList_filter_nonempty hdu
      obtain ⟨hpw, hunion⟩ := hdu'
      obtain ⟨w, hw, hs⟩ := exists_starChain ih _ hpw
        (by intro N hN; simpa using (List.mem_filter.mp hN).2)
        (fun N hN => hall N (List.mem_filter.mp hN).1)
      rw [← hunion] at hw hs
      refine ⟨w, hw, ?_⟩
      have hcard := card_foldr_union hpw
      rw [← hunion] at hcard
      have hsq := sum_sq_le ((Ns.filter (fun N => N.Nonempty)).map Finset.card) (by
        intro a ha
        obtain ⟨N, hN, rfl⟩ := List.mem_map.mp ha
        exact Finset.card_pos.mpr (by simpa using (List.mem_filter.mp hN).2))
      rw [List.map_map, ← hcard] at hsq
      have hsq' : ((Ns.filter (fun N => N.Nonempty)).map (fun N => (N.card + 1) ^ 2)).sum ≤
          (M.card + 1) ^ 2 := by
        have : ((fun a => (a + 1) ^ 2) ∘ Finset.card) =
            (fun N : Finset Triple => (N.card + 1) ^ 2) := rfl
        rw [this] at hsq
        exact hsq
      simp only [TripleExpr.size]
      have : e.size * ((Ns.filter (fun N => N.Nonempty)).map (fun N => (N.card + 1) ^ 2)).sum ≤
          e.size * (M.card + 1) ^ 2 := Nat.mul_le_mul_left _ hsq'
      nlinarith

/-! ### Rule 17 -/

/-- The check of rule 17, with the computable `Me` and
`Mnotin` of `ShexLean/InheritanceCore/Decidable.lean`. -/
def checkShape (τ : Typing) (M : Finset Triple) (h : Shape) (w : EW) : Bool :=
  checkE τ w h.triples (MeReach τ M h.triples) &&
    decide (props (MnotinReach τ M h.triples) ⊆ h.extra.getD ∅) &&
    (!h.closed || decide (props M ⊆ h.triples.props ∪ h.extra.getD ∅))

theorem checkShape_sound {τ : Typing} {M : Finset Triple} {h : Shape} {w : EW}
    (hc : checkShape τ M h w = true) : SatisfiesShape τ M h := by
  unfold checkShape at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hE, hP⟩, hC⟩ := hc
  unfold SatisfiesShape
  rw [← MeReach_eq_Me, ← MnotinReach_eq_Mnotin]
  refine ⟨checkE_sound w _ _ hE, hP, fun hcl => ?_⟩
  rcases hC with h' | h'
  · rw [hcl] at h'; exact absurd h' (by decide)
  · exact h'

theorem exists_checkShape {τ : Typing} {M : Finset Triple} {h : Shape}
    (hs : SatisfiesShape τ M h) :
    ∃ w, checkShape τ M h w = true ∧ w.size ≤ h.triples.size * (M.card + 1) ^ 2 := by
  unfold SatisfiesShape at hs
  rw [← MeReach_eq_Me, ← MnotinReach_eq_Mnotin] at hs
  obtain ⟨hE, hP, hC⟩ := hs
  obtain ⟨w, hw, hsz⟩ := exists_checkE _ _ hE
  refine ⟨w, ?_, ?_⟩
  · unfold checkShape
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨hw, hP⟩, ?_⟩
    cases hcl : h.closed
    · exact Or.inl rfl
    · exact Or.inr (hC hcl)
  · have hcard : (MeReach τ M h.triples).card ≤ M.card := Finset.card_filter_le _ _
    have : ((MeReach τ M h.triples).card + 1) ^ 2 ≤ (M.card + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact hsz.trans (Nat.mul_le_mul_left _ this)

/-! ### Lookup in a finite list of pairs -/

/-- The value of the first pair with the key `a`, or the default `d`. -/
def lk {α β : Type} [DecidableEq α] (d : β) : List (α × β) → α → β
  | [], _ => d
  | (a, b) :: l, x => if x = a then b else lk d l x

theorem lk_map {α β : Type} [DecidableEq α] (d : β) (f : α → β) :
    ∀ (L : List α) {x : α}, x ∈ L → lk d (L.map fun y => (y, f y)) x = f x
  | [], _, hx => by simp at hx
  | a :: L, x, hx => by
      simp only [List.map_cons, lk]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp only [hxa, ↓reduceIte]
        exact lk_map d f L ((List.mem_cons.mp hx).resolve_left hxa)

/-! ### The satisfaction relation of Table 2 in the fragment -/

theorem satisfies_or (S : Schema) (G : Graph) (τ : Typing) (n : RDFNode) (a b : ShapeExpr) :
    Inheritance.Satisfies S G τ n (.or a b) ↔
      Inheritance.Satisfies S G τ n a ∨ Inheritance.Satisfies S G τ n b := by
  unfold Inheritance.Satisfies SatisfiesFuel
  simp only [SatisfiesAt]

theorem satisfies_and (S : Schema) (G : Graph) (τ : Typing) (n : RDFNode) (a b : ShapeExpr) :
    Inheritance.Satisfies S G τ n (.and a b) ↔
      Inheritance.Satisfies S G τ n a ∧ Inheritance.Satisfies S G τ n b := by
  unfold Inheritance.Satisfies SatisfiesFuel
  simp only [SatisfiesAt]

/-- Rule 18, if no extendable label has a restriction. -/
theorem satisfies_extends {S : Schema} (hNR : S.NoRestr) (G : Graph) (τ : Typing) (n : RDFNode)
    (xs : Finset Label) (h : Shape) :
    Inheritance.Satisfies S G τ n (.extends xs h) ↔
      ∃ M' Mx, DisjointUnionOn (neigh G n) M' (S.ancSet xs) Mx ∧ SatisfiesShape τ M' h ∧
        ∀ x ∈ S.ancSet xs, SatisfiesE τ (Mx x) (S.shapeDef x).extTe := by
  unfold Inheritance.Satisfies SatisfiesFuel
  simp only [SatisfiesAt]
  obtain ⟨er, her⟩ := SatisfiesMFuel_eq S.fuelBound S τ
  rw [her]
  simp only [SatisfiesMAt]
  refine exists₂_congr fun M' Mx => ?_
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, fun x hx u hu => ?_⟩
    rw [hNR x (Schema.ancSet_subset_X hx)] at hu
    cases hu

/-! ### Witnesses for Table 2 -/

/-- A witness for `n,τ ⊨ s` (Table 2), in the fragment.
`ext Mx w ws` is a witness for rule 18: the parts `Mx x`,
the witness `w` for the shape on the part `M'` that
remains, and one witness `ws x` for each `ext-te(x)`. -/
inductive NW where
  | constr : NW
  | shape : EW → NW
  | ext : List (Label × Finset Triple) → EW → List (Label × EW) → NW
  | left : NW → NW
  | right : NW → NW
  | both : NW → NW → NW

instance : Inhabited NW := ⟨.constr⟩

def NW.size : NW → ℕ
  | .constr => 1
  | .shape w => 1 + w.size
  | .ext Mx w ws => 1 + (Mx.map (fun p => 1 + p.2.card)).sum + w.size +
      (ws.map (fun p => 1 + p.2.size)).sum
  | .left w => 1 + w.size
  | .right w => 1 + w.size
  | .both w1 w2 => 1 + w1.size + w2.size

/-- The part `M'` of rule 18 that remains when the parts `Mx x` are removed. -/
def restPart (S : Schema) (M : Finset Triple) (xs : Finset Label)
    (Mx : List (Label × Finset Triple)) : Finset Triple :=
  M \ (ancSetReach S xs).biUnion (lk ∅ Mx)

/-- The check of a Table 2 witness.
`evalC` evaluates the node constraints. -/
def checkN (evalC : NodeConstraint → RDFNode → Bool) (S : Schema) (τ : Typing) (G : Graph)
    (n : RDFNode) : NW → ShapeExpr → Bool
  | .constr, .constraint c => evalC c n
  | .shape w, .ofShape h => checkShape τ (neigh G n) h w
  | .ext Mx w ws, .extends xs h =>
      decide (DisjointUnionOn (neigh G n) (restPart S (neigh G n) xs Mx) (ancSetReach S xs)
          (lk ∅ Mx)) &&
        checkShape τ (restPart S (neigh G n) xs Mx) h w &&
        decide (∀ x ∈ ancSetReach S xs,
          checkE τ (lk .leaf ws x) (S.shapeDef x).extTe (lk ∅ Mx x) = true)
  | .left w, .or a _ => checkN evalC S τ G n w a
  | .right w, .or _ b => checkN evalC S τ G n w b
  | .both w1 w2, .and a b => checkN evalC S τ G n w1 a && checkN evalC S τ G n w2 b
  | _, _ => false

/-- Each `extends` target is an extendable label. -/
def _root_.ShexLean.InheritanceCore.Schema.TargetsInX (S : Schema) : Prop :=
  ∀ z ∈ S.Y ∪ S.X, (S.shapeDef z).extendsTargets ⊆ S.X

theorem Schema.TargetsInX.xClosed {S : Schema} (h : S.TargetsInX) : S.XClosed :=
  fun x hx => h x (Finset.mem_union_right _ hx)

/-- The constraint oracle gives the correct answer. -/
def ConstraintOracle (evalC : NodeConstraint → RDFNode → Bool) : Prop :=
  ∀ c n, evalC c n = true ↔ c n

/-- **Soundness for Table 2.** -/
theorem checkN_sound {evalC : NodeConstraint → RDFNode → Bool} (hC : ConstraintOracle evalC)
    {S : Schema} (hXC : S.XClosed) (hNR : S.NoRestr) {τ : Typing} {G : Graph} {n : RDFNode} :
    ∀ (w : NW) (s : ShapeExpr), s.NotFree → s.extendsTargets ⊆ S.X →
      checkN evalC S τ G n w s = true → Inheritance.Satisfies S G τ n s := by
  intro w
  induction w with
  | constr =>
      intro s _ _ h
      cases s with
      | constraint c => exact (satisfies_constraint S G τ n c).mpr ((hC c n).mp h)
      | _ => simp [checkN] at h
  | shape w =>
      intro s _ _ h
      cases s with
      | ofShape hs => exact (satisfies_ofShape S G τ n hs).mpr (checkShape_sound h)
      | _ => simp [checkN] at h
  | ext Mx w ws =>
      intro s _ hxs h
      cases s with
      | «extends» xs hs =>
          have hxs' : xs ⊆ S.X := hxs
          rw [satisfies_extends hNR]
          simp only [checkN, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hdu, hsh⟩, hall⟩ := h
          rw [ancSetReach_eq_ancSet hXC hxs'] at hdu hall
          exact ⟨_, _, hdu, checkShape_sound hsh, fun x hx => checkE_sound _ _ _ (hall x hx)⟩
      | _ => simp [checkN] at h
  | left w ih =>
      intro s hnf hxs h
      cases s with
      | or a b =>
          exact (satisfies_or S G τ n a b).mpr (Or.inl (ih a hnf.1
            (fun x hx => hxs (Finset.mem_union_left _ hx)) (by simpa [checkN] using h)))
      | _ => simp [checkN] at h
  | right w ih =>
      intro s hnf hxs h
      cases s with
      | or a b =>
          exact (satisfies_or S G τ n a b).mpr (Or.inr (ih b hnf.2
            (fun x hx => hxs (Finset.mem_union_right _ hx)) (by simpa [checkN] using h)))
      | _ => simp [checkN] at h
  | both w1 w2 ih1 ih2 =>
      intro s hnf hxs h
      cases s with
      | and a b =>
          simp only [checkN, Bool.and_eq_true] at h
          exact (satisfies_and S G τ n a b).mpr
            ⟨ih1 a hnf.1 (fun x hx => hxs (Finset.mem_union_left _ hx)) h.1,
              ih2 b hnf.2 (fun x hx => hxs (Finset.mem_union_right _ hx)) h.2⟩
      | _ => simp [checkN] at h

/-! ### Completeness for Table 2, with a size bound -/

theorem ShapeExpr.extTe_size_le (s : ShapeExpr) : s.extTe.size ≤ s.size := by
  unfold ShapeExpr.extTe
  split
  · simp only [ShapeExpr.size, Shape.size]; omega
  · simp only [ShapeExpr.size, Shape.size]; omega
  · simp only [TripleExpr.size]
    cases s <;> simp only [ShapeExpr.size] <;> omega

theorem shapeDef_size_le {S : Schema} {x : Label} (hx : x ∈ S.Y ∪ S.X) :
    (S.shapeDef x).size ≤ S.size := by
  unfold Schema.size
  have := Finset.single_le_sum (f := fun z => (S.shapeDef z).size) (fun _ _ => Nat.zero_le _) hx
  omega

theorem card_YX_le_size (S : Schema) : (S.Y ∪ S.X).card ≤ S.size := by
  unfold Schema.size; omega

theorem ShapeExpr.size_pos (s : ShapeExpr) : 1 ≤ s.size := by
  cases s <;> simp only [ShapeExpr.size] <;> omega

/-- The factor of the size bound of a Table 2 witness at the node `n`. -/
def nodeFactor (S : Schema) (G : Graph) (n : RDFNode) : ℕ :=
  2 * (S.size + 1) ^ 2 * ((neigh G n).card + 1) ^ 2

theorem one_le_nodeFactor (S : Schema) (G : Graph) (n : RDFNode) : 1 ≤ nodeFactor S G n := by
  unfold nodeFactor
  have h1 : 1 ≤ (S.size + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ ((neigh G n).card + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- **Completeness for Table 2.**
A witness exists, with a size at most `|s| · nodeFactor`. -/
theorem exists_checkN {evalC : NodeConstraint → RDFNode → Bool} (hC : ConstraintOracle evalC)
    {S : Schema} (hXC : S.XClosed) (hNR : S.NoRestr) {τ : Typing} {G : Graph} {n : RDFNode} :
    ∀ (s : ShapeExpr), s.NotFree → s.extendsTargets ⊆ S.X → Inheritance.Satisfies S G τ n s →
      ∃ w, checkN evalC S τ G n w s = true ∧ w.size ≤ s.size * nodeFactor S G n := by
  have hK := one_le_nodeFactor S G n
  intro s
  induction s with
  | constraint c =>
      intro _ _ h
      refine ⟨.constr, (hC c n).mpr ((satisfies_constraint S G τ n c).mp h), ?_⟩
      simp only [NW.size, ShapeExpr.size, one_mul]
      exact hK
  | ofShape hs =>
      intro _ _ h
      obtain ⟨w, hw, hsz⟩ := exists_checkShape ((satisfies_ofShape S G τ n hs).mp h)
      refine ⟨.shape w, hw, ?_⟩
      simp only [NW.size, ShapeExpr.size, Shape.size]
      have : ((neigh G n).card + 1) ^ 2 ≤ nodeFactor S G n := by
        unfold nodeFactor
        have h1 : 1 ≤ (S.size + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have : hs.triples.size * ((neigh G n).card + 1) ^ 2 ≤ hs.triples.size * nodeFactor S G n :=
        Nat.mul_le_mul_left _ this
      nlinarith
  | «extends» xs hs =>
      intro _ hxs h
      have hxs' : xs ⊆ S.X := hxs
      obtain ⟨M', Mx, hdu, hsh, hall⟩ := (satisfies_extends hNR G τ n xs hs).mp h
      set A := S.ancSet xs with hA
      have hAR : ancSetReach S xs = A := ancSetReach_eq_ancSet hXC hxs'
      choose! wf hwf hwfs using fun x (hx : x ∈ A) => exists_checkE _ _ (hall x hx)
      obtain ⟨w, hw, hwsz⟩ := exists_checkShape hsh
      let MxL := A.toList.map (fun x => (x, Mx x))
      let wsL := A.toList.map (fun x => (x, wf x))
      have hlkM : ∀ x ∈ A, lk ∅ MxL x = Mx x := fun x hx => lk_map _ _ _ (Finset.mem_toList.mpr hx)
      have hlkW : ∀ x ∈ A, lk .leaf wsL x = wf x := fun x hx => lk_map _ _ _ (Finset.mem_toList.mpr hx)
      have hbU : A.biUnion (lk ∅ MxL) = A.biUnion Mx := Finset.biUnion_congr rfl hlkM
      have hM' : restPart S (neigh G n) xs MxL = M' := by
        unfold restPart
        rw [hAR, hbU, hdu.2.2, Finset.union_sdiff_cancel_right hdu.1]
      have hdu' : DisjointUnionOn (neigh G n) M' A (lk ∅ MxL) := by
        refine ⟨by rw [hbU]; exact hdu.1, ?_, by rw [hbU]; exact hdu.2.2⟩
        intro a ha b hb hab
        rw [Function.onFun, hlkM a ha, hlkM b hb]
        exact hdu.2.1 ha hb hab
      refine ⟨.ext MxL w wsL, ?_, ?_⟩
      · simp only [checkN, Bool.and_eq_true, decide_eq_true_eq]
        rw [hM', hAR]
        refine ⟨⟨hdu', hw⟩, fun x hx => ?_⟩
        rw [hlkW x hx, hlkM x hx]
        exact hwf x hx
      · -- the size bound
        unfold nodeFactor
        set m := (neigh G n).card
        set σ := S.size
        set g := (m + 1) ^ 2 with hg
        have hg1 : m + 1 ≤ g := by rw [hg]; nlinarith
        have hAσ : A.card ≤ σ :=
          (Finset.card_le_card (Schema.ancSet_subset_X.trans Finset.subset_union_right)).trans
            (card_YX_le_size S)
        have hlen : A.toList.length = A.card := Finset.length_toList A
        have hMx : (MxL.map (fun p => 1 + p.2.card)).sum ≤ A.card * (1 + m) := by
          have hmap : MxL.map (fun p => 1 + p.2.card) =
              A.toList.map (fun x => 1 + (Mx x).card) := by
            simp [MxL, List.map_map, Function.comp_def]
          rw [hmap]
          have h := List.sum_le_card_nsmul (A.toList.map (fun x => 1 + (Mx x).card)) (1 + m) (by
            intro a ha
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            have := Finset.card_le_card (hdu.subset_part (Finset.mem_toList.mp hx))
            omega)
          rwa [List.length_map, hlen, smul_eq_mul] at h
        have hws : (wsL.map (fun p => 1 + p.2.size)).sum ≤ A.card * (1 + σ * g) := by
          have hmap : wsL.map (fun p => 1 + p.2.size) =
              A.toList.map (fun x => 1 + (wf x).size) := by
            simp [wsL, List.map_map, Function.comp_def]
          rw [hmap]
          have h := List.sum_le_card_nsmul (A.toList.map (fun x => 1 + (wf x).size)) (1 + σ * g) (by
            intro a ha
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            have hxA := Finset.mem_toList.mp hx
            have h1 := hwfs x hxA
            have hxX : x ∈ S.Y ∪ S.X :=
              Finset.mem_union_right _ (Schema.ancSet_subset_X hxA)
            have h2 : (S.shapeDef x).extTe.size ≤ σ :=
              (ShapeExpr.extTe_size_le _).trans (shapeDef_size_le hxX)
            have h3 : (Mx x).card ≤ m := Finset.card_le_card (hdu.subset_part hxA)
            have h4 : ((Mx x).card + 1) ^ 2 ≤ g := Nat.pow_le_pow_left (by omega) 2
            have h5 : (S.shapeDef x).extTe.size * ((Mx x).card + 1) ^ 2 ≤ σ * g :=
              Nat.mul_le_mul h2 h4
            omega)
          rwa [List.length_map, hlen, smul_eq_mul] at h
        have hw' : w.size ≤ hs.triples.size * g := by
          refine hwsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
          have : M' ⊆ neigh G n := hdu.subset_left
          have := Finset.card_le_card this
          omega
        simp only [NW.size, ShapeExpr.size, Shape.size]
        have hA1 : A.card * (1 + m) ≤ σ * g := Nat.mul_le_mul hAσ (by omega)
        have hA2 : A.card * (1 + σ * g) ≤ σ * (1 + σ * g) := Nat.mul_le_mul_right _ hAσ
        have hg0 : 1 ≤ g := by omega
        have hP : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hsq : (σ + 1) ^ 2 = σ * σ + 2 * σ + 1 := by ring
        have h3 : σ * (1 + σ * g) = σ + σ * σ * g := by ring
        have h4 : σ ≤ σ * g := Nat.le_mul_of_pos_right _ hg0
        have key : 1 + (MxL.map (fun p => 1 + p.2.card)).sum + w.size +
            (wsL.map (fun p => 1 + p.2.size)).sum ≤ ((σ + 1) ^ 2 + hs.triples.size) * g := by
          rw [hsq]
          have : ((σ * σ + 2 * σ + 1) + hs.triples.size) * g =
              σ * σ * g + 2 * (σ * g) + g + hs.triples.size * g := by ring
          omega
        calc _ ≤ ((σ + 1) ^ 2 + hs.triples.size) * g := key
          _ ≤ (2 + hs.triples.size) * (2 * (σ + 1) ^ 2 * g) := by
            have : ((σ + 1) ^ 2 + hs.triples.size) ≤ (2 + hs.triples.size) * (2 * (σ + 1) ^ 2) := by
              nlinarith
            calc ((σ + 1) ^ 2 + hs.triples.size) * g
                ≤ (2 + hs.triples.size) * (2 * (σ + 1) ^ 2) * g := Nat.mul_le_mul_right _ this
              _ = (2 + hs.triples.size) * (2 * (σ + 1) ^ 2 * g) := by ring
          _ ≤ (1 + xs.card + (1 + hs.triples.size + (hs.extra.getD ∅).card)) *
              (2 * (σ + 1) ^ 2 * g) := Nat.mul_le_mul_right _ (by omega)
  | or a b iha ihb =>
      intro hnf hxs h
      rcases (satisfies_or S G τ n a b).mp h with h | h
      · obtain ⟨w, hw, hsz⟩ := iha hnf.1 (fun x hx => hxs (Finset.mem_union_left _ hx)) h
        refine ⟨.left w, by simpa [checkN] using hw, ?_⟩
        simp only [NW.size, ShapeExpr.size]
        nlinarith
      · obtain ⟨w, hw, hsz⟩ := ihb hnf.2 (fun x hx => hxs (Finset.mem_union_right _ hx)) h
        refine ⟨.right w, by simpa [checkN] using hw, ?_⟩
        simp only [NW.size, ShapeExpr.size]
        nlinarith
  | and a b iha ihb =>
      intro hnf hxs h
      obtain ⟨h1, h2⟩ := (satisfies_and S G τ n a b).mp h
      obtain ⟨w1, hw1, hs1⟩ := iha hnf.1 (fun x hx => hxs (Finset.mem_union_left _ hx)) h1
      obtain ⟨w2, hw2, hs2⟩ := ihb hnf.2 (fun x hx => hxs (Finset.mem_union_right _ hx)) h2
      refine ⟨.both w1 w2, by simp [checkN, hw1, hw2], ?_⟩
      simp only [NW.size, ShapeExpr.size]
      nlinarith
  | not s _ =>
      intro hnf
      exact hnf.elim

/-! ### The fragment, and its stratification `σ ≡ 1` -/

/-- The fragment of this file: well formed, no `not`,
no `restr(x)`, and each `extends` target in `X`. -/
structure Fragment (S : Schema) : Prop where
  wf : S.WellFormed
  notFree : S.NotFree
  noRestr : S.NoRestr
  targets : S.TargetsInX

theorem depsAux_negRefs_of_notFree : ∀ s : ShapeExpr, s.NotFree → (s.depsAux false).negRefs = ∅
  | .ofShape _, _ => by simp [ShapeExpr.depsAux, Shape.depInfo]
  | .extends _ _, _ => by simp [ShapeExpr.depsAux, Shape.depInfo]
  | .constraint _, _ => rfl
  | .or a b, h => by
      simp [ShapeExpr.depsAux, depsAux_negRefs_of_notFree a h.1, depsAux_negRefs_of_notFree b h.2]
  | .and a b, h => by
      simp [ShapeExpr.depsAux, depsAux_negRefs_of_notFree a h.1, depsAux_negRefs_of_notFree b h.2]
  | .not _, h => h.elim

theorem shape_extraNegRefs (h : Shape) (neg : Bool) (hw : h.WellFormedExtra) :
    (h.depInfo neg).extraNegRefs = ∅ := by
  unfold Shape.depInfo
  simp only
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro pz hpz hex
  have : pz.1 ∈ h.triples.props ∩ h.extra.getD ∅ :=
    Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hpz, hex⟩
  rw [hw] at this
  simp at this

theorem depsAux_extraNegRefs_of_wf :
    ∀ (s : ShapeExpr) (neg : Bool), s.WellFormedExtra → (s.depsAux neg).extraNegRefs = ∅
  | .ofShape h, neg, hw => shape_extraNegRefs h neg hw
  | .extends _ h, neg, hw => shape_extraNegRefs h neg hw
  | .constraint _, _, _ => rfl
  | .or a b, neg, hw => by
      simp [ShapeExpr.depsAux, depsAux_extraNegRefs_of_wf a neg hw.1,
        depsAux_extraNegRefs_of_wf b neg hw.2]
  | .and a b, neg, hw => by
      simp [ShapeExpr.depsAux, depsAux_extraNegRefs_of_wf a neg hw.1,
        depsAux_extraNegRefs_of_wf b neg hw.2]
  | .not s, _, hw => depsAux_extraNegRefs_of_wf s true hw

/-- Without `not`, and with the invariant (*), `D_S` has no negative edge.
Thus, `σ ≡ 1` is a stratification. -/
def strat1 (S : Schema) (hF : Fragment S) : Stratification S where
  k := 1
  strat := fun _ => 1
  mem_range := fun _ _ => ⟨le_rfl, le_rfl⟩
  dep_le := fun _ _ _ _ => le_rfl
  negDep_lt := by
    intro z hz z' hneg
    exfalso
    rcases hneg with h | h
    · rw [Schema.depShapeNeg, ShapeExpr.shapeSyntax_deps,
        depsAux_negRefs_of_notFree _ (hF.notFree z hz)] at h
      simp at h
    · rw [Schema.depExtraNeg, ShapeExpr.shapeSyntax_deps,
        depsAux_extraNegRefs_of_wf _ false (hF.wf.wfExtra z)] at h
      simp at h

/-- With one stratum, each correct typing is a subset of `τ_max`. -/
theorem subset_Typing8_strat1 {S : Schema} (hF : Fragment S) {G : Graph} {T : Typing}
    (hsub : T ⊆ S.univTyping G) (hc : S.CorrectTyping G T) : T ⊆ Typing8 G S (strat1 S hF) := by
  have htop : S.stratRestrict (strat1 S hF).strat 1 = S := Schema.stratRestrict_top (strat1 S hF)
  have h0 : S.stratum (strat1 S hF).strat 0 = ∅ := by
    ext z; simp [Schema.stratum, strat1]
  show T ⊆ maxTypingAgreeing (S.stratRestrict (strat1 S hF).strat 1) G
    (S.stratum (strat1 S hF).strat 0) (stratTypingSeq S (strat1 S hF).strat G 0)
  rw [htop, h0]
  apply subset_maxTypingAgreeing hsub hc
  simp [restrictTyping]

/-! ### The certificate -/

/-- A certificate: a typing `T`, and for each pair of `T`
the label whose definition it satisfies (the label itself,
or a descendant for an abstract label) with a witness. -/
structure Cert where
  T : Typing
  wit : List (Assoc × (Label × NW))

/-- The size of a certificate. -/
def Cert.size (c : Cert) : ℕ := c.T.card + (c.wit.map (fun e => 1 + e.2.2.size)).sum

/-- The check of one pair of `T`. -/
def checkPair (evalC : NodeConstraint → RDFNode → Bool) (S : Schema) (T : Typing) (G : Graph)
    (p : Assoc) (e : Label × NW) : Bool :=
  (if p.2 ∈ S.A then decide (e.1 ∈ S.X ∧ p.2 ∈ ancReach S e.1 ∧ e.1 ∉ S.A)
    else decide (e.1 = p.2)) &&
    checkN evalC S T G p.1 e.2 (S.shapeDef e.1)

/-- **The certificate check.**
It is a computable function (with the constraint oracle `evalC`). -/
def check (evalC : NodeConstraint → RDFNode → Bool) (G : Graph) (S : Schema) (τ : Typing)
    (c : Cert) : Bool :=
  decide (τ ⊆ c.T) && decide (c.T ⊆ S.univTyping G) &&
    decide (∀ p ∈ c.T, checkPair evalC S c.T G p (lk (p.2, NW.constr) c.wit p) = true)

/-- **Soundness of the check.** -/
theorem check_sound {S : Schema} (hF : Fragment S) {evalC : NodeConstraint → RDFNode → Bool}
    (hC : ConstraintOracle evalC) {G : Graph} {τ : Typing} {c : Cert}
    (h : check evalC G S τ c = true) : Validates G S τ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hτ, hU⟩, hall⟩ := h
  have hXC := Schema.TargetsInX.xClosed hF.targets
  have hcorr : S.CorrectTyping G c.T := by
    intro n z hz
    have hzY : z ∈ S.Y ∪ S.X := (Finset.mem_product.mp (hU hz)).2
    have hp := hall (n, z) hz
    unfold checkPair at hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hsel, hN⟩ := hp
    by_cases hA : z ∈ S.A
    · simp only [hA, ↓reduceIte, decide_eq_true_eq] at hsel
      obtain ⟨hxX, hzanc, hxA⟩ := hsel
      have hxY := Finset.mem_union_right S.Y hxX
      have hsat := checkN_sound hC hXC hF.noRestr _ _ (hF.notFree _ hxY) (hF.targets _ hxY) hN
      refine ⟨fun h => absurd hA h, fun _ => ⟨_, ?_, hsat⟩⟩
      rw [ancReach_eq_anc hXC hxX, Schema.mem_anc] at hzanc
      exact Finset.mem_sdiff.mpr ⟨Schema.mem_desc.mpr ⟨hxX, hzanc.2⟩, hxA⟩
    · simp only [hA, ↓reduceIte, decide_eq_true_eq] at hsel
      rw [hsel] at hN
      have hsat := checkN_sound hC hXC hF.noRestr _ _ (hF.notFree _ hzY) (hF.targets _ hzY) hN
      exact ⟨fun _ => hsat, fun h => absurd h hA⟩
  rw [validates_iff hF.wf (strat1 S hF)]
  exact hτ.trans (subset_Typing8_strat1 hF hU hcorr)

theorem nodes_card_le (G : Graph) : G.nodes.card ≤ 2 * G.card := by
  unfold Graph.nodes
  have h1 := Finset.card_image_le (s := G) (f := fun t => (t.subj : RDFNode))
  have h2 := Finset.card_image_le (s := G) (f := Triple.obj)
  have := Finset.card_union_le (G.image (fun t => (t.subj : RDFNode))) (G.image Triple.obj)
  omega

/-- **Completeness of the check, with a polynomial size.**
If `τ ⊆ τ_max`, then `check` accepts a certificate of size at most `8 · (N + 1)^7`. -/
theorem exists_cert {S : Schema} (hF : Fragment S) {evalC : NodeConstraint → RDFNode → Bool}
    (hC : ConstraintOracle evalC) {G : Graph} {τ : Typing} (hV : Validates G S τ) :
    ∃ c, check evalC G S τ c = true ∧ c.size ≤ 8 * (inputSize G S τ + 1) ^ 7 := by
  have hXC := Schema.TargetsInX.xClosed hF.targets
  set st := strat1 S hF
  set T := Typing8 G S st with hTdef
  have hτT : τ ⊆ T := (validates_iff hF.wf st G τ).mp hV
  have hcorr : S.CorrectTyping G T :=
    proposition1 hF.wf.acyclic hF.wf.wfExtra hF.wf.nef hF.wf.dClosed st G
  have hU : T ⊆ S.univTyping G := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := InheritanceCore.mem_stratTypingSeq_bounds hF.wf.acyclic hF.wf.wfExtra
      hF.wf.nef hF.wf.dClosed st G hp
    exact Finset.mem_product.mpr ⟨h1, h2⟩
  set σ := S.size
  set W := σ * (2 * (σ + 1) ^ 2 * (G.card + 1) ^ 2) with hW
  have hfac : ∀ n, nodeFactor S G n ≤ 2 * (σ + 1) ^ 2 * (G.card + 1) ^ 2 := by
    intro n
    unfold nodeFactor
    have : (neigh G n).card ≤ G.card := Finset.card_filter_le _ _
    have : ((neigh G n).card + 1) ^ 2 ≤ (G.card + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact Nat.mul_le_mul_left _ this
  have hwit : ∀ {n : RDFNode} {x : Label} {w : NW}, x ∈ S.Y ∪ S.X →
      w.size ≤ (S.shapeDef x).size * nodeFactor S G n → w.size ≤ W := by
    intro n x w hx hw
    exact hw.trans (Nat.mul_le_mul (shapeDef_size_le hx) (hfac n))
  have hpick : ∀ p ∈ T, ∃ e : Label × NW, checkPair evalC S T G p e = true ∧ e.2.size ≤ W := by
    rintro ⟨n, z⟩ hp
    have hzY : z ∈ S.Y ∪ S.X := (Finset.mem_product.mp (hU hp)).2
    obtain ⟨hplain, habs⟩ := hcorr n z hp
    by_cases hA : z ∈ S.A
    · obtain ⟨x, hx, hsat⟩ := habs hA
      obtain ⟨hxdesc, hxA⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxX, hpath⟩ := Schema.mem_desc.mp hxdesc
      have hxY := Finset.mem_union_right S.Y hxX
      obtain ⟨w, hw, hws⟩ :=
        exists_checkN hC hXC hF.noRestr _ (hF.notFree x hxY) (hF.targets x hxY) hsat
      refine ⟨(x, w), ?_, hwit hxY hws⟩
      unfold checkPair
      simp only [hA, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hxX, ?_, hxA⟩, hw⟩
      rw [ancReach_eq_anc hXC hxX]
      exact Schema.mem_anc.mpr ⟨S.A_subX hA, hpath⟩
    · obtain ⟨w, hw, hws⟩ :=
        exists_checkN hC hXC hF.noRestr _ (hF.notFree z hzY) (hF.targets z hzY) (hplain hA)
      refine ⟨(z, w), ?_, hwit hzY hws⟩
      unfold checkPair
      simp only [hA, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨trivial, hw⟩
  choose! pick hpick1 hpick2 using hpick
  let c : Cert := ⟨T, T.toList.map (fun p => (p, pick p))⟩
  have hlk : ∀ p ∈ T, lk (p.2, NW.constr) c.wit p = pick p :=
    fun p hp => lk_map _ _ _ (Finset.mem_toList.mpr hp)
  refine ⟨c, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hτT, hU⟩, fun p hp => ?_⟩
    rw [hlk p hp]
    exact hpick1 p hp
  · -- the size bound
    have hsum : (c.wit.map (fun e => 1 + e.2.2.size)).sum ≤ T.card * (1 + W) := by
      have hmap : c.wit.map (fun e => 1 + e.2.2.size) = T.toList.map (fun p => 1 + (pick p).2.size) := by
        simp [c, List.map_map, Function.comp_def]
      rw [hmap]
      have h := List.sum_le_card_nsmul (T.toList.map (fun p => 1 + (pick p).2.size)) (1 + W) (by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        have := hpick2 p (Finset.mem_toList.mp hp)
        omega)
      rwa [List.length_map, Finset.length_toList, smul_eq_mul] at h
    have hTcard : T.card ≤ 2 * G.card * σ := by
      have h1 := Finset.card_le_card hU
      unfold Schema.univTyping at h1
      rw [Finset.card_product] at h1
      have h2 := nodes_card_le G
      have h3 := card_YX_le_size S
      calc T.card ≤ G.nodes.card * (S.Y ∪ S.X).card := h1
        _ ≤ (2 * G.card) * σ := Nat.mul_le_mul h2 h3
    set N := inputSize G S τ with hN
    have hGN : G.card ≤ N := by rw [hN]; unfold inputSize; omega
    have hσN : σ ≤ N := by rw [hN]; unfold inputSize; omega
    have hWN : W ≤ 2 * N * (N + 1) ^ 4 := by
      rw [hW]
      have h1 : (σ + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (G.card + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc σ * (2 * (σ + 1) ^ 2 * (G.card + 1) ^ 2)
          ≤ N * (2 * (N + 1) ^ 2 * (N + 1) ^ 2) :=
            Nat.mul_le_mul hσN (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2)
        _ = 2 * N * (N + 1) ^ 4 := by ring
    have hTN : T.card ≤ 2 * N * N := hTcard.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hGN) hσN)
    show T.card + (c.wit.map (fun e => 1 + e.2.2.size)).sum ≤ 8 * (N + 1) ^ 7
    have hA : T.card * (1 + W) ≤ 2 * N * N * (1 + 2 * N * (N + 1) ^ 4) :=
      Nat.mul_le_mul hTN (by omega)
    have hB : 2 * N * N + 2 * N * N * (1 + 2 * N * (N + 1) ^ 4) ≤ 8 * (N + 1) ^ 7 := by
      have h1 : N * N ≤ (N + 1) ^ 7 := by
        calc N * N ≤ (N + 1) ^ 2 := by nlinarith
          _ ≤ (N + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : N * N * N * (N + 1) ^ 4 ≤ (N + 1) ^ 7 := by
        have : N * N * N ≤ (N + 1) ^ 3 := by
          calc N * N * N ≤ (N + 1) * (N + 1) * (N + 1) := by
                have := Nat.le_succ N
                exact Nat.mul_le_mul (Nat.mul_le_mul this this) this
            _ = (N + 1) ^ 3 := by ring
        calc N * N * N * (N + 1) ^ 4 ≤ (N + 1) ^ 3 * (N + 1) ^ 4 := Nat.mul_le_mul_right _ this
          _ = (N + 1) ^ 7 := by ring
      have : 2 * N * N + 2 * N * N * (1 + 2 * N * (N + 1) ^ 4) =
          4 * (N * N) + 4 * (N * N * N * (N + 1) ^ 4) := by ring
      omega
    omega

/-- **Validation is in NP for the fragment.**
`Validates G S τ` holds if and only if a certificate
of polynomial size passes the computable check. -/
theorem validation_in_NP {S : Schema} (hF : Fragment S) {evalC : NodeConstraint → RDFNode → Bool}
    (hC : ConstraintOracle evalC) (G : Graph) (τ : Typing) :
    Validates G S τ ↔
      ∃ c : Cert, c.size ≤ 8 * (inputSize G S τ + 1) ^ 7 ∧ check evalC G S τ c = true := by
  constructor
  · intro hV
    obtain ⟨c, hc, hs⟩ := exists_cert hF hC hV
    exact ⟨c, hs, hc⟩
  · rintro ⟨c, -, hc⟩
    exact check_sound hF hC hc

/-- The NP-hardness reduction produces schemas in the fragment.
Thus, validation is NP-complete in the fragment (with the NP-completeness of Exact Cover). -/
theorem posSchema_fragment (I : ExactCover) : Fragment (schemaOf (posBody I)) where
  wf := wellFormed_schemaOf (goodBody_pos I)
  notFree := by
    intro z _
    simp only [shapeDef_schemaOf]
    split_ifs
    · exact trivial
    · exact trivial
  noRestr := by intro x hx; simp [schemaOf] at hx
  targets := by
    intro z _
    simp only [shapeDef_schemaOf]
    split_ifs <;> simp [posBody, ShapeExpr.extendsTargets]

end ShexLean.Inheritance.Complexity
