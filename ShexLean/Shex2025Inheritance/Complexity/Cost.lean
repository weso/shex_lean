import ShexLean.Shex2025Inheritance.Complexity.Certificate

/-!
The cost of the certificate check and of the reductions, in an explicit cost model.

Lean does not measure the running time of a function.
Thus, this file defines a cost function next to each function, with the same recursion.
**The cost model:**

* An operation on two `Finset`s of sizes `a` and `b` (a subset test,
  a difference, a filter) costs `opCost a b = (a + 1) · (b + 1)`.
  This is the cost of a direct implementation on lists.
* A call to the constraint oracle `evalC` costs `1`.
* The computation of an ancestor set `ancReach` costs `(|S| + 1)³` for each start label.
* `&&` stops at the first `false` (as in the compiled code).
  Thus, the cost of a part that comes after a test that fails is not counted.

The results:

* `costE_le`, `costShape_le`, `costN_le`: the cost of each check is at most
  the size of its witness times a polynomial in a bound `B` on all the sizes.
* `costCheck_le`: the cost of `check` is at most `22 · (B + 2)^6`, with `B = |c| + N`.
* `costCheck_poly`: for an input in the fragment that `Validates`, a
  certificate exists whose check costs at most `22 · (9 · (N + 1)^7 + 2)^6`.
  This is a polynomial in the size `N` of the input.
* `costReduction_le`: the reductions of `Hardness.lean` cost at most `(|I| + 1)²`.

These are statements in the model.
They do not say how fast the compiled Lean code is.
-/

namespace ShexLean.Inheritance.Complexity

open ShexLean.InheritanceCore hiding Schema

/-- The cost of one operation on two `Finset`s of sizes `a` and `b`. -/
def opCost (a b : ℕ) : ℕ := (a + 1) * (b + 1)

theorem opCost_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : opCost a b ≤ (B + 1) ^ 2 := by
  unfold opCost
  calc (a + 1) * (b + 1) ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ = (B + 1) ^ 2 := by ring

theorem EW.size_pos (w : EW) : 1 ≤ w.size := by
  cases w <;> simp only [EW.size] <;> omega

theorem NW.size_pos (w : NW) : 1 ≤ w.size := by
  cases w <;> simp only [NW.size] <;> omega

/-! ### Table 1 -/

/-- The cost of `checkE`, with the same recursion. -/
def costE (τ : Typing) : EW → TripleExpr → Finset Triple → ℕ
  | .leaf, .empty, M => opCost M.card 0
  | .leaf, .tc _ _, M => opCost M.card τ.card
  | .left w, .choice e1 _, M => 1 + costE τ w e1 M
  | .right w, .choice _ e2, M => 1 + costE τ w e2 M
  | .seq M1 w1 w2, .seq e1 e2, M =>
      1 + 2 * opCost M1.card M.card + costE τ w1 e1 M1 + costE τ w2 e2 (M \ M1)
  | .starNil, .star _, M => opCost M.card 0
  | .starCons N w rest, .star e, M =>
      1 + 2 * opCost N.card M.card + costE τ w e N + costE τ rest (.star e) (M \ N)
  | _, _, _ => 1

theorem costE_le {τ : Typing} {B : ℕ} (hτ : τ.card ≤ B) :
    ∀ (w : EW) (e : TripleExpr) (M : Finset Triple), M.card ≤ B → w.size ≤ B →
      costE τ w e M ≤ w.size * (3 * (B + 1) ^ 2) := by
  have hQ : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  intro w
  induction w with
  | leaf =>
      intro e M hM _
      simp only [EW.size, one_mul]
      cases e <;> simp only [costE]
      · exact (opCost_le hM (Nat.zero_le _)).trans (by omega)
      · exact (opCost_le hM hτ).trans (by omega)
      all_goals omega
  | left w ih =>
      intro e M hM hw
      simp only [EW.size] at hw ⊢
      cases e with
      | choice e1 e2 =>
          simp only [costE]
          have := ih e1 M hM (by omega)
          nlinarith
      | _ => simp only [costE]; nlinarith
  | right w ih =>
      intro e M hM hw
      simp only [EW.size] at hw ⊢
      cases e with
      | choice e1 e2 =>
          simp only [costE]
          have := ih e2 M hM (by omega)
          nlinarith
      | _ => simp only [costE]; nlinarith
  | seq M1 w1 w2 ih1 ih2 =>
      intro e M hM hw
      simp only [EW.size] at hw ⊢
      cases e with
      | seq e1 e2 =>
          simp only [costE]
          have h1 := ih1 e1 M1 (by omega) (by omega)
          have h2 := ih2 e2 (M \ M1) ((Finset.card_le_card Finset.sdiff_subset).trans hM) (by omega)
          have h3 := opCost_le (a := M1.card) (b := M.card) (B := B) (by omega) hM
          nlinarith
      | _ => simp only [costE]; nlinarith
  | starNil =>
      intro e M hM _
      simp only [EW.size, one_mul]
      cases e <;> simp only [costE]
      case star => exact (opCost_le hM (Nat.zero_le _)).trans (by omega)
      all_goals omega
  | starCons N w rest ihw ihr =>
      intro e M hM hw
      simp only [EW.size] at hw ⊢
      cases e with
      | star e =>
          simp only [costE]
          have h1 := ihw e N (by omega) (by omega)
          have h2 := ihr (.star e) (M \ N) ((Finset.card_le_card Finset.sdiff_subset).trans hM)
            (by omega)
          have h3 := opCost_le (a := N.card) (b := M.card) (B := B) (by omega) hM
          nlinarith
      | _ => simp only [costE]; nlinarith

/-! ### Rule 17 -/

/-- The cost of `checkShape`: `Me` and `Mnotin` (a filter with a search in
`e.tcs` and in `τ`), the tests on `props`, and the check of the witness. -/
def costShape (τ : Typing) (M : Finset Triple) (h : Shape) (w : EW) : ℕ :=
  opCost M.card (h.triples.size * τ.card) + 3 * opCost M.card h.size +
    costE τ w h.triples (MeReach τ M h.triples)

theorem costShape_le {τ : Typing} {M : Finset Triple} {h : Shape} {w : EW} {B : ℕ}
    (hτ : τ.card ≤ B) (hM : M.card ≤ B) (hh : h.size ≤ B) (hw : w.size ≤ B) :
    costShape τ M h w ≤ (1 + w.size) * (4 * (B + 1) ^ 3) := by
  unfold costShape
  have hB1 : 1 ≤ B + 1 := by omega
  have hte : h.triples.size ≤ B := by unfold Shape.size at hh; omega
  have h1 : opCost M.card (h.triples.size * τ.card) ≤ (B + 1) ^ 3 := by
    unfold opCost
    have : h.triples.size * τ.card ≤ B * B := Nat.mul_le_mul hte hτ
    calc (M.card + 1) * (h.triples.size * τ.card + 1) ≤ (B + 1) * (B * B + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (B + 1) ^ 3 := by nlinarith
  have h2 := opCost_le hM hh
  have hMe : (MeReach τ M h.triples).card ≤ B := (Finset.card_filter_le _ _).trans hM
  have h3 := costE_le hτ w h.triples _ hMe hw
  have h4 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
  nlinarith

/-! ### Table 2 -/

theorem lk_le {α β : Type} [DecidableEq α] (f : β → ℕ) (d : β) :
    ∀ (l : List (α × β)) (x : α), f (lk d l x) ≤ f d + (l.map (fun p => f p.2)).sum
  | [], _ => by simp [lk]
  | (a, b) :: l, x => by
      simp only [lk, List.map_cons, List.sum_cons]
      split_ifs
      · omega
      · have := lk_le f d l x; omega

theorem length_le_sum {β : Type} (f : β → ℕ) :
    ∀ l : List (Label × β), l.length ≤ (l.map (fun p => 1 + f p.2)).sum
  | [] => by simp
  | _ :: l => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := length_le_sum f l; omega

/-- The cost of `checkN`, with the same recursion.
For rule 18, it counts the ancestor set, the test of the
partition, the shape, and one check for each ancestor. -/
noncomputable def costN (S : Schema) (τ : Typing) (G : Graph) (n : RDFNode) : NW → ShapeExpr → ℕ
  | .constr, .constraint _ => 1
  | .shape w, .ofShape h => 1 + costShape τ (neigh G n) h w
  | .ext Mx w ws, .extends xs h =>
      1 + (xs.card + 1) * (S.size + 1) ^ 3 +
        opCost ((ancSetReach S xs).card + Mx.length) (neigh G n).card *
          ((ancSetReach S xs).card + 1) +
        costShape τ (restPart S (neigh G n) xs Mx) h w +
        (ancSetReach S xs).sum (fun x => Mx.length + ws.length +
          costE τ (lk .leaf ws x) (S.shapeDef x).extTe (lk ∅ Mx x))
  | .left w, .or a _ => 1 + costN S τ G n w a
  | .right w, .or _ b => 1 + costN S τ G n w b
  | .both w1 w2, .and a b => 1 + costN S τ G n w1 a + costN S τ G n w2 b
  | _, _ => 1

set_option maxHeartbeats 1600000 in
/-- **The cost of `checkN`** is at most the size of the witness times `16 · (B + 1)^4`. -/
theorem costN_le {S : Schema} (hXC : S.XClosed) {τ : Typing} {G : Graph} {n : RDFNode} {B : ℕ}
    (hτ : τ.card ≤ B) (hG : G.card ≤ B) (hS : S.size ≤ B) :
    ∀ (w : NW) (s : ShapeExpr), s.extendsTargets ⊆ S.X → s.size ≤ B → w.size ≤ B →
      costN S τ G n w s ≤ w.size * (16 * (B + 1) ^ 4) := by
  have hB1 : 1 ≤ B + 1 := by omega
  have hQ : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hneigh : (neigh G n).card ≤ B := (Finset.card_filter_le _ _).trans hG
  have p23 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
  have p34 : (B + 1) ^ 3 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right hB1 (by norm_num)
  intro w
  induction w with
  | constr =>
      intro s _ _ _
      cases s <;> simp only [costN, NW.size] <;> omega
  | shape w =>
      intro s _ hs hw
      cases s with
      | ofShape h =>
          simp only [costN, NW.size] at hw ⊢
          have hh : h.size ≤ B := by simp only [ShapeExpr.size] at hs; omega
          have := costShape_le hτ hneigh hh (w := w) (by omega)
          have : (1 + w.size) * (4 * (B + 1) ^ 3) ≤ (1 + w.size) * (4 * (B + 1) ^ 4) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
      | _ => simp only [costN, NW.size]; nlinarith
  | ext Mx w ws =>
      intro s hxs hs hw
      cases s with
      | «extends» xs h =>
          have hxs' : xs ⊆ S.X := hxs
          simp only [costN, NW.size] at hw ⊢
          set A := ancSetReach S xs
          have hA : A = S.ancSet xs := ancSetReach_eq_ancSet hXC hxs'
          have hAX : A ⊆ S.X := hA ▸ Schema.ancSet_subset_X
          have hAc : A.card ≤ B := (Finset.card_le_card (hAX.trans Finset.subset_union_right)).trans
            ((card_YX_le_size S).trans hS)
          have hxc : xs.card ≤ B := by simp only [ShapeExpr.size] at hs; omega
          have hh : h.size ≤ B := by simp only [ShapeExpr.size] at hs; omega
          have hMl := length_le_sum (fun M : Finset Triple => M.card) Mx
          have hwl := length_le_sum EW.size ws
          have hrest : (restPart S (neigh G n) xs Mx).card ≤ B :=
            (Finset.card_le_card Finset.sdiff_subset).trans hneigh
          have hcs := costShape_le hτ hrest hh (w := w) (by omega)
          have hpart : ∀ x ∈ A, Mx.length + ws.length +
              costE τ (lk .leaf ws x) (S.shapeDef x).extTe (lk ∅ Mx x) ≤
                2 * B + B * (3 * (B + 1) ^ 2) := by
            intro x hx
            have hc1 := lk_le Finset.card ∅ Mx x
            have hs1 := lk_le EW.size EW.leaf ws x
            simp only [Finset.card_empty, EW.size] at hc1 hs1
            have hsub1 : (Mx.map (fun p => p.2.card)).sum ≤ (Mx.map (fun p => 1 + p.2.card)).sum :=
              List.sum_le_sum (by intro p _; omega)
            have hsub2 : (ws.map (fun p => p.2.size)).sum ≤ (ws.map (fun p => 1 + p.2.size)).sum :=
              List.sum_le_sum (by intro p _; omega)
            have := costE_le hτ (lk .leaf ws x) (S.shapeDef x).extTe (lk ∅ Mx x) (by omega)
              (by omega)
            have : (lk .leaf ws x).size * (3 * (B + 1) ^ 2) ≤ B * (3 * (B + 1) ^ 2) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          have hsum : A.sum (fun x => Mx.length + ws.length +
              costE τ (lk .leaf ws x) (S.shapeDef x).extTe (lk ∅ Mx x)) ≤
                A.card * (2 * B + B * (3 * (B + 1) ^ 2)) := by
            have := Finset.sum_le_card_nsmul A _ _ hpart
            rwa [smul_eq_mul] at this
          have hop : opCost (A.card + Mx.length) (neigh G n).card ≤ (2 * B + 1) * (B + 1) := by
            unfold opCost; exact Nat.mul_le_mul (by omega) (by omega)
          -- each term is at most a multiple of `(B + 1)^4`
          have t1 : (xs.card + 1) * (S.size + 1) ^ 3 ≤ (B + 1) ^ 4 := by
            calc (xs.card + 1) * (S.size + 1) ^ 3 ≤ (B + 1) * (B + 1) ^ 3 :=
                  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
              _ = (B + 1) ^ 4 := by ring
          have t2 : opCost (A.card + Mx.length) (neigh G n).card * (A.card + 1) ≤
              2 * (B + 1) ^ 4 := by
            calc _ ≤ (2 * B + 1) * (B + 1) * (B + 1) := Nat.mul_le_mul hop (by omega)
              _ ≤ 2 * (B + 1) ^ 4 := by nlinarith
          have t3 : (1 + w.size) * (4 * (B + 1) ^ 3) ≤ 4 * (B + 1) ^ 4 := by
            calc (1 + w.size) * (4 * (B + 1) ^ 3) ≤ (B + 1) * (4 * (B + 1) ^ 3) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = 4 * (B + 1) ^ 4 := by ring
          have t4 : A.card * (2 * B + B * (3 * (B + 1) ^ 2)) ≤ 5 * (B + 1) ^ 4 := by
            calc A.card * (2 * B + B * (3 * (B + 1) ^ 2)) ≤ B * (2 * B + B * (3 * (B + 1) ^ 2)) :=
                  Nat.mul_le_mul_right _ hAc
              _ ≤ 5 * (B + 1) ^ 4 := by nlinarith
          have hw1 : 1 ≤ 1 + (Mx.map (fun p => 1 + p.2.card)).sum + w.size +
              (ws.map (fun p => 1 + p.2.size)).sum := by omega
          calc _ ≤ (B + 1) ^ 4 + (B + 1) ^ 4 + 2 * (B + 1) ^ 4 + 4 * (B + 1) ^ 4 +
                5 * (B + 1) ^ 4 :=
                Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hQ t1) t2)
                  (hcs.trans t3)) (hsum.trans t4)
            _ ≤ 16 * (B + 1) ^ 4 := by omega
            _ ≤ _ := Nat.le_mul_of_pos_left _ hw1
      | _ => simp only [costN, NW.size]; nlinarith
  | left w ih =>
      intro s hxs hs hw
      simp only [NW.size] at hw ⊢
      cases s with
      | or a b =>
          simp only [costN]
          have := ih a (fun x hx => hxs (Finset.mem_union_left _ hx))
            (by simp only [ShapeExpr.size] at hs; omega) (by omega)
          nlinarith
      | _ => simp only [costN]; nlinarith
  | right w ih =>
      intro s hxs hs hw
      simp only [NW.size] at hw ⊢
      cases s with
      | or a b =>
          simp only [costN]
          have := ih b (fun x hx => hxs (Finset.mem_union_right _ hx))
            (by simp only [ShapeExpr.size] at hs; omega) (by omega)
          nlinarith
      | _ => simp only [costN]; nlinarith
  | both w1 w2 ih1 ih2 =>
      intro s hxs hs hw
      simp only [NW.size] at hw ⊢
      cases s with
      | and a b =>
          simp only [costN]
          have h1 := ih1 a (fun x hx => hxs (Finset.mem_union_left _ hx))
            (by simp only [ShapeExpr.size] at hs; omega) (by omega)
          have h2 := ih2 b (fun x hx => hxs (Finset.mem_union_right _ hx))
            (by simp only [ShapeExpr.size] at hs; omega) (by omega)
          nlinarith
      | _ => simp only [costN]; nlinarith

/-! ### The full check -/

/-- The cost of `check`.
The two subset tests come first.
Each later part is counted only if the tests before it pass (`&&` stops at the first `false`).
For each pair, it counts the lookup of the witness,
the test of the label (with `ancReach`), and `checkN`. -/
noncomputable def costCheck (G : Graph) (S : Schema) (τ : Typing) (c : Cert) : ℕ :=
  opCost τ.card c.T.card +
    (if τ ⊆ c.T then
      opCost c.T.card ((2 * G.card + 1) * (S.size + 1)) +
        (if c.T ⊆ S.univTyping G then
          c.T.sum (fun p => c.wit.length + (S.size + 1) ^ 4 +
            (if (if p.2 ∈ S.A then
                  (lk (p.2, NW.constr) c.wit p).1 ∈ S.X ∧
                    p.2 ∈ ancReach S (lk (p.2, NW.constr) c.wit p).1 ∧
                    (lk (p.2, NW.constr) c.wit p).1 ∉ S.A
                else (lk (p.2, NW.constr) c.wit p).1 = p.2) then
              costN S c.T G p.1 (lk (p.2, NW.constr) c.wit p).2
                (S.shapeDef (lk (p.2, NW.constr) c.wit p).1)
            else 0))
        else 0)
    else 0)

set_option maxHeartbeats 1600000 in
/-- **The cost of `check` is polynomial** in the sizes of the certificate and of the input. -/
theorem costCheck_le {S : Schema} (hF : Fragment S) (G : Graph) (τ : Typing) (c : Cert) :
    costCheck G S τ c ≤ 22 * (c.size + inputSize G S τ + 2) ^ 6 := by
  have hXC := Schema.TargetsInX.xClosed hF.targets
  set B := c.size + inputSize G S τ with hB
  have hTB : c.T.card ≤ B := by rw [hB]; unfold Cert.size; omega
  have hτB : τ.card ≤ B := by rw [hB]; unfold inputSize; omega
  have hGB : G.card ≤ B := by rw [hB]; unfold inputSize; omega
  have hSB : S.size ≤ B := by rw [hB]; unfold inputSize; omega
  have hsumB : (c.wit.map (fun e => 1 + e.2.2.size)).sum ≤ B := by rw [hB]; unfold Cert.size; omega
  have hlenB : c.wit.length ≤ B := by
    have : c.wit.length ≤ (c.wit.map (fun e => 1 + e.2.2.size)).sum := by
      induction c.wit with
      | nil => simp
      | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    omega
  have hB1 : 1 ≤ B + 2 := by omega
  have q1 : (B + 1) ^ 2 ≤ (B + 2) ^ 6 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hB1 (by norm_num))
  have hpair : c.T ⊆ S.univTyping G → ∀ p ∈ c.T, c.wit.length + (S.size + 1) ^ 4 +
      (if (if p.2 ∈ S.A then
            (lk (p.2, NW.constr) c.wit p).1 ∈ S.X ∧
              p.2 ∈ ancReach S (lk (p.2, NW.constr) c.wit p).1 ∧
              (lk (p.2, NW.constr) c.wit p).1 ∉ S.A
          else (lk (p.2, NW.constr) c.wit p).1 = p.2) then
        costN S c.T G p.1 (lk (p.2, NW.constr) c.wit p).2
          (S.shapeDef (lk (p.2, NW.constr) c.wit p).1)
      else 0) ≤ 18 * (B + 2) ^ 5 := by
    intro hU p hp
    have hpY : p.2 ∈ S.Y ∪ S.X := (Finset.mem_product.mp (hU hp)).2
    generalize he : lk (p.2, NW.constr) c.wit p = e
    have hesz : e.2.size ≤ B + 1 := by
      have h := lk_le (fun q : Label × NW => q.2.size) (p.2, NW.constr) c.wit p
      rw [he] at h
      simp only [NW.size] at h
      have : (c.wit.map (fun q => q.2.2.size)).sum ≤ (c.wit.map (fun e => 1 + e.2.2.size)).sum :=
        List.sum_le_sum (by intro q _; omega)
      omega
    have hcostX : ∀ x, x ∈ S.Y ∪ S.X → costN S c.T G p.1 e.2 (S.shapeDef x) ≤ 16 * (B + 2) ^ 5 := by
      intro x hxY
      have := costN_le (τ := c.T) (G := G) (n := p.1) hXC (B := B + 1) (by omega) (by omega) (by omega) e.2
        (S.shapeDef x) (hF.targets _ hxY) ((shapeDef_size_le hxY).trans (by omega)) hesz
      calc _ ≤ e.2.size * (16 * (B + 1 + 1) ^ 4) := this
        _ ≤ (B + 2) * (16 * (B + 2) ^ 4) := Nat.mul_le_mul (by omega) le_rfl
        _ = 16 * (B + 2) ^ 5 := by ring
    have hcost : (if (if p.2 ∈ S.A then
            e.1 ∈ S.X ∧ p.2 ∈ ancReach S e.1 ∧ e.1 ∉ S.A else e.1 = p.2) then
          costN S c.T G p.1 e.2 (S.shapeDef e.1) else 0) ≤ 16 * (B + 2) ^ 5 := by
      by_cases hA : p.2 ∈ S.A
      · simp only [hA, ↓reduceIte]
        split_ifs with hg
        · exact hcostX e.1 (Finset.mem_union_right S.Y hg.1)
        · exact Nat.zero_le _
      · simp only [hA, ↓reduceIte]
        split_ifs with hg
        · rw [hg]; exact hcostX p.2 hpY
        · exact Nat.zero_le _
    have t1 : (S.size + 1) ^ 4 ≤ (B + 2) ^ 5 :=
      (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right hB1 (by norm_num))
    have t0 : c.wit.length ≤ (B + 2) ^ 5 :=
      hlenB.trans ((Nat.le_self_pow (by norm_num) _).trans (Nat.pow_le_pow_left (by omega) 5))
    calc _ ≤ (B + 2) ^ 5 + (B + 2) ^ 5 + 16 * (B + 2) ^ 5 :=
          Nat.add_le_add (Nat.add_le_add t0 t1) hcost
      _ = 18 * (B + 2) ^ 5 := by ring
  have hA : opCost τ.card c.T.card ≤ (B + 2) ^ 6 := (opCost_le hτB hTB).trans q1
  have hB2 : opCost c.T.card ((2 * G.card + 1) * (S.size + 1)) ≤ 3 * (B + 2) ^ 6 := by
    unfold opCost
    calc (c.T.card + 1) * ((2 * G.card + 1) * (S.size + 1) + 1)
        ≤ (B + 2) * ((2 * B + 1) * (B + 1) + 1) :=
          Nat.mul_le_mul (by omega) (by
            have := Nat.mul_le_mul (show 2 * G.card + 1 ≤ 2 * B + 1 by omega)
              (show S.size + 1 ≤ B + 1 by omega)
            omega)
      _ ≤ 3 * (B + 2) ^ 3 := by nlinarith
      _ ≤ 3 * (B + 2) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by norm_num))
  unfold costCheck
  by_cases h1 : τ ⊆ c.T
  · by_cases h2 : c.T ⊆ S.univTyping G
    · simp only [h1, h2, ↓reduceIte]
      have hsum := Finset.sum_le_card_nsmul c.T _ _ (hpair h2)
      rw [smul_eq_mul] at hsum
      have hC : c.T.card * (18 * (B + 2) ^ 5) ≤ 18 * (B + 2) ^ 6 := by
        calc c.T.card * (18 * (B + 2) ^ 5) ≤ (B + 2) * (18 * (B + 2) ^ 5) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 18 * (B + 2) ^ 6 := by ring
      calc _ ≤ (B + 2) ^ 6 + (3 * (B + 2) ^ 6 + 18 * (B + 2) ^ 6) :=
            Nat.add_le_add hA (Nat.add_le_add hB2 (hsum.trans hC))
        _ = 22 * (B + 2) ^ 6 := by ring
    · simp only [h1, h2, ↓reduceIte]
      calc _ ≤ (B + 2) ^ 6 + (3 * (B + 2) ^ 6 + 0) := Nat.add_le_add hA (Nat.add_le_add hB2 le_rfl)
        _ ≤ 22 * (B + 2) ^ 6 := by omega
  · simp only [h1, ↓reduceIte]
    calc _ ≤ (B + 2) ^ 6 + 0 := Nat.add_le_add hA le_rfl
      _ ≤ 22 * (B + 2) ^ 6 := by omega

/-- **For a valid input in the fragment, a certificate exists
whose check has a polynomial cost** in the size `N` of the input. -/
theorem costCheck_poly {S : Schema} (hF : Fragment S) {evalC : NodeConstraint → RDFNode → Bool}
    (hC : ConstraintOracle evalC) {G : Graph} {τ : Typing} (hV : Validates G S τ) :
    ∃ c, check evalC G S τ c = true ∧
      costCheck G S τ c ≤ 22 * (9 * (inputSize G S τ + 1) ^ 7 + 2) ^ 6 := by
  obtain ⟨c, hc, hs⟩ := exists_cert hF hC hV
  refine ⟨c, hc, (costCheck_le hF G τ c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 6))⟩
  have : inputSize G S τ ≤ (inputSize G S τ + 1) ^ 7 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  omega

/-! ### The cost of the reductions -/

/-- The cost of the reductions of `Hardness.lean`: one triple and
one constraint for each element, and a sort of each set (quadratic). -/
def costReduction (I : ExactCover) : ℕ :=
  I.m + 1 + (I.sets.map (fun C => (C.card + 1) ^ 2)).sum

theorem sum_sq_le_sq_sum : ∀ l : List ℕ, (l.map (fun a => a ^ 2)).sum ≤ l.sum ^ 2
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons]
      have := sum_sq_le_sq_sum l
      have h2 : (a + l.sum) ^ 2 = a ^ 2 + 2 * (a * l.sum) + l.sum ^ 2 := by ring
      omega

/-- **The reductions have a polynomial (quadratic) cost.** -/
theorem costReduction_le (I : ExactCover) : costReduction I ≤ (I.size + 1) ^ 2 := by
  unfold costReduction ExactCover.size
  have h := sum_sq_le_sq_sum (I.sets.map (fun C => C.card + 1))
  rw [List.map_map] at h
  have : ((fun a => a ^ 2) ∘ fun C : Finset ℕ => C.card + 1) = (fun C => (C.card + 1) ^ 2) := rfl
  rw [this] at h
  generalize (I.sets.map (fun C => (C.card + 1) ^ 2)).sum = q at h ⊢
  generalize (I.sets.map (fun C => C.card + 1)).sum = s at h ⊢
  have h2 : (I.m + s + 1) ^ 2 = s ^ 2 + (I.m ^ 2 + 2 * (I.m * s) + 2 * I.m + 2 * s + 1) := by ring
  omega

end ShexLean.Inheritance.Complexity
