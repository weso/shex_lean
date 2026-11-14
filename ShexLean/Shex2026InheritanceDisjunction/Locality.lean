import ShexLean.Shex2026InheritanceDisjunction.Proposition1
import ShexLean.InheritanceCore.Locality

/-!
Node locality of the satisfaction relations of the 2026
exploration (Tables 1–3, with the rule 18 of
`ShexLean/Shex2026InheritanceDisjunction/Semantics.lean`).
`n, τ ⊨_S s` depends on `τ` only at the objects of the triples of `neigh_G(n)`.

The proof is a structural induction, in the same way
as `SatisfiesMAt_transfer` in `Proposition1.lean`.
Each case of Table 3 calls Table 1, rule 17 or itself on a subset of `M`:

* Rule 18 divides `M` into `M'` and the parts `Mx x`.
  The witness `pick` (the disjunct of each ancestor) does not use `τ`.
* `restr(x)` gets `⋃_{z ∈ anc(x)} Mx z`, which is also a subset of `M`.

Thus, agreement at the objects of `M` stays true at each recursive call.
The file then gives the instance of `LocalSemantics`.
-/

namespace ShexLean.InheritanceDisjunction

open ShexLean.InheritanceCore hiding Schema

/-- One layer of Table 3 uses `τ` only at the objects of the triples of `M`.
This is true if `evalRestr1` and `evalRestr2` have the same property. -/
theorem SatisfiesMAt_nodeAgree {S : Schema} {τ1 τ2 : Typing}
    {evalRestr1 evalRestr2 : Finset Triple → ShapeExpr → Prop}
    (hr : ∀ M u, NodeAgree τ1 τ2 M → (evalRestr1 M u ↔ evalRestr2 M u)) :
    ∀ (s : ShapeExpr) (M : Finset Triple), NodeAgree τ1 τ2 M →
      (SatisfiesMAt S τ1 evalRestr1 M s ↔ SatisfiesMAt S τ2 evalRestr2 M s) := by
  intro s
  induction s with
  | constraint _ => intro _ _; exact Iff.rfl
  | ofShape h => intro M hM; exact SatisfiesShape_nodeAgree hM h
  | «extends» xs hs =>
      intro M hM
      simp only [SatisfiesMAt]
      refine exists₂_congr fun M' Mx => exists_congr fun pick => ?_
      constructor
      · rintro ⟨hdu, ⟨h, hh, hsh⟩, hext, hres⟩
        refine ⟨hdu, ⟨h, hh, (SatisfiesShape_nodeAgree (hM.mono hdu.subset_left) h).mp hsh⟩,
          fun x hx => (SatisfiesE_nodeAgree _ _ (hM.mono (hdu.subset_part hx))).mp (hext x hx),
          fun x hx u hu => ?_⟩
        exact (hr _ u (hM.mono (hdu.biUnion_anc_subset hx))).mp (hres x hx u hu)
      · rintro ⟨hdu, ⟨h, hh, hsh⟩, hext, hres⟩
        refine ⟨hdu, ⟨h, hh, (SatisfiesShape_nodeAgree (hM.mono hdu.subset_left) h).mpr hsh⟩,
          fun x hx => (SatisfiesE_nodeAgree _ _ (hM.mono (hdu.subset_part hx))).mpr (hext x hx),
          fun x hx u hu => ?_⟩
        exact (hr _ u (hM.mono (hdu.biUnion_anc_subset hx))).mpr (hres x hx u hu)
  | or s1 s2 ih1 ih2 =>
      intro M hM
      exact or_congr (ih1 M hM) (ih2 M hM)
  | and s1 s2 ih1 ih2 =>
      intro M hM
      exact and_congr (ih1 M hM) (ih2 M hM)
  | not s ih =>
      intro M hM
      exact not_congr (ih M hM)

/-- Table 3, at each fuel, uses `τ` only at the objects of the triples of `M`. -/
theorem SatisfiesMFuel_nodeAgree {S : Schema} {τ1 τ2 : Typing} :
    ∀ (r : ℕ) (s : ShapeExpr) (M : Finset Triple), NodeAgree τ1 τ2 M →
      (SatisfiesMFuel r S τ1 M s ↔ SatisfiesMFuel r S τ2 M s) := by
  intro r
  induction r with
  | zero =>
      intro s M hM
      simp only [SatisfiesMFuel]
      exact SatisfiesMAt_nodeAgree (fun _ _ _ => Iff.rfl) s M hM
  | succ r ih =>
      intro s M hM
      simp only [SatisfiesMFuel]
      exact SatisfiesMAt_nodeAgree (fun M u hM' => ih u M hM') s M hM

/-- Table 2, at each fuel, uses `τ` only at the objects of the triples of `neigh_G(n)`. -/
theorem SatisfiesFuel_nodeAgree {r : ℕ} {S : Schema} {G : Graph} {τ1 τ2 : Typing}
    {n : RDFNode} (hN : NodeAgree τ1 τ2 (neigh G n)) :
    ∀ s, SatisfiesFuel r S G τ1 n s ↔ SatisfiesFuel r S G τ2 n s := by
  intro s
  unfold SatisfiesFuel
  induction s with
  | constraint _ => exact Iff.rfl
  | ofShape _ => exact SatisfiesMFuel_nodeAgree r _ _ hN
  | «extends» _ _ => exact SatisfiesMFuel_nodeAgree r _ _ hN
  | or s1 s2 ih1 ih2 => exact or_congr ih1 ih2
  | and s1 s2 ih1 ih2 => exact and_congr ih1 ih2
  | not s ih => exact not_congr ih

/-- The 2026 satisfaction relation is node-local.
The recursive validation algorithm (`Algorithm2.lean`) uses this instance. -/
instance : LocalSemantics ShapeExpr where
  satisfies_nodeLocal hN := SatisfiesFuel_nodeAgree hN _

end ShexLean.InheritanceDisjunction
