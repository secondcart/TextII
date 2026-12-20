import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 9
Title "代表元自身は同値類に属する"

Introduction "
a は自分の同値類に入るでしょうか。`h : Equivalence R` の三つの性質は `h.refl`、`h.symm`、`h.trans` で取り出せます。所属を関係に戻すと、どれを使うかが分かります。
"

/-- 代表元自身は同値類に属する。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  Hint "同値類への所属を関係に翻訳します。"
  Hint (hidden := true) "入力例　`simp only [TextII.mem_eqClass]`"
  simp only [TextII.mem_eqClass]
  Hint "{h} の反射性を {a} に適用します。"
  Hint (hidden := true) "入力例　`exact {h}.refl {a}`"
  exact h.refl a

NewTheorem TextII.mem_eqClass

Conclusion "
### 紙の証明
a が自分の類に属するための条件は `R a a` です。これは R の反射性から従います。したがってどの同値類も、少なくとも代表元を含みます。
"
