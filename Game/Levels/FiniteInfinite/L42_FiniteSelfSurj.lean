import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 42
Title "有限集合上の単射は全射"

Introduction "
有限な型の自己写像 f が単射だとします。もし像が真部分集合なら、第41問で得た対応は第27問のどの結論と矛盾するでしょうか。
"

/-- 有限集合上の単射は全射。 -/
Statement {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  Hint "全射性を像が全体集合と等しいことに帰着します。"
  Hint (hidden := true) "入力例　`apply (TextII.surjIffRangeUniv {f}).mpr`"
  apply (TextII.surjIffRangeUniv f).mpr
  Hint "像が全体集合と等しくないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint "第27問は真部分集合との全単射を禁じています。第41問から得た存在証明を渡せますか。"
  Hint (hidden := true) "入力例　`exact TextII.noEquivProper (Set.range {f}) {hn} (TextII.toRangeEquiv {f} {hf})`"
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)

NewTheorem TextII.toRangeEquiv

Conclusion "
### 紙の証明
単射 f の終域を像に限ると、第41問から定義域と像の間に全単射ができます。もし像が全体と異なれば、有限な型とその真部分集合との全単射になり、第27問に矛盾します。したがって像は全体に等しく、f は全射です。

ここでは `by_contra` で排中律を使って像の等号を示しました。さらに、第27・41問を通じて古典的選択を使っています。
"
