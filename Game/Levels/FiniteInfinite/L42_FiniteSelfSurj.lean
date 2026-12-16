import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 42
Title "有限集合上の単射は全射"

Introduction "
有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

方針に従い、像が真部分集合だと仮定してこの性質に矛盾させます。有限型一般で証明します。
"

/-- 有限集合上の単射は全射。 -/
Statement {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  Hint (strict := true) "全射性を像が全体集合と等しいことに帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.surjIffRangeUniv {f}).mpr`"
  apply (TextII.surjIffRangeUniv f).mpr
  Hint (strict := true) "像が全体集合と等しくないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "この性質により、像への全単射は存在しないはずです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.noEquivProper (Set.range {f}) {hn} (TextII.toRangeEquiv {f} {hf})`"
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)

NewTheorem TextII.toRangeEquiv

Conclusion "
### 紙の証明
単射 f は、終域を像に限れば全単射となる。もし全射でなければ、その像は全体の真部分集合になる。有限な全体からその真部分集合への全単射は存在しないから、像は全体に等しい。
"
