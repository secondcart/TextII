import Game.Topics.AdvancedExercises

open Set
open scoped Classical

World "AdvancedExercises"
Level 18
Title "有限列から有限集合への写像は全射"

Introduction "
有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

二進符号化・有限0–1列への単射とは別に、講座では有限列からの全射を利用します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 有限列から有限集合への写像は全射。 -/
Statement (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  Hint (strict := true) "任意の有限集合を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S`"
  intro S
  Hint (strict := true) "元を一度ずつ並べたリストを選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{S}.toList, ?_⟩`"
  refine ⟨S.toList, ?_⟩
  Hint (strict := true) "有限集合に戻る既存の定理を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Finset.toList_toFinset {S}`"
  exact Finset.toList_toFinset S

NewDefinition TextII.listToFiniteSet
NewTheorem TextII.quotientRangeEquivValue Finset.toList_toFinset

Conclusion "
### 証明を振り返る
有限集合の元をリストに並べ、もう一度有限集合に変換すると元に戻ります。このリストを原像に取れるので変換は全射です。
"
