import Game.Doc.CoreObjects
import Game.Topics.AdvancedExercises

open Set
open scoped Classical

World "AdvancedExercises"
Level 18
Title "リストから有限集合への全射"

Introduction "
`[1, 3, 1]` と `[3, 1]` から順序と重複を忘れると、同じ有限集合になります。逆に、どの有限集合にも元になるリストがありますか。

`TextII.listToFiniteSet` は `List α` を `Finset α` に変える写像です。全射性を示すには、一通りでも並べ方が見つかれば十分です。
"

/-- リストから有限集合への全射。 -/
Statement (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  Hint "出力にしたい有限集合を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro S`"
  intro S
  Hint "`{S}` の元を一度ずつ並べたリストを作る操作を探しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{S}.toList, ?_⟩`"
  refine ⟨S.toList, ?_⟩
  Hint "リストを有限集合に戻すと元に戻ることを `Finset.toList_toFinset` で確かめます。"
  Hint (hidden := true) "入力例　`exact Finset.toList_toFinset {S}`"
  exact Finset.toList_toFinset S

NewDefinition TextII.listToFiniteSet List
NewTheorem TextII.quotientRangeEquivValue Finset.toList_toFinset

Conclusion "
### 証明を振り返る
`S.toList` を有限集合に戻すと `S` が得られます。任意の型での実装では、リストへの並べ方の選択や重複を除くための等号判定に古典論理を使っています。
"
