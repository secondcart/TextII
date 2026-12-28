import Game.Doc.Support
import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 5
Title "第一成分が一通りならどの集合も直積になる"

Introduction "
第一成分の候補が `()` 一つだけなら、第4問のような反例を作れるでしょうか。

`Unit × β` の部分集合を一つ固定し、第二成分にどの元を許すか考えましょう。
"

/-- 第一成分が一通りならどの集合も直積になる。 -/
Statement (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  Hint "直積の形に書きたい部分集合を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro C`"
  intro C
  Hint "`((), b)` が `{C}` に入るための条件を、第二成分の集合の定義に使えますか。"
  Hint (hidden := true) "入力例　`refine ⟨(Set.univ, \{b : {β} | ((), b) ∈ {C}}), ?_⟩`"
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  Hint "`ext` で所属を比べます。順序対を受け取ると同時に二成分に分けられます。"
  Hint (hidden := true) "入力例　`ext ⟨a, b⟩`"
  ext ⟨a, b⟩
  Hint "`{a} : Unit` の場合分けで第一成分が決まります。"
  Hint (hidden := true) "入力例　`cases {a}`"
  cases a
  Hint "`TextII.productMap` と直積の所属条件を開き、第二成分の条件を読みましょう。"
  Hint (hidden := true) "入力例　`simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]`"
  simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]
  Hint "`() ∈ Set.univ` が常に成り立つことを使って簡単にしましょう。"
  Hint (hidden := true) "入力例　`simp`"
  simp

NewTheorem TextII.productMapNotSurj Set.mem_prod

Conclusion "
### 証明を振り返る
`C` に現れる第二成分を `T` に集めると、`C = Set.univ ×ˢ T` です。第一成分を取り替えても同じ点にしかならないため、余分な点が増えません。

### 紙で考える課題
`Bool × Bool` の部分集合は全部で 16 個あります。`S ×ˢ T` と書けるものは何個でしょうか。空集合を重複して数えないようにし、直積で書けないものをすべて挙げてください。
"
