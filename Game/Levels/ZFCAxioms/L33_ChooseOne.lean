import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 33
Title "非空の型から一つ選んで定数関数を作る"

Introduction "
終域 `β` に元があるとだけ分かっています。どの入力にも同じ元を返す関数は作れるでしょうか。

`TextII.chooseOne h` は `Classical.choice h` で一つの元を取り出します。まず、出力の型が入力によらない場合を調べます。
"

/-- 非空の型から一つ選んで定数関数を作る。 -/
Statement {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  Hint "関数の型の非空性を示すには、その型の元を一つ作ります。"
  Hint (hidden := true) "入力例　`refine ⟨?_⟩`"
  refine ⟨?_⟩
  Hint "関数に渡される入力を受け取り、出力を作る目標にしましょう。"
  Hint (hidden := true) "入力例　`intro a`"
  intro a
  Hint "`{h}` に `TextII.chooseOne` を使うと、入力によらず返せる値が得られます。"
  Hint (hidden := true) "入力例　`exact TextII.chooseOne {h}`"
  exact TextII.chooseOne h

NewDefinition TextII.chooseOne

Conclusion "
### 証明を振り返る
模範解答では `Classical.choice` を使い、`β` の元を一つ選んで定数関数を作りました。ここでの結論は非空性という命題なので、先に `rcases h with ⟨b⟩` と分解してから、どの入力にも `b` を返す方法でも示せます。この別解には選択公理は要りません。
"
