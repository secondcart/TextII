import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 33
Title "選択の原理：非空型から定数関数を作る"

Introduction "
chooseOne h は Classical.choice h を包んだ学習用の定義です。今回は β から選んだ元をすべての入力に返す定数関数を構成します。この単純な非空性の命題は存在の分解によっても証明できます。次問では添字ごとに異なる型から同時に選びます。
"

/-- 選択の原理：非空型から定数関数を作る。 -/
Statement {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  Hint (strict := true) "関数を非空性の証人として構成します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨?_⟩`"
  refine ⟨?_⟩
  Hint (strict := true) "任意の入力 a に対する出力を作る目標にします。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "非空型 {β} から選んだ一つの元を返します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.chooseOne {h}`"
  exact TextII.chooseOne h

NewDefinition TextII.chooseOne
NewTheorem TextII.noDescendingWithRange

Conclusion "
### 証明を振り返る
終域に元が一つあれば、どの入力にもその同じ元を返す定数関数が作れます。入力ごとに別の選択をする必要はありません。
"
