import Game.Doc.Support
import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 9
Title "等号だけの関係は半順序"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

反射性・反対称性・推移性を示します。
"

/-- 等号だけの関係は半順序。 -/
Statement : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  Hint "反射性・反対称性・推移性を示します。"
  Hint (hidden := true) "入力例　`refine ⟨?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_⟩
  Hint "任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "等号の反射性です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "反対称性の仮定を取ります。"
  Hint (hidden := true) "入力例　`intro x y hxy hyx`"
  intro x y hxy hyx
  Hint "目標は `{x} = {y}` です。第一の関係が既に等号です。"
  Hint (hidden := true) "入力例　`exact {hxy}`"
  exact hxy
  Hint "推移性の仮定を取ります。"
  Hint (hidden := true) "入力例　`intro x y z hxy hyz`"
  intro x y z hxy hyz
  Hint "目標は `TextII.eqOrder {x} {z}` です。等号の推移性です。"
  Hint (hidden := true) "入力例　`exact Eq.trans {hxy} {hyz}`"
  exact Eq.trans hxy hyz

NewDefinition TextII.eqOrder
NewTheorem TextII.shiftOrderIsoApply Eq.trans

Conclusion "
### 証明を振り返る
等号だけを比較として認めても、反射性・反対称性・推移性はすべて成立します。異なる二元を比較できなくても半順序です。
"
