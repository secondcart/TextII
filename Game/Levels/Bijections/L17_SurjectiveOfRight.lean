import Game.Topics.Bijections

World "Bijections"
Level 17
Title "右逆写像があれば全射"

Introduction "
第16問と合成の順を入れ替えた `∀ y, f (g y) = y` が `Function.RightInverse g f` です。g が f の右逆写像なら、指定された出力 y に届く入力をどう見つけられますか。
"

/-- 右逆写像があれば全射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  Hint "終域の任意の元 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "右逆の条件を {y} で読んでみましょう。{f} に渡す入力はどの式ですか。"
  Hint (hidden := true) "入力例　`refine ⟨{g} {y}, ?_⟩`"
  refine ⟨g y, ?_⟩
  Hint "右逆写像の条件 {f} ({g} {y}) = {y} を使います。"
  Hint (hidden := true) "入力例　`exact {hr} {y}`"
  exact hr y

NewDefinition Function.RightInverse

Conclusion "
### 証明を振り返る
右逆写像 g は任意の y に原像 g y を指定します。f (g y) = y をそのまま使えば全射性が従います。
"
