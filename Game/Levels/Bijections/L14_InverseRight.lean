import Game.Topics.Bijections

World "Bijections"
Level 14
Title "全射から構成した写像は右逆写像"

Introduction "
全射の証明 `hs` に出力 y を渡すと、`hs y : ∃ x, f x = y` が得られます。第13問の操作で各 y に入力を一つずつ割り当てた写像が `TextII.inverseOfSurj f hs` です。選んだ入力を f に戻すとどうなりますか。
"

/-- 全射から構成した写像は右逆写像。 -/
Statement {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  Hint "逆向きの写像の定義を展開し、`Classical.choose ({hs} {y})` を表示します。"
  Hint (hidden := true) "入力例　`unfold TextII.inverseOfSurj`"
  unfold TextII.inverseOfSurj
  Hint "全射性から得られた存在証明 {hs} {y} に `choose_spec` を適用します。"
  Hint (hidden := true) "入力例　`exact Classical.choose_spec ({hs} {y})`"
  exact Classical.choose_spec (hs y)

NewDefinition TextII.inverseOfSurj

Conclusion "
### 証明を振り返る
各 y に対して `f x = y` を満たす x を一つ選び、`g y` とします。選んだ条件がそのまま `f (g y) = y` を与えます。任意の全射からこのように右逆写像を作れるという一般の主張には、選択公理が必要です。第11・12問のように式を指定できれば、個々の入力を選ぶ必要はありません。
"
