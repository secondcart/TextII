import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 24
Title "全射性の準備：g(b) が外側の場合"

Introduction "
出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

外側では a=g(b) が原像です。g の単射性で目的の等号を得ます。
"

/-- 全射性の準備：g(b) が外側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint (strict := true) "{g} {b} を原像の候補にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{g} {b}, ?_⟩`"
  refine ⟨g b, ?_⟩
  Hint (strict := true) "{g} を適用した値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hg}`"
  apply hg
  Hint (strict := true) "目標は `{g} (TextII.sbMap {f} {g} ({g} {b})) = {g} {b}` です。外側の計算規則を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbOutside {f} {g} ({g} {b}) {hb}`"
  exact TextII.sbOutside f g (g b) hb

NewTheorem TextII.sbSurjInside

Conclusion "
### 証明を振り返る
g b が外側なら、それ自身を入力に選びます。出力に g を作用させると g b に戻るので、g の単射性により出力は b です。
"
